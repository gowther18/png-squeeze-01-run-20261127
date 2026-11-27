// png-squeeze-01-run-20261127 — squeeze screenshots into the smallest PNG.
// Own PNG decoder, form space (palette / grey / RGB / RGBA + tRNS), filter screen
// (fixed / minsum / pairs / brute), own optimal-parse deflate (zopfli-style DP with
// iterated Huffman lengths), own PNG writer. Deterministic: no wall clock, no env
// (other than input/output dirs), no files outside /bot /input /output /tmp.
// Node 22, plain JS in a .ts file (erasable syntax only). No dependencies.
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
import zlib from 'node:zlib';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- RFC 1951 length / distance tables -------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Uint16Array(259);
const LEN_EXT = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const lo = LEN_BASE[s];
  const hi = s < 28 ? LEN_BASE[s + 1] - 1 : 258;
  for (let l = lo; l <= hi; l++) { LEN_SYM[l] = 257 + s; LEN_EXT[l] = LEN_EXTRA[s]; }
}
const DIST_SYM = new Uint16Array(32769);
const DIST_EXT = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const lo = DIST_BASE[s];
  const hi = s < 29 ? DIST_BASE[s + 1] - 1 : 32768;
  for (let d = lo; d <= hi; d++) { DIST_SYM[d] = s; DIST_EXT[d] = DIST_EXTRA[s]; }
}
// Candidate match lengths for the DP: the END of every length-symbol range.
// (Within a range the code cost is constant, so the range end dominates the
// start: same cost, furthest reach. The match's own length L is also tried.)
const CAND_LENS = (() => {
  const ends = [];
  for (let s = 0; s < 29; s++) ends.push(s < 28 ? LEN_BASE[s + 1] - 1 : 258);
  return ends;
})();
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);
// Complete-code fallbacks (Kraft = 1): fixed lit code is complete over 288 symbols;
// fixed dist code (30 x 5 bits) is NOT, so two distance symbols take 4 bits instead.
const SAFE_LIT_LEN = FIXED_LIT_LEN;
const SAFE_DIST_LEN = (() => { const a = new Uint8Array(30).fill(5); a[0] = 4; a[1] = 4; return a; })();

// ---- CRC-32 / Adler-32 ------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}
function adler32(buf) {
  let a = 1, b = 0;
  const MOD = 65521;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % MOD;
    b = (b + a) % MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// ---- Bit writer (deflate packs LSB-first; Huffman codes go MSB-first) -------
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  putBit(b) {
    this.acc |= (b & 1) << this.nbits;
    if (++this.nbits === 8) { this.bytes.push(this.acc); this.acc = 0; this.nbits = 0; }
  }
  putBits(value, count) { // low `count` bits of value, LSB first
    for (let i = 0; i < count; i++) this.putBit((value >>> i) & 1);
  }
  putCode(code, len) { // Huffman code, MSB first
    for (let i = len - 1; i >= 0; i--) this.putBit((code >>> i) & 1);
  }
  alignByte() { while (this.nbits) this.putBit(0); }
  putBytes(buf) { this.alignByte(); for (const b of buf) this.bytes.push(b); }
  finish() { this.alignByte(); return Buffer.from(this.bytes); }
  get bitLength() { return this.bytes.length * 8 + this.nbits; }
}

// ---- PNG decode (bit depth 8, colour types 0/2/3/4/6) -> RGBA --------------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
function decodePNG(buf) {
  let pos = 8; // skip signature
  let w = 0, h = 0, bitDepth = 0, colorType = 0;
  const idat = [];
  let plte = null, trns = null;
  while (pos + 8 <= buf.length) {
    const len = buf.readUInt32BE(pos);
    const type = buf.toString('ascii', pos + 4, pos + 8);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      w = data.readUInt32BE(0); h = data.readUInt32BE(4);
      bitDepth = data[8]; colorType = data[9];
      if (bitDepth !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
    } else if (type === 'IDAT') idat.push(data);
    else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  if (!w || !idat.length) throw new Error('bad PNG');
  const raw = zlib.inflateSync(Buffer.concat(idat));
  const ch = colorType === 0 ? 1 : colorType === 2 ? 3 : colorType === 3 ? 1 : colorType === 4 ? 2 : 4;
  const stride = w * ch;
  const rgba = new Uint8Array(w * h * 4);
  let p = 0;
  for (let y = 0; y < h; y++) {
    const f = raw[p++];
    const row = raw.subarray(p, p + stride); p += stride;
    const prev = y === 0 ? null : rgba.subarray((y - 1) * w * 4, y * w * 4);
    for (let x = 0; x < w; x++) {
      let r, g, b, a = 255;
      for (let c = 0; c < ch; c++) {
        const i = x * ch + c;
        let v = row[i];
        const left = x === 0 ? 0 : rgba[(y * w + x - 1) * 4 + (c >= 3 ? 3 : c)];
        const up = prev ? prev[x * 4 + (c >= 3 ? 3 : c)] : 0;
        const upLeft = x === 0 || !prev ? 0 : prev[(x - 1) * 4 + (c >= 3 ? 3 : c)];
        if (f === 1) v = (v + left) & 255;
        else if (f === 2) v = (v + up) & 255;
        else if (f === 3) v = (v + ((left + up) >> 1)) & 255;
        else if (f === 4) v = (v + paeth(left, up, upLeft)) & 255;
        if (colorType === 0) { r = g = b = v; }
        else if (colorType === 2) { if (c === 0) r = v; else if (c === 1) g = v; else b = v; }
        else if (colorType === 3) { const idx = v * 3; r = plte[idx]; g = plte[idx + 1]; b = plte[idx + 2]; a = trns && v < trns.length ? trns[v] : 255; }
        else if (colorType === 4) { if (c === 0) r = g = b = v; else a = v; }
        else { if (c === 0) r = v; else if (c === 1) g = v; else if (c === 2) b = v; else a = v; }
      }
      const o = (y * w + x) * 4;
      rgba[o] = r; rgba[o + 1] = g; rgba[o + 2] = b; rgba[o + 3] = a;
    }
  }
  return { w, h, rgba };
}

// ---- PNG encode (chunks IHDR / PLTE / tRNS / IDAT / IEND only) --------------
function chunk(type, data) {
  const out = Buffer.alloc(12 + data.length);
  out.writeUInt32BE(data.length, 0);
  out.write(type, 4, 'ascii');
  data.copy(out, 8);
  out.writeUInt32BE(crc32(out.subarray(4, 8 + data.length)), 8 + data.length);
  return out;
}
function encodePNG(w, h, colorType, plte, trns, idat) {
  const ihdr = Buffer.alloc(13);
  ihdr.writeUInt32BE(w, 0); ihdr.writeUInt32BE(h, 4);
  ihdr[8] = 8; ihdr[9] = colorType; ihdr[10] = 0; ihdr[11] = 0; ihdr[12] = 0;
  const parts = [Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk('IHDR', ihdr)];
  if (plte) parts.push(chunk('PLTE', plte));
  if (trns) parts.push(chunk('tRNS', trns));
  parts.push(chunk('IDAT', idat));
  parts.push(chunk('IEND', Buffer.alloc(0)));
  return Buffer.concat(parts);
}

// ---- Image analysis ----------------------------------------------------------
function analyse(rgba, w, h) {
  const counts = new Map();
  let opaque = true, partial = false, grey = true;
  const transparentRGB = new Set(); // rgb keys of a==0 pixels
  const opaqueRGB = new Set();
  const n = w * h;
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    const r = rgba[o], g = rgba[o + 1], b = rgba[o + 2], a = rgba[o + 3];
    const key = r * 16777216 + g * 65536 + b * 256 + a;
    counts.set(key, (counts.get(key) ?? 0) + 1);
    if (a !== 255) opaque = false;
    if (a !== 0 && a !== 255) partial = true;
    if (r !== g || g !== b) grey = false;
    const rgb = r * 65536 + g * 256 + b;
    if (a === 0) transparentRGB.add(rgb); else opaqueRGB.add(rgb);
  }
  let keyRGB = -1; // single fully-transparent RGB unused by any opaque pixel, else -1
  if (transparentRGB.size === 1) {
    const only = [...transparentRGB][0];
    if (!opaqueRGB.has(only)) keyRGB = only;
  }
  return { counts, opaque, partial, grey, keyRGB, ncolors: counts.size };
}

// ---- Forms: convert RGBA into unfiltered byte rows + chunk overhead ---------
// A form: { colorType, bpp, plte (Buffer|null), trns (Buffer|null), overhead,
//           rows (Buffer, h rows of w*bpp bytes) }
function paletteOrder(counts, byLuminance) {
  const entries = [...counts.entries()].map(([key, count]) => {
    const r = (key / 16777216) | 0, g = ((key / 65536) | 0) & 255, b = ((key / 256) | 0) & 255, a = key & 255;
    return { key, count, r, g, b, a, lum: 299 * r + 587 * g + 114 * b };
  });
  entries.sort((x, y) => {
    const tx = x.a < 255 ? 0 : 1, ty = y.a < 255 ? 0 : 1;
    if (tx !== ty) return tx - ty;
    if (byLuminance) {
      if (x.lum !== y.lum) return x.lum - y.lum;
    } else if (x.count !== y.count) return y.count - x.count;
    return x.key - y.key;
  });
  return entries;
}
function paletteForm(rgba, w, h, counts, byLuminance) {
  const entries = paletteOrder(counts, byLuminance);
  const index = new Map();
  const plte = Buffer.alloc(entries.length * 3);
  let lastTr = -1;
  for (let i = 0; i < entries.length; i++) {
    index.set(entries[i].key, i);
    plte[i * 3] = entries[i].r; plte[i * 3 + 1] = entries[i].g; plte[i * 3 + 2] = entries[i].b;
    if (entries[i].a < 255) lastTr = i;
  }
  const trns = lastTr >= 0 ? Buffer.from(entries.slice(0, lastTr + 1).map((e) => e.a)) : null;
  const rows = Buffer.alloc(w * h);
  const n = w * h;
  for (let i = 0; i < n; i++) {
    const o = i * 4;
    rows[i] = index.get(rgba[o] * 16777216 + rgba[o + 1] * 65536 + rgba[o + 2] * 256 + rgba[o + 3]);
  }
  return { colorType: 3, bpp: 1, plte, trns, rows, overhead: 12 + plte.length + (trns ? 12 + trns.length : 0) };
}
function channelForm(rgba, w, h, an, colorType, withKey) {
  const bpp = colorType === 0 ? 1 : colorType === 2 ? 3 : colorType === 4 ? 2 : 4;
  const rows = Buffer.alloc(w * h * bpp);
  const n = w * h;
  let trns = null;
  if (withKey) {
    trns = Buffer.alloc(6);
    trns.writeUInt16BE((an.keyRGB >> 16) & 255, 0);
    trns.writeUInt16BE((an.keyRGB >> 8) & 255, 2);
    trns.writeUInt16BE(an.keyRGB & 255, 4);
  }
  for (let i = 0; i < n; i++) {
    const o = i * 4, d = i * bpp;
    const r = rgba[o], g = rgba[o + 1], b = rgba[o + 2], a = rgba[o + 3];
    if (colorType === 0) rows[d] = r;
    else if (colorType === 2) { rows[d] = r; rows[d + 1] = g; rows[d + 2] = b; }
    else if (colorType === 4) { rows[d] = r; rows[d + 1] = a; }
    else { rows[d] = r; rows[d + 1] = g; rows[d + 2] = b; rows[d + 3] = a; }
  }
  return { colorType, bpp, plte: null, trns, rows, overhead: trns ? 18 : 0 };
}
function buildForms(rgba, w, h, an) {
  const forms = [];
  if (an.ncolors <= 256) {
    forms.push(paletteForm(rgba, w, h, an.counts, false));
    forms.push(paletteForm(rgba, w, h, an.counts, true));
  }
  if (an.ncolors > 256 || an.grey) {
    if (an.grey) {
      if (an.opaque) forms.push(channelForm(rgba, w, h, an, 0, false));
      else if (!an.partial && an.keyRGB >= 0) forms.push(channelForm(rgba, w, h, an, 0, true));
      forms.push(channelForm(rgba, w, h, an, 4, false));
    } else {
      if (an.opaque) forms.push(channelForm(rgba, w, h, an, 2, false));
      else if (!an.partial && an.keyRGB >= 0) forms.push(channelForm(rgba, w, h, an, 2, true));
      forms.push(channelForm(rgba, w, h, an, 6, false));
    }
  }
  return forms;
}

// ---- PNG filters --------------------------------------------------------------
function filterRow(raw, prev, bpp, type) {
  const out = Buffer.alloc(raw.length);
  for (let i = 0; i < raw.length; i++) {
    const left = i >= bpp ? raw[i - bpp] : 0;
    const up = prev ? prev[i] : 0;
    const upLeft = prev && i >= bpp ? prev[i - bpp] : 0;
    let v = raw[i];
    if (type === 1) v = (v - left) & 255;
    else if (type === 2) v = (v - up) & 255;
    else if (type === 3) v = (v - ((left + up) >> 1)) & 255;
    else if (type === 4) v = (v - paeth(left, up, upLeft)) & 255;
    out[i] = v;
  }
  return out;
}
function minsumRow(raw, prev, bpp) {
  let best = 0, bestScore = Infinity, bestRow = null;
  for (let f = 0; f <= 4; f++) {
    const row = filterRow(raw, prev, bpp, f);
    let s = 0;
    for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
    if (s < bestScore) { bestScore = s; best = f; bestRow = row; }
  }
  return { f: best, row: bestRow };
}
const PAIR_STAMP = new Uint32Array(65536);
let pairMark = 1;
function pairsRow(raw, prev, bpp) {
  let best = 0, bestScore = Infinity, bestRow = null;
  for (let f = 0; f <= 4; f++) {
    const row = filterRow(raw, prev, bpp, f);
    pairMark++;
    let distinct = 0, prevB = -1;
    for (let i = 0; i < row.length; i++) {
      const b = row[i];
      if (prevB >= 0) {
        const idx = (prevB << 8) | b;
        if (PAIR_STAMP[idx] !== pairMark) { PAIR_STAMP[idx] = pairMark; distinct++; }
      }
      prevB = b;
    }
    if (distinct < bestScore) { bestScore = distinct; best = f; bestRow = row; }
  }
  return { f: best, row: bestRow };
}
function zlib6Size(buf) { return zlib.deflateSync(buf, { level: 6 }).length; }

// ---- Filter screen: returns best { form, filtered } by zlib-6 size + overhead
function screenForm(form, w, h, candidates) {
  const rowLen = w * form.bpp;
  let best = null;
  for (const cand of candidates) {
    const filtered = Buffer.alloc(h * (rowLen + 1));
    let dict = Buffer.alloc(0);
    for (let y = 0; y < h; y++) {
      const raw = form.rows.subarray(y * rowLen, (y + 1) * rowLen);
      const prev = y === 0 ? null : form.rows.subarray((y - 1) * rowLen, y * rowLen);
      let f, row;
      if (cand === 'minsum') ({ f, row } = minsumRow(raw, prev, form.bpp));
      else if (cand === 'pairs') ({ f, row } = pairsRow(raw, prev, form.bpp));
      else if (cand === 'brute') {
        let bestF = 0, bestSize = Infinity, bestRow = null;
        for (let tf = 0; tf <= 4; tf++) {
          const trial = filterRow(raw, prev, form.bpp, tf);
          const size = zlib.deflateRawSync(trial, { level: 4, dictionary: dict }).length;
          if (size < bestSize) { bestSize = size; bestF = tf; bestRow = trial; }
        }
        f = bestF; row = bestRow;
      } else { f = cand; row = filterRow(raw, prev, form.bpp, f); }
      const out = filtered.subarray(y * (rowLen + 1), (y + 1) * (rowLen + 1));
      out[0] = f;
      row.copy(out, 1);
      const done = filtered.subarray(0, (y + 1) * (rowLen + 1));
      dict = done.length > 32768 ? done.subarray(done.length - 32768) : done;
    }
    const size = zlib6Size(filtered) + form.overhead;
    if (!best || size < best.size) best = { size, filtered };
  }
  return best;
}
function squeezeImage(rgba, w, h) {
  const an = analyse(rgba, w, h);
  const forms = buildForms(rgba, w, h, an);
  let best = null;
  for (const form of forms) {
    // Palette-by-count (first palette form) uses filter 0 only; palette-by-luminance
    // uses 0 / minsum / brute; channel forms use 0,1,2,4,minsum,pairs,brute.
    const cands = form.colorType === 3
      ? (forms.indexOf(form) === 0 ? [0] : [0, 'minsum', 'brute'])
      : [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];
    const screened = screenForm(form, w, h, cands);
    if (!best || screened.size < best.size) best = { ...screened, form };
  }
  return best;
}

// ---- Optimal-parse deflate ----------------------------------------------------
// LZ77 hash chains (cap 256, good-enough exit at 32, skip inside long matches),
// shortest-path DP over the stream with iterated Huffman lengths (greedy seed,
// then 1 rebuild), fixed 256 KiB blocks, dynamic Huffman, whole-stream
// min(optimal, zlib level 9).
const CHAIN_CAP = 1024;
const GOOD_LEN = 32;
const BLOCK_SIZE = 262144;
function findMatches(data) {
  const n = data.length;
  const HASH_BITS = 16, HASH_SIZE = 1 << HASH_BITS, HASH_MASK = HASH_SIZE - 1;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const bestLen = new Uint16Array(n);
  const bestDist = new Uint16Array(n);
  for (let i = 0; i < n; i++) {
    if (i + 2 < n) {
      const h = (((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) * 0x9e3779b1) >>> 16 & HASH_MASK;
      {
        let p = head[h];
        let best = 0, bestD = 0, tries = 0;
        const maxLen = Math.min(258, n - i);
        while (p >= 0 && tries++ < CHAIN_CAP) {
          const d = i - p;
          if (d > 32768) break;
          // Prune: a candidate can only beat `best` if it still matches at
          // offset `best` (otherwise its match ends at or before `best`).
          // This makes deep chain walks cheap: most candidates fail one byte test.
          if (best > 0 && data[p + best] !== data[i + best]) { p = prev[p]; continue; }
          let l = 0;
          while (l < maxLen && data[p + l] === data[i + l]) l++;
          if (l > best) {
            best = l; bestD = d;
            if (l >= maxLen || l >= GOOD_LEN) break; // nice / good-enough: stop searching
          }
          p = prev[p];
        }
        if (best >= 3) { bestLen[i] = best; bestDist[i] = bestD; }
      }
      prev[i] = head[h];
      head[h] = i;
    }
  }
  return { bestLen, bestDist };
}

// Length-limited Huffman lengths via package-merge (Moffat-Turpin), maxLen cap.
function limitedLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Array(n).fill(0);
  const syms = [];
  for (let s = 0; s < n; s++) if (freqs[s] > 0) syms.push(s);
  const m = syms.length;
  if (m === 0) return lengths;
  if (m === 1) { lengths[syms[0]] = 1; return lengths; }
  const cmp = (a, b) => a.f - b.f || (a.set[0] ?? 0) - (b.set[0] ?? 0);
  const orig = syms.map((s) => ({ f: freqs[s], set: [s] })).sort(cmp);
  let cur = orig;
  for (let lvl = 1; lvl < maxLen; lvl++) {
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) {
      packaged.push({ f: cur[i].f + cur[i + 1].f, set: cur[i].set.concat(cur[i + 1].set) });
    }
    packaged.sort(cmp);
    const merged = [];
    let a = 0, b = 0;
    while (a < packaged.length && b < orig.length) {
      if (cmp(packaged[a], orig[b]) <= 0) merged.push(packaged[a++]); else merged.push(orig[b++]);
    }
    while (a < packaged.length) merged.push(packaged[a++]);
    while (b < orig.length) merged.push(orig[b++]);
    cur = merged;
  }
  for (const item of cur.slice(0, 2 * m - 2)) for (const s of item.set) lengths[s]++;
  return lengths;
}
function canonicalCodes(lengths) {
  const maxLen = Math.max(...lengths);
  const blCount = new Array(maxLen + 1).fill(0);
  for (const l of lengths) if (l) blCount[l]++;
  const codes = new Array(lengths.length).fill(0);
  let code = 0;
  const next = new Array(maxLen + 1).fill(0);
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + (blCount[bits - 1] || 0)) << 1;
    next[bits] = code;
  }
  for (let s = 0; s < lengths.length; s++) {
    if (lengths[s]) codes[s] = next[lengths[s]]++;
  }
  // Validity: Kraft sum must be <= 1 (complete code => 1).
  let kraft = 0;
  for (const l of lengths) if (l) kraft += 2 ** -l;
  return { codes, valid: kraft <= 1.0000001 };
}

// DP over one block; returns the op path (arrays of {len, dist} / literal markers).
function dpParse(data, bs, be, bestLen, bestDist, litLen, distLen, lenCost, distCost) {
  const n = be - bs;
  const INF = 1 << 30;
  const cost = new Int32Array(n + 1).fill(INF);
  const prevPos = new Int32Array(n + 1);
  const opLen = new Int16Array(n + 1);
  const opDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === INF) continue;
    const gi = bs + i;
    const lc = c + litLen[data[gi]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; prevPos[i + 1] = i; opLen[i + 1] = 0; }
    const L = Math.min(bestLen[gi], n - i);
    if (L >= 3) {
      const dc = distCost[bestDist[gi]];
      let last = 0;
      for (const len of CAND_LENS) {
        if (len > L) break;
        const cc = c + lenCost[len] + dc;
        if (cc < cost[i + len]) { cost[i + len] = cc; prevPos[i + len] = i; opLen[i + len] = len; opDist[i + len] = bestDist[gi]; }
        last = len;
      }
      if (last < L) {
        const cc = c + lenCost[L] + dc;
        if (cc < cost[i + L]) { cost[i + L] = cc; prevPos[i + L] = i; opLen[i + L] = L; opDist[i + L] = bestDist[gi]; }
      }
    }
  }
  const ops = [];
  let j = n;
  while (j > 0) {
    const i = prevPos[j];
    const len = opLen[j];
    if (len === 0) ops.push({ lit: data[bs + i] });
    else ops.push({ len, dist: opDist[j] });
    j = i;
  }
  ops.reverse();
  return ops;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function emitDynamicBlock(bw, ops, litLen, distLen, isFinal) {
  const { codes: litCodes } = canonicalCodes(litLen);
  const { codes: distCodes } = canonicalCodes(distLen);
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i]) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLen[i]) { hdist = i + 1; break; }
  // RLE-encode the literal+distance lengths.
  const lens = [...litLen.slice(0, hlit), ...distLen.slice(0, hdist)];
  const rle = []; // entries: [symbol, extraBits, extraValue]
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); rle.push([18, 7, take - 11]); left -= take; }
      if (left >= 3) { rle.push([17, 3, left - 3]); left = 0; }
      while (left-- > 0) rle.push([0, 0, 0]);
    } else {
      rle.push([v, 0, 0]);
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); rle.push([16, 2, take - 3]); left -= take; }
      while (left-- > 0) rle.push([v, 0, 0]);
    }
    i += run;
  }
  const clFreq = new Array(19).fill(0);
  for (const [s] of rle) clFreq[s]++;
  const clLen = limitedLengths(clFreq, 7);
  const { codes: clCodes } = canonicalCodes(clLen);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]]) { hclen = k + 1; break; }
  bw.putBits(isFinal ? 1 : 0, 1);
  bw.putBits(2, 2); // dynamic Huffman
  bw.putBits(hlit - 257, 5);
  bw.putBits(hdist - 1, 5);
  bw.putBits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.putBits(clLen[CL_ORDER[k]], 3);
  for (const [s, eb, ev] of rle) {
    bw.putCode(clCodes[s], clLen[s]);
    if (eb) bw.putBits(ev, eb);
  }
  for (const op of ops) {
    if (op.lit !== undefined) {
      bw.putCode(litCodes[op.lit], litLen[op.lit]);
    } else {
      const ls = LEN_SYM[op.len];
      bw.putCode(litCodes[ls], litLen[ls]);
      if (LEN_EXT[op.len]) bw.putBits(op.len - LEN_BASE[ls - 257], LEN_EXT[op.len]);
      const ds = DIST_SYM[op.dist];
      bw.putCode(distCodes[ds], distLen[ds]);
      if (DIST_EXT[op.dist]) bw.putBits(op.dist - DIST_BASE[ds], DIST_EXT[op.dist]);
    }
  }
  bw.putCode(litCodes[256], litLen[256]);
}

// Lengths from a parse's symbol frequencies (complete code by construction).
// needLit / needDist mark every symbol the DP may still reference, so each gets
// a code: literal bytes present in the block, ALL length symbols (the DP may pick
// any match length), and the distance symbols of the block's found matches.
// Without this, the DP treats an uncoded symbol as free (length 0) and emits a
// path the writer cannot encode.
function lengthsFromOps(ops, needLit, needDist) {
  const litFreq = new Array(288).fill(0);
  const distFreq = new Array(30).fill(0);
  for (const op of ops) {
    if (op.lit !== undefined) litFreq[op.lit]++;
    else { litFreq[LEN_SYM[op.len]]++; distFreq[DIST_SYM[op.dist]]++; }
  }
  litFreq[256] = (litFreq[256] ?? 0) + 1;
  for (let b = 0; b < 256; b++) if (needLit[b]) litFreq[b]++;
  for (let s = 257; s <= 285; s++) litFreq[s]++;
  for (let d = 0; d < 30; d++) if (needDist[d]) distFreq[d]++;
  let litSyms = 0, distSyms = 0, onlyDist = -1;
  for (const f of litFreq) if (f) litSyms++;
  for (let s = 0; s < 30; s++) if (distFreq[s]) { distSyms++; onlyDist = s; }
  if (litSyms < 2) litFreq[0] = (litFreq[0] ?? 0) + 1;
  if (distSyms === 0) distFreq[0] = 1;
  // A single distance code of length 1 is a zlib edge case; give the code a
  // second symbol so it is a complete two-code alphabet instead.
  else if (distSyms === 1) distFreq[onlyDist === 0 ? 1 : 0] = 1;
  return { litLen: limitedLengths(litFreq, 15), distLen: limitedLengths(distFreq, 15) };
}
// Cheap lazy-greedy parse, only to seed the first DP round's cost model.
function greedyOps(data, bs, be, bestLen, bestDist) {
  const ops = [];
  let i = bs;
  while (i < be) {
    const L = Math.min(bestLen[i], be - i);
    if (L >= 3) {
      const L2 = i + 1 < be ? Math.min(bestLen[i + 1], be - i - 1) : 0;
      if (L2 > L) { ops.push({ lit: data[i] }); i++; continue; }
      ops.push({ len: L, dist: bestDist[i] });
      i += L;
    } else { ops.push({ lit: data[i] }); i++; }
  }
  return ops;
}

// One optimal-parse pass over the whole filtered stream; returns raw deflate bytes.
function optimalDeflate(data) {
  const { bestLen, bestDist } = findMatches(data);
  const bw = new BitWriter();
  const n = data.length;
  for (let bs = 0; bs < n; bs += BLOCK_SIZE) {
    const be = Math.min(n, bs + BLOCK_SIZE);
    const isFinal = be === n;
    // Symbols the DP may reference in this block (see lengthsFromOps).
    const needLit = new Uint8Array(256);
    const needDist = new Uint8Array(30);
    for (let i = bs; i < be; i++) {
      needLit[data[i]] = 1;
      if (bestLen[i] >= 3) needDist[DIST_SYM[bestDist[i]]] = 1;
    }
    // Seed lengths from a greedy parse, then 2 DP rounds with rebuilds.
    let { litLen, distLen } = lengthsFromOps(greedyOps(data, bs, be, bestLen, bestDist), needLit, needDist);
    if (!canonicalCodes(litLen).valid || !canonicalCodes(distLen).valid) {
      litLen = SAFE_LIT_LEN; distLen = SAFE_DIST_LEN;
    }
    let ops = null;
    for (let round = 0; round < 2; round++) {
      const lenCost = new Int32Array(259);
      for (let l = 3; l <= 258; l++) lenCost[l] = litLen[LEN_SYM[l]] + LEN_EXT[l];
      const distCost = new Int32Array(32769);
      for (let d = 1; d <= 32768; d++) distCost[d] = distLen[DIST_SYM[d]] + DIST_EXT[d];
      ops = dpParse(data, bs, be, bestLen, bestDist, litLen, distLen, lenCost, distCost);
      if (round === 1) break;
      const rebuilt = lengthsFromOps(ops, needLit, needDist);
      if (!canonicalCodes(rebuilt.litLen).valid || !canonicalCodes(rebuilt.distLen).valid) break;
      litLen = rebuilt.litLen;
      distLen = rebuilt.distLen;
    }
    emitDynamicBlock(bw, ops, litLen, distLen, isFinal);
  }
  return bw.finish();
}
function zlibWrap(rawDeflate, data) {
  const out = Buffer.alloc(2 + rawDeflate.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  rawDeflate.copy(out, 2);
  out.writeUInt32BE(adler32(data), 2 + rawDeflate.length);
  return out;
}
function compressFiltered(filtered) {
  const opt = optimalDeflate(filtered);
  const z9 = zlib.deflateRawSync(filtered, { level: 9 });
  return opt.length <= z9.length ? zlibWrap(opt, filtered) : zlibWrap(z9, filtered);
}

// ---- Main --------------------------------------------------------------------
for (const id of readdirSync(INPUT).sort()) {
  let inBuf;
  try { inBuf = readFileSync(join(INPUT, id, 'image.png')); } catch { continue; }
  const { w, h, rgba } = decodePNG(inBuf);
  const best = squeezeImage(rgba, w, h);
  const idat = compressFiltered(best.filtered);
  const out = encodePNG(w, h, best.form.colorType, best.form.plte, best.form.trns, idat);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'image.png'), out);
  console.log(`${id} ${w}x${h} ct=${best.form.colorType} in=${inBuf.length} out=${out.length}`);
}
