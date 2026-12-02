import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const FILL = 1, EMPTY = 2;

function mulberry(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function buildLine(clue, maxL) {
  const k = clue.length;
  const off = new Int32Array(k);
  let s = k + 1;
  for (let j = 0; j < k; j++) { off[j] = s; s += clue[j]; }
  const S = s;
  const nextE = new Int16Array(S).fill(-1);
  const nextF = new Int16Array(S).fill(-1);
  for (let j = 0; j <= k; j++) {
    nextE[j] = j;
    if (j < k) nextF[j] = off[j];
  }
  for (let j = 0; j < k; j++) {
    for (let t = 1; t <= clue[j]; t++) {
      const st = off[j] + t - 1;
      if (t < clue[j]) nextF[st] = st + 1;
      else nextE[st] = j + 1;
    }
  }
  const accept = new Uint8Array(S);
  accept[k] = 1;
  if (k > 0) accept[off[k - 1] + clue[k - 1] - 1] = 1;
  const bufN = (maxL + 1) * S;
  const sfl = new Int16Array(bufN), sfc = new Int32Array(maxL + 1);
  const seen = new Uint8Array(S);
  sfl[0] = 0; sfc[0] = 1;
  for (let i = 0; i < maxL; i++) {
    const r0 = i * S, r1 = (i + 1) * S;
    let n = 0;
    for (let t = 0; t < sfc[i]; t++) {
      const s = sfl[r0 + t];
      const ne = nextE[s]; if (ne >= 0 && !seen[ne]) { seen[ne] = 1; sfl[r1 + n++] = ne; }
      const nf = nextF[s]; if (nf >= 0 && !seen[nf]) { seen[nf] = 1; sfl[r1 + n++] = nf; }
    }
    sfc[i + 1] = n;
    for (let t = 0; t < n; t++) seen[sfl[r1 + t]] = 0;
  }
  return {
    clue, S, nextE, nextF, accept, sfl, sfc,
    fl: new Int16Array(bufN), bl: new Int16Array(bufN),
    fc: new Int32Array(maxL + 1), bc: new Int32Array(maxL + 1),
    stF: new Uint8Array(S), stB: new Uint8Array(S),
    al: new Float64Array(bufN), be: new Float64Array(2 * S),
    cost: new Float64Array(bufN), pick: new Int16Array(bufN),
    cnt: new Float64Array(bufN),
  };
}

function exactLine(ln, g, base, stride, L, changed) {
  const { S, nextE, nextF, accept, fl, bl, fc, bc, stF, stB } = ln;
  let allFixed = true;
  for (let i = 0; i < L; i++) if (g[base + i * stride] === 0) { allFixed = false; break; }
  if (allFixed) {
    fc[0] = 1; fl[0] = 0;
    for (let i = 0; i < L; i++) {
      const c = g[base + i * stride];
      const r0 = i * S, r1 = (i + 1) * S;
      let n = 0;
      for (let t = 0; t < fc[i]; t++) {
        const s = fl[r0 + t];
        const ns = c === FILL ? nextF[s] : nextE[s];
        if (ns >= 0 && !stF[ns]) { stF[ns] = 1; fl[r1 + n++] = ns; }
      }
      fc[i + 1] = n;
      for (let t = 0; t < n; t++) stF[fl[r1 + t]] = 0;
      if (n === 0) return -1;
    }
    for (let t = 0; t < fc[L]; t++) if (accept[fl[L * S + t]]) return 0;
    return -1;
  }
  fc[0] = 1; fl[0] = 0;
  for (let i = 0; i < L; i++) {
    const c = g[base + i * stride];
    const r0 = i * S, r1 = (i + 1) * S;
    let n = 0;
    for (let t = 0; t < fc[i]; t++) {
      const s = fl[r0 + t];
      if (c !== FILL) { const ns = nextE[s]; if (ns >= 0 && !stF[ns]) { stF[ns] = 1; fl[r1 + n++] = ns; } }
      if (c !== EMPTY) { const ns = nextF[s]; if (ns >= 0 && !stF[ns]) { stF[ns] = 1; fl[r1 + n++] = ns; } }
    }
    fc[i + 1] = n;
    for (let t = 0; t < n; t++) stF[fl[r1 + t]] = 0;
    if (n === 0) return -1;
  }
  let bn = 0;
  const rL = L * S;
  for (let t = 0; t < fc[L]; t++) {
    const s = fl[rL + t];
    if (accept[s]) { bl[rL + bn++] = s; stB[s] = 1; }
  }
  if (bn === 0) return -1;
  bc[L] = bn;
  for (let i = L - 1; i >= 0; i--) {
    const c = g[base + i * stride];
    const r0 = i * S;
    let n = 0;
    for (let t = 0; t < fc[i]; t++) {
      const s = fl[r0 + t];
      let v = 0;
      if (c !== FILL) { const ns = nextE[s]; if (ns >= 0 && stB[ns]) v = 1; }
      if (!v && c !== EMPTY) { const ns = nextF[s]; if (ns >= 0 && stB[ns]) v = 1; }
      if (v) bl[r0 + n++] = s;
    }
    bc[i] = n;
    for (let t = 0; t < bc[i + 1]; t++) stB[bl[(i + 1) * S + t]] = 0;
    for (let t = 0; t < n; t++) stB[bl[r0 + t]] = 1;
    if (n === 0) { for (let t = 0; t < n; t++) stB[bl[r0 + t]] = 0; return -1; }
  }
  for (let t = 0; t < bc[0]; t++) stB[bl[t]] = 0;
  let n = 0;
  for (let i = 0; i < L; i++) {
    const idx = base + i * stride;
    if (g[idx] !== 0) continue;
    const r0 = i * S, r1 = (i + 1) * S;
    for (let t = 0; t < bc[i + 1]; t++) stB[bl[r1 + t]] = 1;
    let canF = false, canE = false;
    for (let t = 0; t < fc[i]; t++) {
      const s = fl[r0 + t];
      if (!canF) { const ns = nextF[s]; if (ns >= 0 && stB[ns]) canF = true; }
      if (!canE) { const ns = nextE[s]; if (ns >= 0 && stB[ns]) canE = true; }
      if (canF && canE) break;
    }
    for (let t = 0; t < bc[i + 1]; t++) stB[bl[r1 + t]] = 0;
    if (!canF && !canE) return -1;
    if (canF !== canE) { g[idx] = canF ? FILL : EMPTY; changed.push(idx); n++; }
  }
  return n;
}

function weightedLine(ln, wf, we, L, out) {
  const { S, nextE, nextF, accept, sfl, sfc, al, be } = ln;
  al[0] = 1;
  for (let i = 0; i < L; i++) {
    const r0 = i * S, r1 = (i + 1) * S;
    const f = wf[i], e = we[i];
    for (let t = 0; t < sfc[i + 1]; t++) al[r1 + sfl[r1 + t]] = 0;
    for (let t = 0; t < sfc[i]; t++) {
      const s = sfl[r0 + t];
      const a = al[r0 + s]; if (a === 0) continue;
      const ne = nextE[s]; if (ne >= 0) al[r1 + ne] += a * e;
      const nf = nextF[s]; if (nf >= 0) al[r1 + nf] += a * f;
    }
    let sum = 0;
    for (let t = 0; t < sfc[i + 1]; t++) sum += al[r1 + sfl[r1 + t]];
    if (sum > 0) { const inv = 1 / sum; for (let t = 0; t < sfc[i + 1]; t++) al[r1 + sfl[r1 + t]] *= inv; }
  }
  let bs = 0;
  const rL = L * S;
  for (let t = 0; t < sfc[L]; t++) {
    const s = sfl[rL + t];
    be[s] = accept[s] ? 1 : 0;
    if (accept[s]) bs++;
  }
  if (bs > 0) { const inv = 1 / bs; for (let t = 0; t < sfc[L]; t++) be[sfl[rL + t]] *= inv; }
  for (let i = L - 1; i >= 0; i--) {
    const r0 = i * S;
    const f = wf[i], e = we[i];
    let F = 0, E = 0;
    for (let t = 0; t < sfc[i]; t++) {
      const s = sfl[r0 + t];
      const a = al[r0 + s]; if (a === 0) continue;
      const nf = nextF[s]; if (nf >= 0) F += a * f * be[nf];
      const ne = nextE[s]; if (ne >= 0) E += a * e * be[ne];
    }
    const tt = F + E;
    out[i] = tt > 0 ? F / tt : f;
    let sum = 0;
    for (let t = 0; t < sfc[i]; t++) {
      const s = sfl[r0 + t];
      let v = 0;
      const ne = nextE[s]; if (ne >= 0) v += e * be[ne];
      const nf = nextF[s]; if (nf >= 0) v += f * be[nf];
      be[S + s] = v; sum += v;
    }
    if (sum > 0) { const inv = 1 / sum; for (let t = 0; t < sfc[i]; t++) be[sfl[r0 + t]] = be[S + sfl[r0 + t]] * inv; }
    else for (let t = 0; t < sfc[i]; t++) be[sfl[r0 + t]] = 0;
  }
}

function blocksOk(clue, g, base, stride, L, fillVal) {
  let bi = 0, run = 0;
  for (let i = 0; i <= L; i++) {
    const filled = i < L && g[base + i * stride] === fillVal;
    if (filled) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++; run = 0;
    }
  }
  return bi === clue.length;
}

function verify(P, g) {
  const { W, H, rc, cc } = P;
  for (let r = 0; r < H; r++) if (!blocksOk(rc[r], g, r * W, 1, W, FILL)) return false;
  for (let c = 0; c < W; c++) if (!blocksOk(cc[c], g, c, W, H, FILL)) return false;
  return true;
}

function countUnknown(g) {
  let n = 0;
  for (let i = 0; i < g.length; i++) if (g[i] === 0) n++;
  return n;
}

function propagate(P, g, init) {
  const { W, H, rowLn, colLn } = P;
  const inq = new Uint8Array(W + H);
  const q = [];
  const push = (li) => { if (!inq[li]) { inq[li] = 1; q.push(li); } };
  if (init) for (const li of init) push(li);
  else for (let li = 0; li < W + H; li++) push(li);
  const changed = [];
  let head = 0;
  while (head < q.length) {
    const li = q[head++]; inq[li] = 0;
    changed.length = 0;
    let r;
    if (li < H) r = exactLine(rowLn[li], g, li * W, 1, W, changed);
    else r = exactLine(colLn[li - H], g, li - H, W, H, changed);
    P.work++;
    if (r < 0) { P._contraLine = li; return false; }
    if (P._trackChanged) for (const idx of changed) P._changed.push(idx);
    if (P._trackReasons) for (const idx of changed) { P.reason[idx] = li; P.fixTime[idx] = ++P._clock; }
    for (const idx of changed) push(li < H ? H + (idx % W) : (idx / W) | 0);
  }
  return true;
}

const EPS = 1e-12;
function clampP(p) { return p < EPS ? EPS : p > 1 - EPS ? 1 - EPS : p; }

function runBP(P, g, oldW, maxRounds, workEnd) {
  const { W, H, rowLn, colLn, rM, cM, bufF, bufE, bufP } = P;
  for (let round = 0; round < maxRounds; round++) {
    let maxD = 0;
    for (let r = 0; r < H; r++) {
      const base = r * W;
      let allFixed = true;
      for (let i = 0; i < W; i++) {
        const idx = base + i, gv = g[idx];
        if (gv === FILL) { bufF[i] = 1; bufE[i] = 0; }
        else if (gv === EMPTY) { bufF[i] = 0; bufE[i] = 1; }
        else { allFixed = false; const c = cM[idx]; bufF[i] = c; bufE[i] = 1 - c; }
      }
      if (allFixed) {
        for (let i = 0; i < W; i++) rM[base + i] = g[base + i] === FILL ? 1 : 0;
        continue;
      }
      weightedLine(rowLn[r], bufF, bufE, W, bufP);
      P.work += 3;
      for (let i = 0; i < W; i++) {
        const idx = base + i;
        if (g[idx] !== 0) { rM[idx] = g[idx] === FILL ? 1 : 0; continue; }
        const p = clampP(bufP[i]), c = clampP(cM[idx]);
        const cav = (p * (1 - c)) / (p * (1 - c) + (1 - p) * c);
        const nv = oldW * rM[idx] + (1 - oldW) * cav;
        const d = Math.abs(nv - rM[idx]); if (d > maxD) maxD = d;
        rM[idx] = nv;
      }
    }
    for (let c = 0; c < W; c++) {
      let allFixed = true;
      for (let i = 0; i < H; i++) {
        const idx = i * W + c, gv = g[idx];
        if (gv === FILL) { bufF[i] = 1; bufE[i] = 0; }
        else if (gv === EMPTY) { bufF[i] = 0; bufE[i] = 1; }
        else { allFixed = false; const a = rM[idx]; bufF[i] = a; bufE[i] = 1 - a; }
      }
      if (allFixed) {
        for (let i = 0; i < H; i++) cM[i * W + c] = g[i * W + c] === FILL ? 1 : 0;
        continue;
      }
      weightedLine(colLn[c], bufF, bufE, H, bufP);
      P.work += 3;
      for (let i = 0; i < H; i++) {
        const idx = i * W + c;
        if (g[idx] !== 0) { cM[idx] = g[idx] === FILL ? 1 : 0; continue; }
        const p = clampP(bufP[i]), a = clampP(rM[idx]);
        const cav = (p * (1 - a)) / (p * (1 - a) + (1 - p) * a);
        const nv = oldW * cM[idx] + (1 - oldW) * cav;
        const d = Math.abs(nv - cM[idx]); if (d > maxD) maxD = d;
        cM[idx] = nv;
      }
    }
    if ((maxD < 2e-4 || (round >= 40 && maxD < 1e-3) || (round >= 90 && maxD < 6e-3)) || P.work > workEnd) break;
    if (round % 25 === 24 && round >= 100) {
      let pol = 0;
      for (let idx = 0; idx < g.length; idx++) {
        if (g[idx] !== 0) { pol++; continue; }
        const a = clampP(rM[idx]), b = clampP(cM[idx]);
        const m = (a * b) / (a * b + (1 - a) * (1 - b));
        if (Math.abs(2 * m - 1) > 0.98) pol++;
      }
      if (P._prevPol !== undefined && pol > g.length * 0.97 && pol - P._prevPol < g.length * 0.001) break;
      P._prevPol = pol;
    }
  }
  P._prevPol = undefined;
  const marg = P.marg;
  for (let idx = 0; idx < g.length; idx++) {
    if (g[idx] !== 0) { marg[idx] = g[idx] === FILL ? 1 : 0; continue; }
    const a = clampP(rM[idx]), b = clampP(cM[idx]);
    marg[idx] = (a * b) / (a * b + (1 - a) * (1 - b));
  }
}

function runBPDirty(P, g, initLines, workEnd) {
  const { W, H, rowLn, colLn, rM, cM, bufF, bufE, bufP } = P;
  const inq = new Uint8Array(W + H);
  const q = [];
  const push = (li) => { if (!inq[li]) { inq[li] = 1; q.push(li); } };
  if (initLines) for (const li of initLines) push(li);
  else for (let li = 0; li < W + H; li++) push(li);
  let head = 0;
  const maxPops = (W + H) * 15;
  while (head < q.length && head < maxPops) {
    const li = q[head++]; inq[li] = 0;
    if (li < H) {
      const r = li, base = r * W;
      let allFixed = true;
      for (let i = 0; i < W; i++) {
        const idx = base + i, gv = g[idx];
        if (gv === FILL) { bufF[i] = 1; bufE[i] = 0; }
        else if (gv === EMPTY) { bufF[i] = 0; bufE[i] = 1; }
        else { allFixed = false; const c = cM[idx]; bufF[i] = c; bufE[i] = 1 - c; }
      }
      if (allFixed) { for (let i = 0; i < W; i++) rM[base + i] = g[base + i] === FILL ? 1 : 0; continue; }
      weightedLine(rowLn[r], bufF, bufE, W, bufP);
      P.work += 3;
      for (let i = 0; i < W; i++) {
        const idx = base + i;
        if (g[idx] !== 0) { rM[idx] = g[idx] === FILL ? 1 : 0; continue; }
        const p = clampP(bufP[i]), c = clampP(cM[idx]);
        const cav = (p * (1 - c)) / (p * (1 - c) + (1 - p) * c);
        const nv = 0.5 * rM[idx] + 0.5 * cav;
        if (Math.abs(nv - rM[idx]) > 3e-4) push(H + i);
        rM[idx] = nv;
      }
    } else {
      const c = li - H;
      let allFixed = true;
      for (let i = 0; i < H; i++) {
        const idx = i * W + c, gv = g[idx];
        if (gv === FILL) { bufF[i] = 1; bufE[i] = 0; }
        else if (gv === EMPTY) { bufF[i] = 0; bufE[i] = 1; }
        else { allFixed = false; const a = rM[idx]; bufF[i] = a; bufE[i] = 1 - a; }
      }
      if (allFixed) { for (let i = 0; i < H; i++) cM[i * W + c] = g[i * W + c] === FILL ? 1 : 0; continue; }
      weightedLine(colLn[c], bufF, bufE, H, bufP);
      P.work += 3;
      for (let i = 0; i < H; i++) {
        const idx = i * W + c;
        if (g[idx] !== 0) { cM[idx] = g[idx] === FILL ? 1 : 0; continue; }
        const p = clampP(bufP[i]), a = clampP(rM[idx]);
        const cav = (p * (1 - a)) / (p * (1 - a) + (1 - p) * a);
        const nv = 0.5 * cM[idx] + 0.5 * cav;
        if (Math.abs(nv - cM[idx]) > 3e-4) push(i);
        cM[idx] = nv;
      }
    }
    if (P.work > workEnd) break;
  }
  const marg = P.marg;
  for (let idx = 0; idx < g.length; idx++) {
    if (g[idx] !== 0) { marg[idx] = g[idx] === FILL ? 1 : 0; continue; }
    const a = clampP(rM[idx]), b = clampP(cM[idx]);
    marg[idx] = (a * b) / (a * b + (1 - a) * (1 - b));
  }
}

function roundGrid(P, g) {
  const out = new Int8Array(g.length);
  for (let i = 0; i < g.length; i++)
    out[i] = g[i] !== 0 ? g[i] : (P.marg[i] >= 0.5 ? FILL : EMPTY);
  return out;
}

function pickCandidates(P, g, K) {
  const { W, H } = P;
  const rowUnk = new Int32Array(H), colUnk = new Int32Array(W);
  const unk = [];
  for (let i = 0; i < g.length; i++) if (g[i] === 0) {
    unk.push(i); rowUnk[(i / W) | 0]++; colUnk[i % W]++;
  }
  const score = new Float64Array(g.length);
  for (const i of unk) {
    const mu = Math.min(rowUnk[(i / W) | 0], colUnk[i % W]);
    score[i] = Math.abs(2 * P.marg[i] - 1) + 1.5 / (1 + mu);
  }
  unk.sort((a, b) => score[b] - score[a] || a - b);
  P.work += Math.ceil(unk.length / 200);
  return unk.slice(0, K);
}

function dfs(P, g, budgetEnd, depth = 0) {
  if (P.work > budgetEnd) return null;
  if (countUnknown(g) === 0) return verify(P, g) ? g : null;
  let progress = true;
  while (progress && P.work <= budgetEnd) {
    progress = false;
    let cellProgress = true;
    while (cellProgress && P.work <= budgetEnd) {
      cellProgress = false;
      const unkN = countUnknown(g);
      const cands = pickCandidates(P, g, unkN > 2000 ? 200 : 28);
      if (cands.length === 0) break;
      for (const idx of cands) {
        if (g[idx] !== 0) continue;
        if (P.work > budgetEnd) return null;
        const r = (idx / P.W) | 0, c = idx % P.W;
        const init = [r, P.H + c];
        const gF = Int8Array.from(g); gF[idx] = FILL;
        const okF = propagate(P, gF, init);
        const gE = Int8Array.from(g); gE[idx] = EMPTY;
        const okE = propagate(P, gE, init);
        if (!okF && !okE) return null;
        if (!okF || !okE) {
          g[idx] = okF ? FILL : EMPTY;
          if (!propagate(P, g, init)) return null;
          cellProgress = true;
          if (countUnknown(g) === 0) return verify(P, g) ? g : null;
          continue;
        }
        let inter = 0;
        for (let i = 0; i < g.length; i++)
          if (g[i] === 0 && gF[i] !== 0 && gF[i] === gE[i]) { g[i] = gF[i]; inter++; }
        if (inter > 0) {
          if (!propagate(P, g, null)) return null;
          cellProgress = true;
          if (countUnknown(g) === 0) return verify(P, g) ? g : null;
        }
      }
    }
    if (P.work > budgetEnd) return null;
  }
  if (P.work > budgetEnd) return null;
  const top = pickCandidates(P, g, 1);
  if (top.length === 0) return verify(P, g) ? g : null;
  const idx = top[0];
  const r = (idx / P.W) | 0, c = idx % P.W;
  const first = P.marg[idx] >= 0.5 ? FILL : EMPTY;
  for (const v of [first, first === FILL ? EMPTY : FILL]) {
    const gg = Int8Array.from(g); gg[idx] = v;
    if (!propagate(P, gg, [r, P.H + c])) continue;
    const sol = dfs(P, gg, budgetEnd, depth + 1);
    if (sol) return sol;
    if (P.work > budgetEnd) return null;
  }
  return null;
}

function countArrangements(ln, g, base, stride, L, cap) {
  const { S, nextE, nextF, accept, cnt } = ln;
  for (let s = 0; s < S; s++) cnt[s] = 0;
  cnt[0] = 1;
  for (let i = 0; i < L; i++) {
    const c = g[base + i * stride];
    const r0 = i * S, r1 = (i + 1) * S;
    for (let s = 0; s < S; s++) cnt[r1 + s] = 0;
    for (let s = 0; s < S; s++) {
      const v = cnt[r0 + s]; if (v === 0) continue;
      if (c !== FILL) { const ns = nextE[s]; if (ns >= 0) { cnt[r1 + ns] += v; if (cnt[r1 + ns] > cap) cnt[r1 + ns] = cap + 1; } }
      if (c !== EMPTY) { const ns = nextF[s]; if (ns >= 0) { cnt[r1 + ns] += v; if (cnt[r1 + ns] > cap) cnt[r1 + ns] = cap + 1; } }
    }
  }
  let total = 0;
  for (let s = 0; s < S; s++) if (accept[s]) { total += cnt[L * S + s]; if (total > cap) return cap + 1; }
  return total;
}

function enumerateArrangements(P, ln, g, base, stride, L, maxEnum) {
  const { S, nextE, nextF, accept, fl, bl, fc, bc, stF, stB } = ln;
  fc[0] = 1; fl[0] = 0;
  for (let i = 0; i < L; i++) {
    const c = g[base + i * stride];
    const r0 = i * S, r1 = (i + 1) * S;
    let n = 0;
    for (let t = 0; t < fc[i]; t++) {
      const s = fl[r0 + t];
      if (c !== FILL) { const ns = nextE[s]; if (ns >= 0 && !stF[ns]) { stF[ns] = 1; fl[r1 + n++] = ns; } }
      if (c !== EMPTY) { const ns = nextF[s]; if (ns >= 0 && !stF[ns]) { stF[ns] = 1; fl[r1 + n++] = ns; } }
    }
    fc[i + 1] = n;
    for (let t = 0; t < n; t++) stF[fl[r1 + t]] = 0;
    if (n === 0) return [];
  }
  let bn = 0;
  const rL = L * S;
  for (let t = 0; t < fc[L]; t++) {
    const s = fl[rL + t];
    if (accept[s]) { bl[rL + bn++] = s; stB[s] = 1; }
  }
  if (bn === 0) return [];
  bc[L] = bn;
  for (let i = L - 1; i >= 0; i--) {
    const c = g[base + i * stride];
    const r0 = i * S;
    let n = 0;
    for (let t = 0; t < fc[i]; t++) {
      const s = fl[r0 + t];
      let v = 0;
      if (c !== FILL) { const ns = nextE[s]; if (ns >= 0 && stB[ns]) v = 1; }
      if (!v && c !== EMPTY) { const ns = nextF[s]; if (ns >= 0 && stB[ns]) v = 1; }
      if (v) bl[r0 + n++] = s;
    }
    bc[i] = n;
    for (let t = 0; t < bc[i + 1]; t++) stB[bl[(i + 1) * S + t]] = 0;
    for (let t = 0; t < n; t++) stB[bl[r0 + t]] = 1;
  }
  for (let t = 0; t < bc[0]; t++) stB[bl[t]] = 0;
  const out = [];
  const cur = new Int8Array(L);
  const genCap = 2048;
  const bset = new Uint8Array((L + 1) * S);
  for (let i = 0; i <= L; i++)
    for (let t = 0; t < bc[i]; t++) bset[i * S + bl[i * S + t]] = 1;
  const walk = (i, s, score) => {
    if (out.length >= genCap) return;
    if (i === L) { if (accept[s]) out.push({ cells: Int8Array.from(cur), score }); return; }
    const idx = base + i * stride;
    const c = g[idx];
    const m = Math.min(1 - 1e-6, Math.max(1e-6, P.marg[idx]));
    const order = m >= 0.5 ? [1, 0] : [0, 1];
    for (const v of order) {
      if (v === 1) {
        if (c === EMPTY) continue;
        const ns = nextF[s];
        if (ns >= 0 && bset[(i + 1) * S + ns]) { cur[i] = FILL; walk(i + 1, ns, score + Math.log(m)); }
      } else {
        if (c === FILL) continue;
        const ns = nextE[s];
        if (ns >= 0 && bset[(i + 1) * S + ns]) { cur[i] = EMPTY; walk(i + 1, ns, score + Math.log(1 - m)); }
      }
      if (out.length >= genCap) break;
    }
  };
  walk(0, 0, 0);
  out.sort((a, b) => b.score - a.score);
  return out.slice(0, maxEnum);
}

function lineDFS(P, g, budgetEnd, depth = 0, counts = null) {
  if (P.work > budgetEnd) return null;
  if (countUnknown(g) === 0) return verify(P, g) ? g : null;
  const { W, H, rowLn, colLn } = P;
  const unk = new Int32Array(W + H);
  for (let i = 0; i < g.length; i++) if (g[i] === 0) { unk[(i / W) | 0]++; unk[H + (i % W)]++; }
  if (!counts) counts = new Int32Array(W + H).fill(-1);
  const order = [];
  for (let li = 0; li < W + H; li++) if (unk[li] > 0) order.push(li);
  order.sort((a, b) => unk[a] - unk[b] || a - b);
  let bestLi = -1, bestCnt = Infinity, bestUnk = Infinity;
  for (const li of order) {
    if (bestCnt <= 60 && unk[li] > bestUnk + 12) break;
    let cnt = counts[li];
    if (cnt < 0) {
      const isRow = li < H;
      cnt = countArrangements(isRow ? rowLn[li] : colLn[li - H], g, isRow ? li * W : li - H, isRow ? 1 : W, isRow ? W : H, 50000);
      P.work++;
      counts[li] = cnt;
      if (P.work > budgetEnd) return null;
    }
    if (cnt === 0) return null;
    if (cnt < bestCnt || (cnt === bestCnt && unk[li] < bestUnk)) { bestCnt = cnt; bestUnk = unk[li]; bestLi = li; }
  }
  if (bestLi < 0) return verify(P, g) ? g : null;
  const childCounts = (changedCells) => {
    const c2 = Int32Array.from(counts);
    for (const idx of changedCells) { c2[(idx / W) | 0] = -1; c2[H + (idx % W)] = -1; }
    return c2;
  };
  if (bestCnt > 512) {
    const idx = pickBranchCell(P, g, false);
    if (idx < 0) return verify(P, g) ? g : null;
    const r = (idx / W) | 0, c = idx % W;
    const first = P.marg[idx] >= 0.5 ? FILL : EMPTY;
    for (const v of [first, first === FILL ? EMPTY : FILL]) {
      const gg = Int8Array.from(g); gg[idx] = v;
      P._trackChanged = true; P._changed = [idx];
      const ok = propagate(P, gg, [r, H + c]);
      P._trackChanged = false;
      if (!ok) continue;
      const sol = lineDFS(P, gg, budgetEnd, depth + 1, childCounts(P._changed));
      if (sol) return sol;
      if (P.work > budgetEnd) return null;
    }
    return null;
  }
  const isRow = bestLi < H;
  const ln = isRow ? rowLn[bestLi] : colLn[bestLi - H];
  const base = isRow ? bestLi * W : bestLi - H;
  const stride = isRow ? 1 : W;
  const L = isRow ? W : H;
  const arrs = enumerateArrangements(P, ln, g, base, stride, L, 512);
  P.work += arrs.length;
  for (const arr of arrs) {
    const gg = Int8Array.from(g);
    const changedCells = [];
    for (let i = 0; i < L; i++) { const idx = base + i * stride; gg[idx] = arr.cells[i]; changedCells.push(idx); }
    P._trackChanged = true; P._changed = changedCells;
    const ok = propagate(P, gg, [bestLi]);
    P._trackChanged = false;
    if (!ok) continue;
    const sol = lineDFS(P, gg, budgetEnd, depth + 1, childCounts(P._changed));
    if (sol) return sol;
    if (P.work > budgetEnd) return null;
  }
  return null;
}

function pickBranchCell(P, g, randomized) {
  const { W, H, rowLn, colLn } = P;
  const unk = new Int32Array(W + H);
  for (let i = 0; i < g.length; i++) if (g[i] === 0) { unk[(i / W) | 0]++; unk[H + (i % W)]++; }
  const order = [];
  for (let li = 0; li < W + H; li++) if (unk[li] > 0) order.push(li);
  if (order.length === 0) return -1;
  order.sort((a, b) => unk[a] - unk[b] || a - b);
  let bestLi = -1, bestCnt = Infinity, bestUnk = Infinity;
  for (const li of order) {
    if (bestCnt <= 200 && unk[li] > bestUnk + 12) break;
    const isRow = li < H;
    const cnt = countArrangements(isRow ? rowLn[li] : colLn[li - H], g, isRow ? li * W : li - H, isRow ? 1 : W, isRow ? W : H, 50000);
    P.work++;
    if (cnt === 0) return -2;
    if (cnt < bestCnt || (cnt === bestCnt && unk[li] < bestUnk)) { bestCnt = cnt; bestUnk = unk[li]; bestLi = li; }
  }
  const isRow = bestLi < H;
  const base = isRow ? bestLi * W : bestLi - H;
  const stride = isRow ? 1 : W;
  const L = isRow ? W : H;
  const cand = [];
  for (let i = 0; i < L; i++) {
    const idx = base + i * stride;
    if (g[idx] !== 0) continue;
    cand.push([idx, (1 - Math.abs(2 * P.marg[idx] - 1)) + 0.3 * Math.abs(P.rM[idx] - P.cM[idx])]);
  }
  cand.sort((a, b) => b[1] - a[1] || a[0] - b[0]);
  if (randomized && cand.length > 1) {
    const top = cand.slice(0, 5);
    let tot = 0;
    const wts = top.map((_, i) => { const w = 1 / (i + 1); tot += w; return w; });
    let x = P.rand() * tot;
    for (let i = 0; i < top.length; i++) { x -= wts[i]; if (x <= 0) return top[i][0]; }
  }
  return cand[0][0];
}

function cbjDFS(P, base, budgetEnd) {
  const { W, H } = P;
  const N = W * H;
  P.reason = new Int32Array(N).fill(-3);
  P.fixTime = new Int32Array(N);
  P.branchDepth = new Int32Array(N);
  P._clock = 0;
  P.probeDepths = new Array(N).fill(null);
  const expandConflict = (g, line) => {
    const set = new Set();
    const visited = new Uint8Array(N);
    const stack = [];
    const pushLineCells = (li, beforeTime) => {
      if (li < H) { for (let c = 0; c < W; c++) { const i = li * W + c; if (g[i] !== 0 && P.fixTime[i] < beforeTime && !visited[i]) { visited[i] = 1; stack.push(i); } } }
      else { const c = li - H; for (let r = 0; r < H; r++) { const i = r * W + c; if (g[i] !== 0 && P.fixTime[i] < beforeTime && !visited[i]) { visited[i] = 1; stack.push(i); } } }
    };
    pushLineCells(line, Infinity);
    let expansions = 0;
    while (stack.length) {
      const x = stack.pop();
      expansions++;
      if (P.reason[x] === -2) set.add(P.branchDepth[x]);
      else if (P.reason[x] === -4) { for (const d of P.probeDepths[x]) set.add(d); }
      else if (P.reason[x] >= 0) pushLineCells(P.reason[x], P.fixTime[x]);
    }
    P.work += Math.ceil(expansions / 100);
    return set;
  };
  const expandFromCell = (g, y, excludeDepth) => {
    const set = new Set();
    const visited = new Uint8Array(N);
    const stack = [y];
    visited[y] = 1;
    let expansions = 0;
    while (stack.length) {
      const x = stack.pop();
      expansions++;
      if (P.reason[x] === -2) { if (P.branchDepth[x] !== excludeDepth) set.add(P.branchDepth[x]); }
      else if (P.reason[x] === -4) { for (const d of P.probeDepths[x]) if (d !== excludeDepth) set.add(d); }
      else if (P.reason[x] >= 0) {
        const li = P.reason[x], bt = P.fixTime[x];
        if (li < H) { for (let c = 0; c < W; c++) { const i = li * W + c; if (g[i] !== 0 && P.fixTime[i] < bt && !visited[i]) { visited[i] = 1; stack.push(i); } } }
        else { const c = li - H; for (let r = 0; r < H; r++) { const i = r * W + c; if (g[i] !== 0 && P.fixTime[i] < bt && !visited[i]) { visited[i] = 1; stack.push(i); } } }
      }
    }
    P.work += Math.ceil(expansions / 100);
    return set;
  };
  const nogoods = [];
  const nogoodIndex = new Map();
  const decIdx = [], decVal = [];
  let matchedNogood = -1;
  const litKey = (idx, v) => idx * 2 + (v === FILL ? 1 : 0);
  const learnNogood = (depths) => {
    if (depths.size === 0 || depths.size > 14 || nogoods.length >= 8000) return;
    const lits = [];
    for (const d of depths) lits.push(litKey(decIdx[d], decVal[d]));
    lits.sort((a, b) => a - b);
    const sig = lits.join(',');
    if (nogoodIndex.has('sig:' + sig)) return;
    const id = nogoods.length;
    nogoods.push({ lits, match: lits.length });
    nogoodIndex.set('sig:' + sig, id);
    for (const k of lits) {
      if (!nogoodIndex.has(k)) nogoodIndex.set(k, []);
      nogoodIndex.get(k).push(id);
    }
  };
  const pushDecision = (idx, v) => {
    decIdx.push(idx); decVal.push(v);
    const ids = nogoodIndex.get(litKey(idx, v));
    if (ids) for (const id of ids) {
      nogoods[id].match++;
      if (nogoods[id].match === nogoods[id].lits.length) matchedNogood = id;
    }
  };
  const popDecision = (idx, v) => {
    decIdx.pop(); decVal.pop();
    const ids = nogoodIndex.get(litKey(idx, v));
    if (ids) for (const id of ids) nogoods[id].match--;
    matchedNogood = -1;
  };
  const nogoodConflict = (id) => {
    const set = new Set();
    for (const k of nogoods[id].lits) set.add(P.branchDepth[(k / 2) | 0]);
    return set;
  };
  let attemptBudget = budgetEnd;
  let randomized = false;
  const rec = (g, depth, init) => {
    P._trackReasons = true;
    const ok = propagate(P, g, init);
    P._trackReasons = false;
    if (!ok) {
      const conflict = expandConflict(g, P._contraLine);
      learnNogood(conflict);
      return { conflict };
    }
    if (countUnknown(g) === 0) return verify(P, g) ? { sol: g } : { conflict: new Set() };
    if (P.work > attemptBudget) return { conflict: new Set(), exhausted: true };
    let probing = true, probeRounds = 0;
    while (probing && probeRounds < 2 && P.work <= attemptBudget) {
      probing = false;
      probeRounds++;
      const rowUnk = new Int32Array(H), colUnk = new Int32Array(W);
      for (let i = 0; i < g.length; i++) if (g[i] === 0) { rowUnk[(i / W) | 0]++; colUnk[i % W]++; }
      const cand = [];
      for (let i = 0; i < g.length; i++) if (g[i] === 0) cand.push(i);
      const sScore = (i) => (1 - Math.abs(2 * P.marg[i] - 1)) * 2
        + Math.abs(P.rM[i] - P.cM[i])
        + 1.5 / (1 + Math.min(rowUnk[(i / W) | 0], colUnk[i % W]));
      cand.sort((a, b) => sScore(b) - sScore(a) || a - b);
      for (const idx of cand.slice(0, 10)) {
        if (g[idx] !== 0) continue;
        if (P.work > attemptBudget) return { conflict: new Set(), exhausted: true };
        const r = (idx / W) | 0, c = idx % W;
        const runTrial = (v) => {
          const gt = Int8Array.from(g);
          gt[idx] = v;
          P.reason[idx] = -2; P.branchDepth[idx] = depth; P.fixTime[idx] = ++P._clock;
          P._trackReasons = true;
          const okT = propagate(P, gt, [r, H + c]);
          P._trackReasons = false;
          return { gt, okT, contraLine: P._contraLine, conflict: okT ? null : expandConflict(gt, P._contraLine) };
        };
        const tF = runTrial(FILL);
        const snapF = { reason: Int32Array.from(P.reason), fixTime: Int32Array.from(P.fixTime) };
        const tE = runTrial(EMPTY);
        if (!tF.okT && !tE.okT) {
          const conflict = tF.conflict;
          for (const d of tE.conflict) conflict.add(d);
          conflict.delete(depth);
          learnNogood(conflict);
          return { conflict };
        }
        if (!tF.okT || !tE.okT) {
          const conflict = (!tF.okT ? tF : tE).conflict;
          conflict.delete(depth);
          g[idx] = !tF.okT ? EMPTY : FILL;
          P.reason[idx] = -4; P.probeDepths[idx] = [...conflict]; P.fixTime[idx] = ++P._clock;
          P._trackReasons = true;
          const okP = propagate(P, g, [r, H + c]);
          P._trackReasons = false;
          if (!okP) {
            const cf = expandConflict(g, P._contraLine);
            learnNogood(cf);
            return { conflict: cf };
          }
          probing = true;
          if (countUnknown(g) === 0) return verify(P, g) ? { sol: g } : { conflict: new Set() };
          continue;
        }
        const interCells = [];
        for (let i = 0; i < g.length; i++)
          if (g[i] === 0 && tF.gt[i] !== 0 && tF.gt[i] === tE.gt[i]) interCells.push(i);
        let inter = 0;
        if (interCells.length) {
          const depsMap = new Map();
          for (const i of interCells) depsMap.set(i, expandFromCell(tE.gt, i, depth));
          const curReason = P.reason, curFix = P.fixTime;
          P.reason = snapF.reason; P.fixTime = snapF.fixTime;
          for (const i of interCells) {
            const deps = depsMap.get(i);
            for (const d of expandFromCell(tF.gt, i, depth)) deps.add(d);
          }
          P.reason = curReason; P.fixTime = curFix;
          for (const i of interCells) {
            g[i] = tF.gt[i];
            P.reason[i] = -4; P.probeDepths[i] = [...depsMap.get(i)]; P.fixTime[i] = ++P._clock;
            inter++;
          }
        }
        if (inter > 0) {
          P._trackReasons = true;
          const okP = propagate(P, g, null);
          P._trackReasons = false;
          if (!okP) {
            const cf = expandConflict(g, P._contraLine);
            learnNogood(cf);
            return { conflict: cf };
          }
          probing = true;
          if (countUnknown(g) === 0) return verify(P, g) ? { sol: g } : { conflict: new Set() };
        }
      }
    }
    if (P.work > attemptBudget) return { conflict: new Set(), exhausted: true };
    const idx = pickBranchCell(P, g, randomized);
    if (idx === -1) return verify(P, g) ? { sol: g } : { conflict: new Set() };
    if (idx === -2) {
      let conflict = new Set();
      for (let li = 0; li < W + H; li++) {
        const isRow = li < H;
        if (countArrangements(isRow ? P.rowLn[li] : P.colLn[li - H], g, isRow ? li * W : li - H, isRow ? 1 : W, isRow ? W : H, 1) === 0) {
          conflict = expandConflict(g, li);
          break;
        }
      }
      learnNogood(conflict);
      return { conflict };
    }
    const r = (idx / W) | 0, c = idx % W;
    let first = P.marg[idx] >= 0.5 ? FILL : EMPTY;
    if (randomized && P.rand() < 0.12) first = first === FILL ? EMPTY : FILL;
    const acc = new Set();
    for (const v of [first, first === FILL ? EMPTY : FILL]) {
      const gg = Int8Array.from(g);
      gg[idx] = v;
      P.reason[idx] = -2; P.branchDepth[idx] = depth; P.fixTime[idx] = ++P._clock;
      pushDecision(idx, v);
      let res;
      if (matchedNogood >= 0) res = { conflict: nogoodConflict(matchedNogood) };
      else res = rec(gg, depth + 1, [r, H + c]);
      popDecision(idx, v);
      if (res.sol) return res;
      if (res.exhausted) return res;
      if (!res.conflict.has(depth)) return res;
      for (const d of res.conflict) if (d !== depth) acc.add(d);
      if (P.work > attemptBudget) return { conflict: acc, exhausted: true };
    }
    return { conflict: acc };
  };
  const luby = [1, 1, 2, 1, 1, 2, 4, 1, 1, 2, 1, 1, 2, 4, 8];
  for (let attempt = 0; P.work <= budgetEnd; attempt++) {
    randomized = attempt > 0;
    const slice = attempt === 0 ? 250000 : 20000 * luby[attempt % luby.length];
    attemptBudget = Math.min(budgetEnd, P.work + slice);
    decIdx.length = 0; decVal.length = 0;
    for (const ng of nogoods) ng.match = 0;
    matchedNogood = -1;
    const res = rec(Int8Array.from(base), 0, null);
    if (res.sol) return res.sol;
    if (!res.exhausted) return null;
  }
  return null;
}

function flipDFS(P, base, budgetEnd, D) {
  const { W, H, rc, cc } = P;
  const rounded = roundGrid(P, base);
  const violR = new Uint8Array(H), violC = new Uint8Array(W);
  for (let r = 0; r < H; r++) violR[r] = blocksOk(rc[r], rounded, r * W, 1, W, FILL) ? 0 : 1;
  for (let c = 0; c < W; c++) violC[c] = blocksOk(cc[c], rounded, c, W, H, FILL) ? 0 : 1;
  const countFlips = (g) => {
    let f = 0;
    for (let i = 0; i < g.length; i++) if (g[i] !== 0 && g[i] !== rounded[i]) f++;
    return f;
  };
  const suspicious = (g, K) => {
    const rowUnk = new Int32Array(H), colUnk = new Int32Array(W);
    for (let i = 0; i < g.length; i++) if (g[i] === 0) { rowUnk[(i / W) | 0]++; colUnk[i % W]++; }
    const cand = [];
    for (let i = 0; i < g.length; i++) if (g[i] === 0) cand.push(i);
    const score = (i) => {
      const r = (i / W) | 0, c = i % W;
      return (1 - Math.abs(2 * P.marg[i] - 1)) * 2
        + (violR[r] || violC[c] ? 1 : 0)
        + Math.abs(P.rM[i] - P.cM[i])
        + 1.5 / (1 + Math.min(rowUnk[r], colUnk[c]));
    };
    cand.sort((a, b) => score(b) - score(a) || a - b);
    return cand.slice(0, K);
  };
  const rec = (g, flips) => {
    if (P.work > budgetEnd) return null;
    if (countUnknown(g) === 0) return verify(P, g) ? g : null;
    let progress = true;
    while (progress && P.work <= budgetEnd) {
      progress = false;
      for (const idx of suspicious(g, 12)) {
        if (g[idx] !== 0) continue;
        if (P.work > budgetEnd) return null;
        const r = (idx / W) | 0, c = idx % W;
        const init = [r, H + c];
        const gF = Int8Array.from(g); gF[idx] = FILL;
        const okF = propagate(P, gF, init);
        const gE = Int8Array.from(g); gE[idx] = EMPTY;
        const okE = propagate(P, gE, init);
        if (!okF && !okE) return null;
        if (!okF || !okE) {
          g[idx] = okF ? FILL : EMPTY;
          if (!propagate(P, g, init)) return null;
          if (countFlips(g) > D) return null;
          progress = true;
          if (countUnknown(g) === 0) return verify(P, g) ? g : null;
          continue;
        }
        let inter = 0;
        for (let i = 0; i < g.length; i++)
          if (g[i] === 0 && gF[i] !== 0 && gF[i] === gE[i]) { g[i] = gF[i]; inter++; }
        if (inter > 0) {
          if (!propagate(P, g, null)) return null;
          if (countFlips(g) > D) return null;
          progress = true;
          if (countUnknown(g) === 0) return verify(P, g) ? g : null;
        }
      }
    }
    if (P.work > budgetEnd) return null;
    const top = suspicious(g, 1);
    if (top.length === 0) return verify(P, g) ? g : null;
    const idx = top[0];
    const r = (idx / W) | 0, c = idx % W;
    const first = rounded[idx];
    for (const v of [first, first === FILL ? EMPTY : FILL]) {
      const gg = Int8Array.from(g); gg[idx] = v;
      if (!propagate(P, gg, [r, H + c])) continue;
      const f2 = countFlips(gg);
      if (f2 > D) continue;
      const sol = rec(gg, f2);
      if (sol) return sol;
      if (P.work > budgetEnd) return null;
    }
    return null;
  };
  const g0 = Int8Array.from(base);
  if (!propagate(P, g0, null)) return null;
  if (countFlips(g0) > D) return null;
  return rec(g0, countFlips(g0));
}

function conflictRepair(P, base, budgetEnd, margB = null) {
  const { W, H, rc, cc, rowLn, colLn } = P;
  const rounded = roundGrid(P, base);
  if (verify(P, rounded)) return rounded;
  const violR = new Uint8Array(H), violC = new Uint8Array(W);
  for (let r = 0; r < H; r++) violR[r] = blocksOk(rc[r], rounded, r * W, 1, W, FILL) ? 0 : 1;
  for (let c = 0; c < W; c++) violC[c] = blocksOk(cc[c], rounded, c, W, H, FILL) ? 0 : 1;
  let roundedB = null;
  if (margB) {
    roundedB = new Int8Array(base.length);
    for (let i = 0; i < base.length; i++)
      roundedB[i] = base[i] !== 0 ? base[i] : (margB[i] >= 0.5 ? FILL : EMPTY);
    if (verify(P, roundedB)) return roundedB;
    for (let r = 0; r < H; r++) if (!blocksOk(rc[r], roundedB, r * W, 1, W, FILL)) violR[r] = 1;
    for (let c = 0; c < W; c++) if (!blocksOk(cc[c], roundedB, c, W, H, FILL)) violC[c] = 1;
  }
  const pol = (i) => Math.min(Math.abs(2 * P.marg[i] - 1), margB ? Math.abs(2 * margB[i] - 1) : 1);
  const g = Int8Array.from(base);
  for (let idx = 0; idx < g.length; idx++) {
    if (g[idx] !== 0) continue;
    const r = (idx / W) | 0, c = idx % W;
    if (violR[r] || violC[c]) continue;
    if (pol(idx) < 0.99) continue;
    if (roundedB && roundedB[idx] !== rounded[idx]) continue;
    g[idx] = rounded[idx];
  }
  let slice = 20000;
  for (let iter = 0; iter < 64; iter++) {
    if (P.work > budgetEnd) return null;
    const gg = Int8Array.from(g);
    const okProp = propagate(P, gg, null);
    if (okProp && countUnknown(gg) === 0) { if (verify(P, gg)) return gg; }
    let sol = null, exhausted = false;
    if (okProp) {
      const end = Math.min(budgetEnd, P.work + slice);
      sol = dfs(P, Int8Array.from(gg), end);
      if (sol) return sol;
      exhausted = P.work >= end - 1;
      if (exhausted) {
        const end2 = Math.min(budgetEnd, P.work + slice * 2);
        sol = lineDFS(P, Int8Array.from(gg), end2);
        if (sol) return sol;
        exhausted = P.work >= end2 - 1;
      }
    }
    if (exhausted && slice < 160000) { slice *= 2; continue; }
    const badLine = new Uint8Array(W + H);
    for (let r = 0; r < H; r++) if (countArrangements(rowLn[r], gg, r * W, 1, W, 1) === 0) badLine[r] = 1;
    for (let c = 0; c < W; c++) if (countArrangements(colLn[c], gg, c, W, H, 1) === 0) badLine[H + c] = 1;
    P.work += W + H;
    const rowUnk = new Uint8Array(H), colUnk = new Uint8Array(W);
    for (let i = 0; i < gg.length; i++) if (gg[i] === 0) { rowUnk[(i / W) | 0] = 1; colUnk[i % W] = 1; }
    let cand = [];
    for (let i = 0; i < g.length; i++) {
      if (g[i] === 0 || base[i] !== 0) continue;
      const r = (i / W) | 0, c = i % W;
      if (badLine[r] || badLine[H + c] || rowUnk[r] || colUnk[c]) cand.push(i);
    }
    if (cand.length === 0) {
      for (let i = 0; i < g.length; i++) if (g[i] !== 0 && base[i] === 0) cand.push(i);
    }
    if (cand.length === 0) return null;
    cand.sort((a, b) => pol(a) - pol(b) || a - b);
    cand = cand.slice(0, 140);
    const unkBefore = countUnknown(gg);
    const scored = [];
    for (const idx of cand) {
      if (P.work > budgetEnd) return null;
      const trial = Int8Array.from(g);
      trial[idx] = g[idx] === FILL ? EMPTY : FILL;
      const r = (idx / W) | 0, c = idx % W;
      const ok = propagate(P, trial, [r, H + c]);
      let score = -1e9;
      if (ok && propagate(P, trial, null)) score = unkBefore - countUnknown(trial);
      scored.push([score, idx]);
    }
    scored.sort((a, b) => b[0] - a[0] || pol(a[1]) - pol(b[1]) || a[1] - b[1]);
    const freeN = Math.min(scored.length, 16 + iter * 3, 48);
    for (let t = 0; t < freeN; t++) g[scored[t][1]] = 0;
  }
  return null;
}

function decimationSolve(P, g, budgetEnd, depth = 0, dirtyLines = null) {
  if (P.work > budgetEnd) return null;
  if (!propagate(P, g, null)) return null;
  if (countUnknown(g) === 0) return verify(P, g) ? g : null;
  const { W, H, rowLn, colLn } = P;
  const rSave = Float64Array.from(P.rM), cSave = Float64Array.from(P.cM);
  runBPDirty(P, g, dirtyLines, budgetEnd);
  const rg = roundGrid(P, g);
  if (verify(P, rg)) return rg;
  const cand = [];
  for (let i = 0; i < g.length; i++) if (g[i] === 0) cand.push(i);
  cand.sort((a, b) => (Math.abs(2 * P.marg[b] - 1) - Math.abs(2 * P.marg[a] - 1)) || a - b);
  const batch = cand.slice(0, Math.min(40, cand.length));
  const rNode = Float64Array.from(P.rM), cNode = Float64Array.from(P.cM);
  let flipCands = [];
  const collectFlips = (gg) => {
    const badLine = new Uint8Array(W + H);
    for (let r = 0; r < H; r++) if (countArrangements(rowLn[r], gg, r * W, 1, W, 1) === 0) badLine[r] = 1;
    for (let c = 0; c < W; c++) if (countArrangements(colLn[c], gg, c, W, H, 1) === 0) badLine[H + c] = 1;
    P.work += W + H;
    const rowUnk = new Uint8Array(H), colUnk = new Uint8Array(W);
    for (let i = 0; i < gg.length; i++) if (gg[i] === 0) { rowUnk[(i / W) | 0] = 1; colUnk[i % W] = 1; }
    const pol = (i) => Math.abs(2 * P.marg[i] - 1);
    const scored = [];
    for (const i of batch) {
      const r = (i / W) | 0, c = i % W;
      if (badLine[r] || badLine[H + c]) scored.push([0, i]);
      else if (rowUnk[r] || colUnk[c]) scored.push([1, i]);
    }
    scored.sort((a, b) => a[0] - b[0] || pol(a[1]) - pol(b[1]) || a[1] - b[1]);
    flipCands = scored.slice(0, 8).map((s) => s[1]);
  };
  const tryBatch = (flipIdx) => {
    P.rM.set(rNode); P.cM.set(cNode);
    const gg = Int8Array.from(g);
    const changedCells = [];
    for (const i of batch) { gg[i] = i === flipIdx ? (rg[i] === FILL ? EMPTY : FILL) : rg[i]; changedCells.push(i); }
    P._trackChanged = true; P._changed = changedCells;
    const ok = propagate(P, gg, null);
    P._trackChanged = false;
    if (!ok) { collectFlips(gg); return null; }
    if (countUnknown(gg) === 0) return verify(P, gg) ? gg : null;
    if (countUnknown(gg) <= 600) {
      let sol = dfs(P, Int8Array.from(gg), Math.min(budgetEnd, P.work + 40000));
      if (sol) return sol;
      sol = lineDFS(P, Int8Array.from(gg), Math.min(budgetEnd, P.work + 40000));
      if (sol) return sol;
      if (P.work > budgetEnd) return null;
      collectFlips(gg);
      return null;
    }
    const dirty = new Set();
    for (const idx of P._changed) { dirty.add((idx / W) | 0); dirty.add(H + (idx % W)); }
    const sol = decimationSolve(P, gg, budgetEnd, depth + 1, [...dirty]);
    if (!sol) collectFlips(gg);
    return sol;
  };
  let sol = tryBatch(-1);
  if (sol) return sol;
  const flipSet = [...new Set([...flipCands, ...batch.slice(-4)])];
  for (const fi of flipSet) {
    if (P.work > budgetEnd) break;
    sol = tryBatch(fi);
    if (sol) return sol;
  }
  P.rM.set(rSave); P.cM.set(cSave);
  return null;
}

function ladder(P, base, budgetEnd = P.cap) {
  const { W, H, rc, cc } = P;
  const rounded = roundGrid(P, base);
  if (verify(P, rounded)) return rounded;
  const violR = new Uint8Array(H), violC = new Uint8Array(W);
  for (let r = 0; r < H; r++) violR[r] = blocksOk(rc[r], rounded, r * W, 1, W, FILL) ? 0 : 1;
  for (let c = 0; c < W; c++) violC[c] = blocksOk(cc[c], rounded, c, W, H, FILL) ? 0 : 1;
  const expandLines = (viol, n, d) => {
    const out = new Uint8Array(n);
    for (let i = 0; i < n; i++) if (viol[i])
      for (let j = Math.max(0, i - d); j <= Math.min(n - 1, i + d); j++) out[j] = 1;
    return out;
  };
  for (const [thr, expand] of [[0.9, 0], [0.99, 1], [0.999, 2], [0.999, 4], [Infinity, Infinity]]) {
    if (P.work > budgetEnd) break;
    const nearR = expand === Infinity ? null : expandLines(violR, H, expand);
    const nearC = expand === Infinity ? null : expandLines(violC, W, expand);
    const g = Int8Array.from(base);
    for (let idx = 0; idx < g.length; idx++) {
      if (g[idx] !== 0) continue;
      const r = (idx / W) | 0, c = idx % W;
      if (violR[r] || violC[c]) continue;
      if (nearR && (nearR[r] || nearC[c])) continue;
      if (expand >= 1 && Math.abs(P.rM[idx] - P.cM[idx]) > 0.5) continue;
      if (Math.abs(2 * P.marg[idx] - 1) < thr) continue;
      g[idx] = rounded[idx];
    }
    if (!propagate(P, g, null)) continue;
    if (countUnknown(g) === 0) { if (verify(P, g)) return g; continue; }
    const slice = thr === Infinity ? Math.max(3000, (budgetEnd - P.work) * 0.25) : 35000;
    let sol = dfs(P, Int8Array.from(g), Math.min(budgetEnd, P.work + slice));
    if (sol) return sol;
    const slice2 = thr === Infinity ? Math.max(3000, (budgetEnd - P.work) * 0.75) : 20000;
    sol = lineDFS(P, Int8Array.from(g), Math.min(budgetEnd, P.work + slice2));
    if (sol) return sol;
  }
  return null;
}

function lineBest(P, ln, fg, base, stride, L) {
  const { S, nextE, nextF, accept, cost, pick } = ln;
  const INF = 1e18;
  for (let s = 0; s < S; s++) cost[s] = INF;
  cost[0] = 0;
  for (let i = 0; i < L; i++) {
    const idx = base + i * stride;
    const cur = fg[idx], fx = P.fixed[idx], m = P.marg[idx];
    let cF = (cur === 1 ? 0 : 1) - 0.02 * m + P.rand() * 0.002;
    let cE = (cur === 0 ? 0 : 1) - 0.02 * (1 - m) + P.rand() * 0.002;
    if (fx === FILL) cE += 1000;
    if (fx === EMPTY) cF += 1000;
    const r0 = i * S, r1 = (i + 1) * S;
    for (let s = 0; s < S; s++) cost[r1 + s] = INF;
    for (let s = 0; s < S; s++) {
      const cv = cost[r0 + s]; if (cv >= INF) continue;
      const ne = nextE[s];
      if (ne >= 0 && cv + cE < cost[r1 + ne]) { cost[r1 + ne] = cv + cE; pick[r1 + ne] = s; }
      const nf = nextF[s];
      if (nf >= 0 && cv + cF < cost[r1 + nf]) { cost[r1 + nf] = cv + cF; pick[r1 + nf] = s; }
    }
  }
  let bs = -1, bc = INF;
  for (let s = 0; s < S; s++) if (accept[s] && cost[L * S + s] < bc) { bc = cost[L * S + s]; bs = s; }
  const assign = new Int8Array(L);
  let s = bs;
  for (let i = L - 1; i >= 0; i--) {
    const ps = pick[(i + 1) * S + s];
    assign[i] = nextF[ps] === s ? 1 : 0;
    s = ps;
  }
  return assign;
}

function minConflicts(P, base, budgetEnd) {
  const { W, H, rc, cc, rowLn, colLn } = P;
  P.fixed = base;
  const fg = new Int8Array(W * H);
  for (let i = 0; i < fg.length; i++)
    fg[i] = base[i] !== 0 ? (base[i] === FILL ? 1 : 0) : (P.marg[i] >= 0.5 ? 1 : 0);
  const toGrid = () => {
    const g = new Int8Array(fg.length);
    for (let i = 0; i < fg.length; i++) g[i] = fg[i] === 1 ? FILL : EMPTY;
    return g;
  };
  let bestScore = Infinity, stagnant = 0;
  while (P.work <= budgetEnd) {
    const bad = [];
    let score = 0;
    for (let r = 0; r < H; r++) if (!blocksOk(rc[r], fg, r * W, 1, W, 1)) { bad.push(r); score++; }
    for (let c = 0; c < W; c++) if (!blocksOk(cc[c], fg, c, W, H, 1)) { bad.push(H + c); score++; }
    if (score === 0) { const g = toGrid(); return verify(P, g) ? g : null; }
    if (score < bestScore) { bestScore = score; stagnant = 0; } else stagnant++;
    if (stagnant > 80) {
      const flips = 3 + ((P.rand() * 6) | 0);
      for (let t = 0; t < flips; t++) {
        const li = bad[(P.rand() * bad.length) | 0];
        const pos = (P.rand() * (li < H ? W : H)) | 0;
        const idx = li < H ? li * W + pos : pos * W + (li - H);
        if (base[idx] === 0) fg[idx] = fg[idx] === 1 ? 0 : 1;
      }
      stagnant = 0;
      continue;
    }
    const li = bad[(P.rand() * bad.length) | 0];
    if (li < H) {
      const a = lineBest(P, rowLn[li], fg, li * W, 1, W);
      P.work++;
      for (let i = 0; i < W; i++) fg[li * W + i] = a[i];
    } else {
      const c = li - H;
      const a = lineBest(P, colLn[c], fg, c, W, H);
      P.work++;
      for (let i = 0; i < H; i++) fg[i * W + c] = a[i];
    }
  }
  return null;
}

function decimationDFS(P, g, budgetEnd) {
  if (P.work > budgetEnd) return null;
  if (countUnknown(g) === 0) return verify(P, g) ? g : null;
  const rSave = Float64Array.from(P.rM), cSave = Float64Array.from(P.cM);
  runBP(P, g, 0.5, 30, budgetEnd);
  const rg = roundGrid(P, g);
  if (verify(P, rg)) return rg;
  const top = pickCandidates(P, g, 1);
  if (top.length === 0) { P.rM.set(rSave); P.cM.set(cSave); return verify(P, g) ? g : null; }
  const idx = top[0];
  const r = (idx / P.W) | 0, c = idx % P.W;
  const first = P.marg[idx] >= 0.5 ? FILL : EMPTY;
  const rNode = Float64Array.from(P.rM), cNode = Float64Array.from(P.cM);
  for (const v of [first, first === FILL ? EMPTY : FILL]) {
    P.rM.set(rNode); P.cM.set(cNode);
    const gg = Int8Array.from(g); gg[idx] = v;
    if (!propagate(P, gg, [r, P.H + c])) continue;
    const sol = decimationDFS(P, gg, budgetEnd);
    if (sol) return sol;
    if (P.work > budgetEnd) break;
  }
  P.rM.set(rSave); P.cM.set(cSave);
  return null;
}

function solvePuzzle(W, H, rc, cc, cap) {
  const r = solvePuzzleInner(W, H, rc, cc, cap);
  let solved = true;
  for (let row = 0; row < H && solved; row++) solved = blocksOk(rc[row], r.grid, row * W, 1, W, FILL);
  for (let c = 0; c < W && solved; c++) solved = blocksOk(cc[c], r.grid, c, W, H, FILL);
  r.solved = solved;
  return r;
}

function solvePuzzleInner(W, H, rc, cc, cap) {
  const maxL = Math.max(W, H);
  let seed = (W * 73856093) ^ (H * 19349663);
  for (const cl of rc) for (const b of cl) seed = (seed * 31 + b) | 0;
  for (const cl of cc) for (const b of cl) seed = (seed * 31 + b) | 0;
  const P = {
    W, H, rc, cc, cap, work: 0,
    rowLn: rc.map((cl) => buildLine(cl, maxL)),
    colLn: cc.map((cl) => buildLine(cl, maxL)),
    rM: new Float64Array(W * H).fill(0.5),
    cM: new Float64Array(W * H).fill(0.5),
    marg: new Float64Array(W * H).fill(0.5),
    bufF: new Float64Array(maxL), bufE: new Float64Array(maxL), bufP: new Float64Array(maxL),
    fixed: null, rand: mulberry(seed >>> 0),
  };
  const g0 = new Int8Array(W * H);
  if (!propagate(P, g0, null)) return { grid: g0, work: P.work };
  if (countUnknown(g0) === 0 && verify(P, g0)) return { grid: g0, work: P.work };
  if (countUnknown(g0) <= 80) {
    const sol = dfs(P, Int8Array.from(g0), Math.min(cap, P.work + cap * 0.5));
    if (sol) return { grid: sol, work: P.work };
  }
  runBP(P, g0, 0.5, 320, Math.min(cap, P.work + Math.min(160000, cap * 0.55)));
  let sol = ladder(P, g0, Math.min(cap, P.work + Math.max(120000, cap * 0.35)));
  if (sol) return { grid: sol, work: P.work };
  sol = decimationSolve(P, Int8Array.from(g0), Math.min(cap, P.work + Math.max(120000, cap * 0.35)));
  if (sol) return { grid: sol, work: P.work };
  sol = lineDFS(P, Int8Array.from(g0), Math.min(cap, P.work + Math.max(120000, cap * 0.25)));
  if (sol) return { grid: sol, work: P.work };
  sol = dfs(P, Int8Array.from(g0), Math.min(cap, P.work + Math.max(60000, cap * 0.12)));
  if (sol) return { grid: sol, work: P.work };
  sol = cbjDFS(P, g0, Math.min(cap, P.work + Math.max(80000, cap * 0.15)));
  if (sol) return { grid: sol, work: P.work };
  sol = conflictRepair(P, g0, Math.min(cap, P.work + Math.max(60000, cap * 0.12)));
  if (sol) return { grid: sol, work: P.work };
  const margA = Float64Array.from(P.marg);
  const randomInitBP = (oldW) => {
    for (let i = 0; i < P.rM.length; i++) {
      P.rM[i] = 0.5 + (P.rand() - 0.5) * 0.7;
      P.cM[i] = 0.5 + (P.rand() - 0.5) * 0.7;
    }
    runBP(P, g0, oldW, 300, Math.min(cap, P.work + cap * 0.1));
  };
  randomInitBP(0.5);
  sol = conflictRepair(P, g0, Math.min(cap, P.work + cap * 0.12), margA);
  if (sol) return { grid: sol, work: P.work };
  sol = flipDFS(P, g0, Math.min(cap, P.work + cap * 0.07), 48);
  if (sol) return { grid: sol, work: P.work };
  if (P.work <= cap * 0.8) {
    randomInitBP(0.3);
    sol = conflictRepair(P, g0, Math.min(cap, P.work + cap * 0.12), margA);
    if (sol) return { grid: sol, work: P.work };
    sol = ladder(P, g0, Math.min(cap, P.work + cap * 0.1));
    if (sol) return { grid: sol, work: P.work };
  }
  sol = decimationDFS(P, Int8Array.from(g0), Math.min(cap, P.work + cap * 0.15));
  if (sol) return { grid: sol, work: P.work };
  sol = minConflicts(P, g0, Math.min(cap, P.work + cap * 0.08));
  if (sol) return { grid: sol, work: P.work };
  if (P.work <= cap) {
    sol = flipDFS(P, g0, cap, 128);
    if (sol) return { grid: sol, work: P.work };
  }
  return { grid: roundGrid(P, g0), work: P.work };
}

function parsePuzzle(text) {
  const lines = text.trim().split(/\r?\n/);
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = (l ?? '').trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rc = [], cc = [];
  for (let r = 0; r < H; r++) rc.push(clue(lines[1 + r]));
  for (let c = 0; c < W; c++) cc.push(clue(lines[1 + H + c]));
  return { W, H, rc, cc };
}

let ids = [];
try { ids = readdirSync(IN).sort(); } catch { ids = []; }
const GLOBAL_CAP = 620000;
const weight = (n) => (n <= 900 ? 0.06 : n <= 2600 ? 0.5 : 1);
const tierCap1 = (n) => (n <= 900 ? 20000 : n <= 2600 ? 90000 : 140000);
const tierCap2 = (n) => (n <= 900 ? 60000 : n <= 2600 ? 260000 : 520000);
const parsed = [];
for (const id of ids) {
  try {
    const p = parsePuzzle(readFileSync(join(IN, id, 'puzzle.txt'), 'utf8'));
    parsed.push({ id, p, area: p.W * p.H, grid: null, solved: false });
  } catch (e) {
    parsed.push({ id, p: null, area: 0, grid: null, solved: false });
  }
}
parsed.sort((a, b) => b.area - a.area || (a.id < b.id ? -1 : 1));
let usedWork = 0;
const solveOne = (entry, cap) => {
  try {
    const res = solvePuzzle(entry.p.W, entry.p.H, entry.p.rc, entry.p.cc, cap);
    usedWork += res.work;
    if (res.solved || !entry.grid) entry.grid = res.grid;
    if (res.solved) entry.solved = true;
  } catch (e) {}
};
{
  const G1 = 360000;
  let used1 = 0;
  const todo = parsed.filter((e) => e.p);
  for (let i = 0; i < todo.length; i++) {
    const e = todo[i];
    let wSum = 0;
    for (let j = i; j < todo.length; j++) wSum += weight(todo[j].area);
    const share = Math.floor((G1 - used1) * weight(e.area) / wSum);
    const cap = Math.max(6000, Math.min(tierCap1(e.area), share));
    const before = usedWork;
    solveOne(e, cap);
    used1 += usedWork - before;
  }
}
{
  const todo = parsed.filter((e) => e.p && !e.solved);
  for (let i = 0; i < todo.length; i++) {
    const e = todo[i];
    let wSum = 0;
    for (let j = i; j < todo.length; j++) wSum += weight(todo[j].area);
    const share = Math.floor((GLOBAL_CAP - usedWork) * weight(e.area) / wSum);
    const cap = Math.max(6000, Math.min(tierCap2(e.area), share));
    solveOne(e, cap);
  }
}
for (const entry of parsed) {
  const { id, p } = entry;
  let W = 0, H = 0, grid = entry.grid;
  if (p) { W = p.W; H = p.H; }
  try {
    if (W > 0 && H > 0) {
      const rows = [];
      for (let r = 0; r < H; r++) {
        let row = '';
        for (let c = 0; c < W; c++) row += grid && grid[r * W + c] === FILL ? '#' : '.';
        rows.push(row);
      }
      mkdirSync(join(OUT, id), { recursive: true });
      writeFileSync(join(OUT, id, 'solution.txt'), rows.join('\n') + '\n');
    }
  } catch { /* never let one puzzle kill the run */ }
}
