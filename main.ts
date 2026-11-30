import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
// Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver".
//
// Algorithm: Kociemba two-phase (coordinates, move tables and pruning tables generated at
// startup, following the cubejs 1.3.2 design, MIT) with a multi-start improvement search:
//   Phase A: the two-phase search (continuing, node-budgeted) on six views of the cube --
//            the cube, its inverse, and the cube rotated so the R/L axis resp. F/B axis is
//            vertical (the two-phase subgroup is defined w.r.t. the U/D axis, so each axis
//            gives a genuinely different decomposition space), each rotation also inverted.
//   Phase B: for cubes still at 19+ moves, a directed total-length search (try total length
//            L = best-1, best-2, ... with phase-1 length bounded and phase-2 coordinates
//            tracked during phase 1, pruned by the phase-2 distance tables at the leaf).
// Determinism: the program never reads the clock. Every search is bounded by fixed node
// counts, and Phase B draws on a fixed global node budget shared by the whole set (the
// entry processes instances in sorted order), so the same input set always produces
// byte-identical output.
//
// solve(facelet) -> space-separated move string in the half-turn metric.

// ---------------------------------------------------------------- cubie model (cubejs)

const FACES = 'URFDLB';
const URF = 0, UFL = 1, ULB = 2, UBR = 3, DFR = 4, DLF = 5, DBL = 6, DRB = 7;
const UR = 0, UF = 1, UL = 2, UB = 3, DR = 4, DF = 5, DL = 6, DB = 7, FR = 8, FL = 9, BL = 10, BR = 11;

const f9 = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET: number[][] = [
  [f9('U', 9), f9('R', 1), f9('F', 3)], [f9('U', 7), f9('F', 1), f9('L', 3)],
  [f9('U', 1), f9('L', 1), f9('B', 3)], [f9('U', 3), f9('B', 1), f9('R', 3)],
  [f9('D', 3), f9('F', 9), f9('R', 7)], [f9('D', 1), f9('L', 9), f9('F', 7)],
  [f9('D', 7), f9('B', 9), f9('L', 7)], [f9('D', 9), f9('R', 9), f9('B', 7)],
];
const EDGE_FACELET: number[][] = [
  [f9('U', 6), f9('R', 2)], [f9('U', 8), f9('F', 2)], [f9('U', 4), f9('L', 2)], [f9('U', 2), f9('B', 2)],
  [f9('D', 6), f9('R', 8)], [f9('D', 2), f9('F', 8)], [f9('D', 4), f9('L', 8)], [f9('D', 8), f9('B', 8)],
  [f9('F', 6), f9('R', 4)], [f9('F', 4), f9('L', 6)], [f9('B', 6), f9('L', 4)], [f9('B', 4), f9('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }

const BASIC: Cubie[] = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

class Cube {
  cp: number[]; co: number[]; ep: number[]; eo: number[];
  constructor(o?: Cubie) {
    this.cp = o ? o.cp.slice() : [0, 1, 2, 3, 4, 5, 6, 7];
    this.co = o ? o.co.slice() : [0, 0, 0, 0, 0, 0, 0, 0];
    this.ep = o ? o.ep.slice() : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
    this.eo = o ? o.eo.slice() : [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  }
  clone(): Cube { return new Cube(this); }
  cornerMultiply(m: Cubie): Cube {
    const cp = new Array<number>(8); const co = new Array<number>(8);
    for (let to = 0; to < 8; to++) { const from = m.cp[to]; cp[to] = this.cp[from]; co[to] = (this.co[from] + m.co[to]) % 3; }
    this.cp = cp; this.co = co; return this;
  }
  edgeMultiply(m: Cubie): Cube {
    const ep = new Array<number>(12); const eo = new Array<number>(12);
    for (let to = 0; to < 12; to++) { const from = m.ep[to]; ep[to] = this.ep[from]; eo[to] = (this.eo[from] + m.eo[to]) % 2; }
    this.ep = ep; this.eo = eo; return this;
  }
  turn(m: number): Cube {
    const face = BASIC[(m / 3) | 0];
    for (let k = 0; k <= m % 3; k++) this.cornerMultiply(face).edgeMultiply(face);
    return this;
  }
  apply(moves: number[]): Cube { for (const m of moves) this.turn(m); return this; }
  isSolved(): boolean {
    for (let i = 0; i < 8; i++) if (this.cp[i] !== i || this.co[i] !== 0) return false;
    for (let i = 0; i < 12; i++) if (this.ep[i] !== i || this.eo[i] !== 0) return false;
    return true;
  }
  toFacelets(): string {
    const out = new Array<string>(54);
    for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
    for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + this.co[i]) % 3]] = CORNER_COLOR[this.cp[i]][n];
    for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + this.eo[i]) % 2]] = EDGE_COLOR[this.ep[i]][n];
    return out.join('');
  }
  static fromFacelets(s: string): Cube | null {
    if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
    for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
    const c = new Cube();
    const seenC = new Set<number>();
    for (let i = 0; i < 8; i++) {
      let ori = 0;
      while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
      if (ori === 3) return null;
      const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
      const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
      const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
      if (j < 0 || seenC.has(j)) return null;
      seenC.add(j); c.cp[i] = j; c.co[i] = ori;
    }
    const seenE = new Set<number>();
    for (let i = 0; i < 12; i++) {
      const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
      let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
      let o = 0;
      if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
      if (j < 0 || seenE.has(j)) return null;
      seenE.add(j); c.ep[i] = j; c.eo[i] = o;
    }
    if (c.toFacelets() !== s) return null;
    return c;
  }
}

const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ---------------------------------------------------------------- coordinates (cubejs)

const Cnk = (n: number, k: number): number => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const factorial = (n: number): number => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
const rotateLeft = (a: number[], l: number, r: number): void => { const t = a[l]; for (let i = l; i < r; i++) a[i] = a[i + 1]; a[r] = t; };
const rotateRight = (a: number[], l: number, r: number): void => { const t = a[r]; for (let i = r; i > l; i--) a[i] = a[i - 1]; a[l] = t; };

interface PermIndex { set(cube: Cube, index: number): Cube; get(cube: Cube): number }

function permutationIndex(corners: boolean, start: number, end: number, fromEnd = false): PermIndex {
  const maxOur = end - start;
  const maxB = factorial(maxOur + 1);
  const maxAll = corners ? 7 : 11;
  const our = new Array<number>(maxOur + 1).fill(0);
  const pick = (cube: Cube): number[] => (corners ? cube.cp : cube.ep);
  return {
    set(cube: Cube, index: number): Cube {
      for (let i = 0; i <= maxOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = pick(cube);
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= maxOur; j++) { let k = b % (j + 1); b = (b / (j + 1)) | 0; while (k > 0) { rotateRight(our, 0, j); k--; } }
      let x = maxOur;
      if (fromEnd) { for (let j = 0; j <= maxAll; j++) { const c = Cnk(maxAll - j, x + 1); if (a - c >= 0) { perm[j] = our[maxOur - x]; a -= c; x--; } } }
      else { for (let j = maxAll; j >= 0; j--) { const c = Cnk(j, x + 1); if (a - c >= 0) { perm[j] = our[x]; a -= c; x--; } } }
      return cube;
    },
    get(cube: Cube): number {
      const perm = pick(cube);
      for (let i = 0; i <= maxOur; i++) our[i] = -1;
      let a = 0; let b = 0; let x = 0;
      if (fromEnd) { for (let j = maxAll; j >= 0; j--) { if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[maxOur - x] = perm[j]; x++; } } }
      else { for (let j = 0; j <= maxAll; j++) { if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; } } }
      for (let j = maxOur; j >= 0; j--) { let k = 0; while (our[j] !== start + j) { rotateLeft(our, 0, j); k++; } b = (j + 1) * b + k; }
      return a * maxB + b;
    },
  };
}

interface Coord { set(cube: Cube, v: number): Cube; get(cube: Cube): number }

const COORD: Record<string, Coord> = {
  twist: {
    set(cube, twist) { let p = 0; for (let i = 6; i >= 0; i--) { const o = twist % 3; twist = (twist / 3) | 0; cube.co[i] = o; p += o; } cube.co[7] = (3 - (p % 3)) % 3; return cube; },
    get(cube) { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube, flip) { let p = 0; for (let i = 10; i >= 0; i--) { const o = flip % 2; flip = (flip / 2) | 0; cube.eo[i] = o; p += o; } cube.eo[11] = (2 - (p % 2)) % 2; return cube; },
    get(cube) { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permutationIndex(true, 0, 5),
  URtoUL: permutationIndex(false, 0, 2),
  UBtoDF: permutationIndex(false, 3, 5),
  URtoDF: permutationIndex(false, 0, 5),
  FRtoBR: permutationIndex(false, 8, 11, true),
};

const cornerParity = (cube: Cube): number => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
};

// ---------------------------------------------------------------- tables

const N_TWIST = 2187, N_FLIP = 2048, N_FRtoBR = 11880, N_SLICE1 = 495, N_SLICE2 = 24, N_URFtoDLF = 20160, N_URtoDF = 20160;
const PARITY_MOVE: number[][] = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
const MOVES2: number[] = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
const NEXT1: Int8Array[] = Array.from({ length: 7 }, (_, last) => {
  const out: number[] = [];
  for (let face = 0; face < 6; face++) if (last === 6 || (face !== last && face !== last - 3)) for (let p = 0; p < 3; p++) out.push(face * 3 + p);
  return Int8Array.from(out);
});
const NEXT2: Int8Array[] = Array.from({ length: 7 }, (_, last) => Int8Array.from(MOVES2.filter((m) => last === 6 || (((m / 3) | 0) !== last && ((m / 3) | 0) !== last - 3))));

interface Tables {
  ready?: boolean;
  twist: Int32Array; flip: Int32Array; FRtoBR: Int32Array; URFtoDLF: Int32Array;
  URtoDF: Int32Array; URtoUL: Int32Array; UBtoDF: Int32Array; merge: Int32Array;
  sliceTwist: Uint8Array; sliceFlip: Uint8Array;
  sliceURFtoDLFParity: Uint8Array; sliceURtoDFParity: Uint8Array;
}
const T = {} as Tables;

function moveTable(corners: boolean, coord: string, size: number): Int32Array {
  const table = new Int32Array(size * 18);
  const cube = new Cube();
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        if (corners) cube.cornerMultiply(BASIC[j]); else cube.edgeMultiply(BASIC[j]);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      if (corners) cube.cornerMultiply(BASIC[j]); else cube.edgeMultiply(BASIC[j]);
    }
  }
  return table;
}

function pruningTable(size: number, moves: number[], next: (i: number, m: number) => number): Uint8Array {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}

function initTables(): void {
  if (T.ready) return;
  T.twist = moveTable(true, 'twist', N_TWIST);
  T.flip = moveTable(false, 'flip', N_FLIP);
  T.FRtoBR = moveTable(false, 'FRtoBR', N_FRtoBR);
  T.URFtoDLF = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  T.URtoDF = moveTable(false, 'URtoDF', N_URtoDF);
  T.URtoUL = moveTable(false, 'URtoUL', 1320);
  T.UBtoDF = moveTable(false, 'UBtoDF', 1320);
  T.merge = new Int32Array(336 * 336);
  const a = new Cube(); const b = new Cube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let v = 0;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { v = -1; break; }
          b.ep[i] = a.ep[i];
        }
      }
      T.merge[x * 336 + y] = v === -1 ? -1 : COORD.URtoDF.get(b);
    }
  }
  const all = Array.from({ length: 18 }, (_, m) => m);
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all, (i, m) => {
    const slice = i % N_SLICE1; const twist = (i / N_SLICE1) | 0;
    return T.twist[twist * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all, (i, m) => {
    const slice = i % N_SLICE1; const flip = (i / N_SLICE1) | 0;
    return T.flip[flip * 18 + m] * N_SLICE1 + ((T.FRtoBR[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2; const slice = ((i / 2) | 0) % N_SLICE2; const c = (i / 2 / N_SLICE2) | 0;
    return (T.URFtoDLF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2; const slice = ((i / 2) | 0) % N_SLICE2; const c = (i / 2 / N_SLICE2) | 0;
    return (T.URtoDF[c * 18 + m] * N_SLICE2 + T.FRtoBR[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.ready = true;
}

const dist1 = (flip: number, twist: number, slice: number): number =>
  Math.max(T.sliceFlip[N_SLICE1 * flip + slice], T.sliceTwist[N_SLICE1 * twist + slice]);
const dist2 = (urtodf: number, urftodlf: number, frtobr: number, parity: number): number =>
  Math.max(T.sliceURtoDFParity[(N_SLICE2 * urtodf + frtobr) * 2 + parity], T.sliceURFtoDLFParity[(N_SLICE2 * urftodlf + frtobr) * 2 + parity]);

// ---------------------------------------------------------------- two-phase search (continuing, node-budgeted)

interface Coords { flip: number; twist: number; slice: number; urftodlf: number; frtobr: number; parity: number; urtoul: number; ubtodf: number }

function coordsOf(cube: Cube): Coords {
  const frtobr = COORD.FRtoBR.get(cube);
  return {
    flip: COORD.flip.get(cube), twist: COORD.twist.get(cube), slice: (frtobr / 24) | 0,
    urftodlf: COORD.URFtoDLF.get(cube), frtobr, parity: cornerParity(cube),
    urtoul: COORD.URtoUL.get(cube), ubtodf: COORD.UBtoDF.get(cube),
  };
}

/** The shortest solution found for `cube` within maxLength moves and `nodes` search nodes (null when none). */
function twoPhaseSolve(cube: Cube, maxLength: number, nodes: number): number[] | null {
  initTables();
  const c0 = coordsOf(cube);
  const path = new Int8Array(64);
  let best: number[] | null = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  function phase2(depth: number, togo: number, urtodf: number, urftodlf: number, frtobr: number, parity: number, last: number): boolean {
    if (++spent > nodes) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let urftodlf = c0.urftodlf; let frtobr = c0.frtobr; let parity = c0.parity; let urtoul = c0.urtoul; let ubtodf = c0.ubtodf;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = T.URFtoDLF[urftodlf * 18 + m];
      frtobr = T.FRtoBR[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = T.URtoUL[urtoul * 18 + m];
      ubtodf = T.UBtoDF[ubtodf * 18 + m];
    }
    const urtodf = T.merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
    for (let d2 = dist2(urtodf, urftodlf, frtobr, parity); d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth: number, togo: number, flip: number, twist: number, slice: number, last: number): void {
    if (++spent > nodes) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0, (m / 3) | 0);
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, c0.flip, c0.twist, c0.slice, 6);
  return best;
}

// ---------------------------------------------------------------- directed total-length search

/** Find a solution of total length <= L for the cube with these coords, spending at most nodeCap nodes. */
function findUpTo(c0: Coords, L: number, nodeCap: number): { moves: number[] | null; spent: number } {
  const path = new Int8Array(64);
  let spent = 0;
  let aborted = false;
  let found: number[] | null = null;

  function phase2(depth: number, togo: number, urtodf: number, urftodlf: number, frtobr: number, parity: number, last: number): boolean {
    if (dist2(urtodf, urftodlf, frtobr, parity) === 0) { found = Array.from(path.subarray(0, depth)); return true; }
    if (togo === 0) return false;
    if (++spent > nodeCap) { aborted = true; return false; }
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, T.URtoDF[urtodf * 18 + m], T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], (m / 3) | 0)) return true;
      if (aborted) return false;
    }
    return false;
  }

  function phase1(depth: number, togo: number, flip: number, twist: number, slice: number, urftodlf: number, frtobr: number, parity: number, urtoul: number, ubtodf: number, last: number): void {
    if (++spent > nodeCap) { aborted = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) !== 0) return;
      if (depth > 0 && IN_MOVES2[path[depth - 1]]) return;
      const urtodf = T.merge[urtoul * 336 + ubtodf];
      if (dist2(urtodf, urftodlf, frtobr, parity) > L - depth) return;
      phase2(depth, L - depth, urtodf, urftodlf, frtobr, parity, last);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, T.flip[flip * 18 + m], T.twist[twist * 18 + m], (T.FRtoBR[slice * 24 * 18 + m] / 24) | 0,
        T.URFtoDLF[urftodlf * 18 + m], T.FRtoBR[frtobr * 18 + m], PARITY_MOVE[parity][m], T.URtoUL[urtoul * 18 + m], T.UBtoDF[ubtodf * 18 + m], (m / 3) | 0);
      if (found || aborted) return;
    }
  }

  const d1lo = Math.max(0, L - 15);
  const d1hi = Math.min(L, 15);
  for (let d1 = d1lo; d1 <= d1hi && !found && !aborted; d1++) {
    phase1(0, d1, c0.flip, c0.twist, c0.slice, c0.urftodlf, c0.frtobr, c0.parity, c0.urtoul, c0.ubtodf, 6);
  }
  return { moves: found, spent };
}

// ---------------------------------------------------------------- cube views: inverse and rotations

function inverseCube(c: Cube): Cube {
  const inv = new Cube();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) inv.eo[c.ep[i]] = (2 - c.eo[i]) % 2;
  return inv;
}
const invertMoves = (moves: number[]): number[] => moves.slice().reverse().map((m) => (m - (m % 3)) + [2, 1, 0][m % 3]);

// Facelet geometry for whole-cube rotations: each facelet gets a 3D position and outward
// normal (x right, y up, z towards F), matching the net in the official cube model.
const NORMALS: number[][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
function posOf(face: number, r: number, c: number): number[] {
  switch (face) {
    case 0: return [c - 1, 1, r - 1];
    case 3: return [c - 1, -1, 1 - r];
    case 2: return [c - 1, 1 - r, 1];
    case 5: return [1 - c, 1 - r, -1];
    case 1: return [1, 1 - r, 1 - c];
    default: return [-1, 1 - r, c - 1];
  }
}
function idxOf(pos: number[], n: number[]): number {
  const face = NORMALS.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
  const [x, y, z] = pos;
  let r = 0; let c = 0;
  switch (face) {
    case 0: r = z + 1; c = x + 1; break;
    case 3: r = 1 - z; c = x + 1; break;
    case 2: r = 1 - y; c = x + 1; break;
    case 5: r = 1 - y; c = 1 - x; break;
    case 1: r = 1 - y; c = 1 - z; break;
    default: r = 1 - y; c = z + 1; break;
  }
  return face * 9 + r * 3 + c;
}

interface RotView { str: string; moveMap: number[] }

/** Rotate the cube by the proper rotation sending basis x->px, y->py (z = px x py), then
 *  relabel colours so the centres are standard again. moveMap maps a move on the rotated
 *  cube back to the corresponding move on the original cube (verified against the
 *  official model in the test suite). */
function rotateView(facelets: string, px: number[], py: number[]): RotView {
  const pz = [px[1] * py[2] - px[2] * py[1], px[2] * py[0] - px[0] * py[2], px[0] * py[1] - px[1] * py[0]];
  const M = (v: number[]): number[] => [
    px[0] * v[0] + py[0] * v[1] + pz[0] * v[2],
    px[1] * v[0] + py[1] * v[1] + pz[1] * v[2],
    px[2] * v[0] + py[2] * v[1] + pz[2] * v[2],
  ];
  const S1 = new Array<string>(54);
  for (let i = 0; i < 54; i++) {
    const face = (i / 9) | 0; const r = ((i % 9) / 3) | 0; const c = i % 3;
    S1[idxOf(M(posOf(face, r, c)), M(NORMALS[face]))] = facelets[i];
  }
  const rho: Record<string, string> = {};
  for (let f = 0; f < 6; f++) rho[S1[f * 9 + 4]] = FACES[f];
  const str = S1.map((ch) => rho[ch]).join('');
  const faceOfNormal = (n: number[]): number => NORMALS.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
  const imgFace = new Array<number>(6);
  for (let f = 0; f < 6; f++) imgFace[f] = faceOfNormal(M(NORMALS[f]));
  const moveMap = new Array<number>(18);
  for (let g = 0; g < 6; g++) for (let p = 0; p < 3; p++) moveMap[g * 3 + p] = imgFace.indexOf(g) * 3 + p;
  return { str, moveMap };
}

// ---------------------------------------------------------------- the solver

// Budgets (fixed node counts; the clock is never read).
const BUDGET_MAIN = 6000000;    // per attempt: the cube itself and its inverse
const BUDGET_ROT = 3000000;     // per attempt: each rotated view and its inverse
const DIRECTED_ATTEMPT_CAP = 20000000;
const DIRECTED_PER_CUBE_CAP = 80000000;   // for cubes at 20+ moves
const DIRECTED_PER_CUBE_CAP_19 = 60000000; // for cubes at 19 moves
const DIRECTED_GLOBAL_CAP = 300000000;
const DIRECTED_FLOOR = 17;
let directedSpentGlobal = 0;

/** Test hook: forget how much of the shared directed budget has been spent. */
export function resetBudgets(): void { directedSpentGlobal = 0; }

interface Attempt { cube: Cube; back: (moves: number[]) => number[] }

function buildAttempts(cube: Cube, facelets: string): Attempt[] {
  const attempts: Attempt[] = [
    { cube, back: (m) => m },
    { cube: inverseCube(cube), back: invertMoves },
  ];
  // Two axis representatives (the two-phase subgroup depends on which axis is vertical;
  // spins about the vertical axis and U/D flips give isomorphic searches, so one
  // representative per axis suffices), both verified against the official model in the
  // test suite:
  //   view R: (px, py) = ([0,1,0], [1,0,0])  -- the original R face ends up on U
  //   view F: (px, py) = ([1,0,0], [0,0,1])  -- the original B face ends up on U
  const views: [number[], number[]][] = [
    [[0, 1, 0], [1, 0, 0]],
    [[1, 0, 0], [0, 0, 1]],
  ];
  for (const [px, py] of views) {
    const view = rotateView(facelets, px, py);
    const tc = Cube.fromFacelets(view.str);
    if (tc === null) continue;
    const mapBack = (m: number[]): number[] => m.map((x) => view.moveMap[x]);
    attempts.push({ cube: tc, back: mapBack });
    attempts.push({ cube: inverseCube(tc), back: (m) => mapBack(invertMoves(m)) });
  }
  return attempts;
}

export function solve(facelet: string): string {
  initTables();
  const cube = Cube.fromFacelets(facelet.trim());
  if (cube === null) return '';
  if (cube.isSolved()) return '';
  const attempts = buildAttempts(cube, facelet.trim());

  // Phase A: continuing two-phase on every view; later views only hunt for strictly
  // shorter solutions than the best so far.
  let best: number[] | null = null;
  for (let i = 0; i < attempts.length; i++) {
    const maxLen = best ? best.length - 1 : 22;
    if (maxLen < 12) break;
    const moves = twoPhaseSolve(attempts[i].cube, maxLen, i < 2 ? BUDGET_MAIN : BUDGET_ROT);
    if (moves) {
      const cand = attempts[i].back(moves);
      if (!best || cand.length < best.length) best = cand;
    }
  }
  if (!best) {
    // Safety net (never expected): a plain first-solution search.
    const moves = twoPhaseSolve(cube, 22, 5000000);
    if (moves) best = moves;
  }
  if (!best) return '';

  // Phase B: directed total-length search for cubes still at 19+, drawing on the
  // per-cube and global node budgets.
  if (best.length >= 19 && directedSpentGlobal < DIRECTED_GLOBAL_CAP) {
    const perCubeCap = best.length >= 20 ? DIRECTED_PER_CUBE_CAP : DIRECTED_PER_CUBE_CAP_19;
    let spentCube = 0;
    const coordsList = attempts.map((a) => coordsOf(a.cube));
    for (let L = best.length - 1; L >= DIRECTED_FLOOR && spentCube < perCubeCap && directedSpentGlobal < DIRECTED_GLOBAL_CAP; L--) {
      for (let i = 0; i < attempts.length; i++) {
        const cap = Math.min(DIRECTED_ATTEMPT_CAP, perCubeCap - spentCube, DIRECTED_GLOBAL_CAP - directedSpentGlobal);
        if (cap <= 0) break;
        const r = findUpTo(coordsList[i], L, cap);
        spentCube += r.spent;
        directedSpentGlobal += r.spent;
        if (r.moves) {
          const cand = attempts[i].back(r.moves);
          if (cand.length < best.length) best = cand;
          break;
        }
      }
    }
  }

  return best.map(moveName).join(' ');
}

// ---------------------------------------------------------------- entry point (starter interface)

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const facelet = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), solve(facelet) + '\n');
}
