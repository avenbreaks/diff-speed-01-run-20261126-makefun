// Fast drop-in for makefun-diff 1.0.0.
//
// Written from the competition's written specification (competition.yaml /
// RULES.txt): a line diff over lines cut after every '\n' (a last line with no
// '\n' is a line too; two lines are equal only when they are the same code
// units, newline or its absence included). The edit script is Myers's greedy
// search after the common prefix and suffix are kept, keeping on each diagonal
// the path reaching furthest into the old text and, when a deletion and an
// insertion reach the same point, the deletion's; it never moves past either
// text's end and follows every run of equal lines as far as it goes. The patch
// is `makefun-diff/1` with hunks of up to 3 kept lines of context, runs listing
// deletions before insertions, and a `%` line after any line whose text ends
// with no newline.
//
// Speed comes from interning lines to small integers (comparisons are integer
// compares on Int32Arrays), a tight Myers loop over typed arrays, and a single
// flat trace for the backtrack. No dependencies, no I/O, no caching between
// cases: each run(input) is answered alone.

/** Cut a text into lines: after every '\n'; a last line with no '\n' is a line too. */
function splitLines(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) {
      if (start < text.length) lines.push(text.slice(start));
      return lines;
    }
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
}

/**
 * Myers greedy search on the middle of the texts, writing the edit script
 * (0 = keep, 1 = delete an old line, 2 = insert a new line) into `ops` at
 * `at`, and returning how many ops were written.
 */
function diffMiddle(a, b, a0, a1, b0, b1, ops, at) {
  const N = a1 - a0;
  const M = b1 - b0;
  if (N === 0) {
    for (let j = 0; j < M; j++) ops[at + j] = 2;
    return M;
  }
  if (M === 0) {
    for (let i = 0; i < N; i++) ops[at + i] = 1;
    return N;
  }
  const aa = a.subarray(a0, a1);
  const bb = b.subarray(b0, b1);
  const max = N + M;
  const off = max;
  const V = new Int32Array(2 * max + 1);
  V[off + 1] = 0;
  const trace = [];
  let D = -1;
  for (let d = 0; d <= max; d++) {
    let done = false;
    for (let k = -d; k <= d; k += 2) {
      const ki = k + off;
      let x;
      // Deletion's path when both reach the same point (V[k-1]+1 >= V[k+1]):
      // insertion wins only when it reaches strictly further.
      if (k === -d || (k !== d && V[ki - 1] + 1 < V[ki + 1])) x = V[ki + 1];
      else x = V[ki - 1] + 1;
      let y = x - k;
      while (x < N && y < M && aa[x] === bb[y]) {
        x++;
        y++;
      }
      V[ki] = x;
      if (x >= N && y >= M) {
        D = d;
        done = true;
        break;
      }
    }
    if (done) break;
    trace.push(V.slice(off - d, off + d + 1));
  }

  // Backtrack from (N, M) to (0, 0), collecting ops in reverse.
  const rev = new Int8Array(N + M);
  let r = 0;
  let x = N;
  let y = M;
  for (let d = D; d >= 1; d--) {
    const Vp = trace[d - 1];
    const base = d - 1; // Vp[j] is the value for diagonal j - base
    const k = x - y;
    let prevK;
    if (k === -d || (k !== d && Vp[k - 1 + base] + 1 < Vp[k + 1 + base])) prevK = k + 1;
    else prevK = k - 1;
    const prevX = Vp[prevK + base];
    const prevY = prevX - prevK;
    let xe;
    let ye;
    if (prevK === k + 1) {
      xe = prevX;
      ye = prevY + 1; // insertion of one new line
    } else {
      xe = prevX + 1;
      ye = prevY; // deletion of one old line
    }
    const keeps = x - xe;
    for (let i = 0; i < keeps; i++) rev[r++] = 0;
    rev[r++] = prevK === k + 1 ? 2 : 1;
    x = prevX;
    y = prevY;
  }
  for (let i = 0; i < x; i++) rev[r++] = 0; // d = 0: a snake of keeps
  for (let i = r - 1; i >= 0; i--) ops[at++] = rev[i];
  return r;
}

export function run(input) {
  const oldLines = splitLines(input.old);
  const newLines = splitLines(input.new);
  const n = oldLines.length;
  const m = newLines.length;

  // Intern old lines to ids; new lines reuse them, -1 when the line is absent
  // from the old text (only cross-text equality is ever tested, so -1 is safe).
  const ids = new Map();
  const a = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const s = oldLines[i];
    let id = ids.get(s);
    if (id === undefined) {
      id = ids.size;
      ids.set(s, id);
    }
    a[i] = id;
  }
  const b = new Int32Array(m);
  for (let j = 0; j < m; j++) {
    const id = ids.get(newLines[j]);
    b[j] = id === undefined ? -1 : id;
  }

  // Common prefix, then common suffix, of the lines left.
  let p = 0;
  const pEnd = n < m ? n : m;
  while (p < pEnd && a[p] === b[p]) p++;
  let ae = n;
  let be = m;
  while (ae > p && be > p && a[ae - 1] === b[be - 1]) {
    ae--;
    be--;
  }

  const ops = new Int8Array(n + m);
  const mid = diffMiddle(a, b, p, ae, p, be, ops, p);
  const total = p + mid + (n - ae);
  // ops[p + mid .. total) stays 0: the suffix keeps.

  // Runs of changes, and the totals.
  const runs = [];
  let oi = 0;
  let ni = 0;
  let deleted = 0;
  let inserted = 0;
  let run = null;
  for (let t = 0; t < total; t++) {
    const op = ops[t];
    if (op === 0) {
      if (run !== null) {
        runs.push(run);
        run = null;
      }
      oi++;
      ni++;
    } else if (op === 1) {
      if (run === null) run = { o0: oi, o1: oi, n0: ni, n1: ni };
      run.o1 = ++oi;
      deleted++;
    } else {
      if (run === null) run = { o0: oi, o1: oi, n0: ni, n1: ni };
      run.n1 = ++ni;
      inserted++;
    }
  }
  if (run !== null) runs.push(run);

  // Hunks: runs at most 6 kept lines apart share one.
  const hunks = [];
  for (const r of runs) {
    const last = hunks[hunks.length - 1];
    if (last !== undefined && r.o0 - last.runs[last.runs.length - 1].o1 <= 6) {
      last.runs.push(r);
    } else {
      hunks.push({ runs: [r] });
    }
  }

  // Format the patch.
  const out = [];
  out.push(`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`);
  const emit = (prefix, line) => {
    out.push(prefix, line);
    if (!line.endsWith('\n')) out.push('\n%\n');
  };
  for (let h = 0; h < hunks.length; h++) {
    const hunk = hunks[h];
    const first = hunk.runs[0];
    const lastRun = hunk.runs[hunk.runs.length - 1];
    const prevOldEnd = h > 0 ? hunks[h - 1].runs[hunks[h - 1].runs.length - 1].o1 : 0;
    const nextOldStart = h + 1 < hunks.length ? hunks[h + 1].runs[0].o0 : n;
    const ctxBefore = Math.min(3, first.o0 - prevOldEnd);
    const ctxAfter = Math.min(3, nextOldStart - lastRun.o1);
    const hOldStart = first.o0 - ctxBefore;
    const hOldEnd = lastRun.o1 + ctxAfter;
    const hNewStart = first.n0 - ctxBefore;
    const hNewEnd = lastRun.n1 + ctxAfter;
    out.push(`@ ${hOldStart + 1} ${hOldEnd - hOldStart} ${hNewStart + 1} ${hNewEnd - hNewStart}\n`);
    let oi2 = hOldStart;
    let ni2 = hNewStart;
    for (const r of hunk.runs) {
      while (oi2 < r.o0) {
        emit('=', oldLines[oi2]);
        oi2++;
        ni2++;
      }
      for (let k = r.o0; k < r.o1; k++) emit('-', oldLines[k]);
      oi2 = r.o1;
      for (let k = r.n0; k < r.n1; k++) emit('+', newLines[k]);
      ni2 = r.n1;
    }
    while (oi2 < hOldEnd) {
      emit('=', oldLines[oi2]);
      oi2++;
      ni2++;
    }
  }
  return out.join('');
}
