"""Emit the Lean data of the W5d replay from row.json (24/25 plan, brief W5d).

Standard library only.  Writes, relative to the repository root:

  ErdosSwarm/Erdos530Gap96/BoxData.lean       the integers of row.json as Lean lists
                                              (the spec reads these) and the same
                                              integers as packed 16-bit tables (the
                                              checker reads these);
  ErdosSwarm/Erdos530Gap96/BoxReplay/R??.lean one kernel replay per chunk of left arms;
  ErdosSwarm/Erdos530Gap96/BoxReplay.lean     the replay theorems (box_replay and the cuts).

Run from this directory:  python3 -B emit_lean.py [--check]
--check replays every case with exactly the checker's natural-number arithmetic
(BoxCheck.lean: offset heights, truncated subtractions, running window sum) and
compares each LHS and RHS with verify.lhs_rhs.  Rerunning reproduces the files
byte for byte.
"""

import json
import os
import sys

import verify

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
OUT = os.path.join(ROOT, "ErdosSwarm", "Erdos530Gap96")
SPAN = 72
OFF = 8192          # offset of the heights in the checker: H + OFF >= 0 is tested
CHUNKS = 12         # replay modules, balanced by node count


def pack16(vals):
    x = 0
    for k, v in enumerate(vals):
        assert 0 <= v < 1 << 16
        x |= v << (16 * k)
    return x


def pos(l):
    return [max(v, 0) for v in l]


def neg(l):
    return [max(-v, 0) for v in l]


def hexnum(x):
    return "0x%x" % x if x else "0"


def lean_list(l):
    lines, cur = [], []
    for v in l:
        cur.append(str(v))
        if len(cur) == 12:
            lines.append(", ".join(cur))
            cur = []
    if cur:
        lines.append(", ".join(cur))
    return "[" + ",\n    ".join(lines) + "]"


def lo_hi(row, a):
    T = row["T"]
    K = int(row["K"].get(str(a), 0))
    hi = T + K
    return min(max(a, verify.MIN_N - a), hi), hi


def all_cases(row):
    for a in range(row["T"] + 1):
        lo, hi = lo_hi(row, a)
        for b in range(lo, hi + 1):
            yield a, b


def data_file(row):
    C, T = row["C"], row["T"]
    A = len(row["LC"])
    dE, dC = row["dE"], row["dC"]
    LC = [row["LC"][str(a)] for a in range(A)]
    K = [int(row["K"][str(a)]) for a in range(A)]
    out = []
    w = out.append
    w("""import Mathlib

/-!
# The integers of the W5c certificate (brief W5d of the 24/25 plan)

`experiments/erdos530/grid-certificate-96/row.json`, printed by `emit_lean.py` there;
do not edit.  The heights of a box witness are `6C` plus deviations (`NOTES.md` §2):

* `boxDE`: the end profile on the windows `-71..0` (the right end uses its mirror);
* `boxDC`: the centre profile on the windows `i-71..i`;
* `boxLC a`, `a < 8`: the merged end-and-centre profile on the windows `-71..a+K_a`,
  `K = boxK`.

`BoxSpec.lean` reads the lists.  The checker (`BoxCheck.lean`) reads the same integers
from packed tables: the positive parts (`P…`) and the negative parts (`N…`) of each list
in 16-bit digits.  `tablePC`, `tableNC` hold the centre profile from digit 72 on (digits 0..71 are
zero).  `BoxSound.lean` proves that the tables and the lists agree.
-/

namespace ErdosSwarm.Erdos530Gap96.Box
""")
    w(f"/-- The height unit: heights are `H / C`. -/\ndef boxC : ℤ := {C}\n")
    w(f"/-- The arm length of the stretching bases (`row.json` `T`). -/\ndef boxT : ℕ := {T}\n")
    w(f"/-- The end profile `dE` (windows `-71..0`). -/\ndef boxDE : List ℤ :=\n  {lean_list(dE)}\n")
    w(f"/-- The centre profile `dC` (windows `i-71..i`). -/\ndef boxDC : List ℤ :=\n  {lean_list(dC)}\n")
    w("/-- The merged profiles `LC[a]`, `a < 8` (windows `-71..a+K_a`). -/")
    w("def boxLC : ℕ → List ℤ")
    for a in range(A):
        w(f"  | {a} =>\n    {lean_list(LC[a])}")
    w("  | _ => []\n")
    w("/-- The extra right arm `K_a` of a merged profile. -/")
    w("def boxK : ℕ → ℕ")
    for a in range(A):
        if K[a]:
            w(f"  | {a} => {K[a]}")
    w("  | _ => 0\n")
    w("/-! ## Packed tables for the checker -/\n")
    w(f"def tablePE : ℕ :=\n  {hexnum(pack16(pos(dE)))}\n")
    w(f"def tableNE : ℕ :=\n  {hexnum(pack16(neg(dE)))}\n")
    w(f"def tablePC : ℕ :=\n  {hexnum(pack16([0] * SPAN + pos(dC)))}\n")
    w(f"def tableNC : ℕ :=\n  {hexnum(pack16([0] * SPAN + neg(dC)))}\n")
    for a in range(A):
        w(f"def tablePL{a} : ℕ :=\n  {hexnum(pack16(pos(LC[a])))}\n")
        w(f"def tableNL{a} : ℕ :=\n  {hexnum(pack16(neg(LC[a])))}\n")
    w("end ErdosSwarm.Erdos530Gap96.Box")
    return "\n".join(out) + "\n"


def chunks(row):
    """Consecutive ranges [a0, a1) of left arms, balanced by node count."""
    T = row["T"]
    work = []
    for a in range(T + 1):
        lo, hi = lo_hi(row, a)
        work.append(sum(a + b + 1 for b in range(lo, hi + 1)))
    total = sum(work)
    bounds, acc, k = [0], 0, 1
    for a in range(T + 1):
        acc += work[a]
        if acc >= total * k / CHUNKS and a + 1 < T + 1 and len(bounds) < CHUNKS:
            bounds.append(a + 1)
            k += 1
    bounds.append(T + 1)
    return [(bounds[t], bounds[t + 1], sum(work[bounds[t]:bounds[t + 1]]))
            for t in range(len(bounds) - 1)]


def chunk_file(t, a0, a1, nodes, ncases):
    return f"""import ErdosSwarm.Erdos530Gap96.BoxCheck

/-! # W5d replay, chunk {t:02d}: left arms {a0} ≤ a < {a1} ({ncases} cases, {nodes} nodes)

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.
`chunkOK a0 a1` runs `caseOK (a + b) a` for every `b` with `boxLo a ≤ b ≤ boxHi a`
(`BoxCheck.lean`). -/

namespace ErdosSwarm.Erdos530Gap96.Box

theorem chunk{t:02d} : chunkOK {a0} {a1} = true := by
  decide +kernel

end ErdosSwarm.Erdos530Gap96.Box
"""



def replay_file(row, bounds):
    imports = "\n".join(f"import ErdosSwarm.Erdos530Gap96.BoxReplay.R{t:02d}" for t in range(len(bounds)))
    split = []
    for t, (a0, a1, _) in enumerate(bounds):
        if t + 1 < len(bounds):
            split.append(f"  by_cases h{t} : a < {a1}\n"
                         f"  · exact chunkOK_spec chunk{t:02d} (by omega) h{t} hlo hhi")
        else:
            split.append(f"  exact chunkOK_spec chunk{t:02d} (by omega) (by omega) hlo hhi")
    split = "\n".join(split)
    return f"""import ErdosSwarm.Erdos530Gap96.BoxSound
{imports}

/-!
# W5d: the kernel replay of the 4,833 box-witness cases of grid-certificate-96

Printed by `experiments/erdos530/grid-certificate-96/emit_lean.py`; do not edit.

* `box_replay`: every case `(a, b)` of `InCases` (NOTES §4, `verify.cases`) satisfies (B),
  `boxLHS (witness n a) n a ≤ boxRHS n` with `n = a + b`.
* `box_right_cut`: the `144` stretching bases `(a, T + K_a)`, `a ≤ T`, have the right cut of
  Lemma S at `p = 72`; `box_left_cut`: the base `(T, T)` also has the left cut there.

The cases are run by `chunkOK` in the modules `BoxReplay/R00 … R{len(bounds) - 1:02d}`, by
kernel evaluation (`decide +kernel`, nothing compiled is trusted).  The passage from (B) to the grid
inequality (Lemma A), Lemma S itself, the reflection and the induction on the arms are
brief W5e.
-/

namespace ErdosSwarm.Erdos530Gap96.Box

open Finset

theorem boxK_eq (a : ℕ) : boxK a = if a = 0 then 72 else if a = 1 then 6 else 0 := by
  match a with
  | 0 => rfl
  | 1 => rfl
  | a + 2 => simp [boxK]

/-- Every case `(a + b, a)` with `a ≤ T` and `boxLo a ≤ b ≤ boxHi a` passes the checker. -/
theorem caseOK_cover {{a b : ℕ}} (ha : a ≤ 143) (hlo : boxLo a ≤ b) (hhi : b ≤ boxHi a) :
    boxLHS (witness (a + b) a) (a + b) a ≤ boxRHS (a + b) := by
{split}

theorem inCases_bounds {{a b : ℕ}} (h : InCases a b) : a ≤ 143 ∧ boxLo a ≤ b ∧ b ≤ boxHi a := by
  simp only [InCases, boxLo, boxHi, boxT, boxK_eq] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- **The W5d replay.** Every finite case of NOTES §4 satisfies the box inequality (B). -/
theorem box_replay {{a b : ℕ}} (h : InCases a b) :
    boxLHS (witness (a + b) a) (a + b) a ≤ boxRHS (a + b) := by
  obtain ⟨ha, hlo, hhi⟩ := inCases_bounds h
  exact caseOK_cover ha hlo hhi

theorem cuts_right_check :
    allR (fun a => cutOK (a + boxHi a) a (a + boxHi a - 71)) 144 = true := by
  decide +kernel

theorem cut_left_check : cutOK (boxT + boxT) boxT 72 = true := by
  decide +kernel

/-- The stretching bases `(a, T + K_a)`, `a ≤ T`, have the right cut of Lemma S at `p = 72`. -/
theorem box_right_cut {{a : ℕ}} (ha : a ≤ boxT) :
    rightCut (witness (a + (boxT + boxK a)) a) (a + (boxT + boxK a)) a 72 := by
  have h := allR_spec cuts_right_check a (by rw [boxT] at ha; omega)
  exact rightCut_of_cutOK (by rw [boxT]; omega) (by rw [boxT]; omega) h

/-- The base `(T, T)` also has the left cut of Lemma S at `p = 72`. -/
theorem box_left_cut : leftCut (witness (boxT + boxT) boxT) boxT 72 :=
  leftCut_of_cutOK (by rw [boxT]; omega) (by rw [boxT]) cut_left_check

end ErdosSwarm.Erdos530Gap96.Box
"""


def check_nat(row):
    """Replay with the checker's natural-number arithmetic; compare with verify.py."""
    C = row["C"]
    A = len(row["LC"])
    dE = row["dE"]
    PE, NE = pos(dE), neg(dE)
    PC, NC = [0] * SPAN + pos(row["dC"]), [0] * SPAN + neg(row["dC"])
    PL = [pos(row["LC"][str(a)]) for a in range(A)]
    NL = [neg(row["LC"][str(a)]) for a in range(A)]

    def dig(l, k):
        return l[k] if 0 <= k < len(l) else 0

    def tsub(x, y):
        return x - y if x > y else 0

    count = nodes = 0
    for a, b in all_cases(row):
        n, i = a + b, a
        if a < A:
            pa, na, pb, nb = PL[a], NL[a], [], []
        else:
            pa, na, pb, nb = PE, NE, PC, NC
        hv = []
        for k in range(n + SPAN):
            x = 6 * C + OFF + dig(pa, k) + dig(PE, n + 71 - k) + dig(pb, tsub(k + 72, i))
            y = dig(na, k) + dig(NE, n + 71 - k) + dig(nb, tsub(k + 72, i))
            assert y <= x, ("offset too small", a, b, k)
            hv.append(x - y)
        sq = sum((tsub(h, OFF) + tsub(OFF, h)) ** 2 for h in hv)
        s = sum(hv[:SPAN])
        acc = 0
        for j in range(n + 1):
            d = tsub(j, i) + tsub(i, j)
            ker = tsub(72, d) + 1728 * tsub(1, d)
            r = tsub(2304 * C + 288 * OFF, 4 * s + 25 * C * ker)
            acc += r * r
            if j + SPAN < len(hv):
                s = s + hv[j + SPAN] - hv[j]
        lhs = 600 * (27648 * sq + acc)
        rhs = (50 * n - 1212) * 15925248 * C * C
        H = verify.special(row, n, a) if a < A else verify.generic(row, n, a)
        assert (lhs, rhs) == verify.lhs_rhs(H, n, a, C), ("mismatch", a, b)
        assert lhs <= rhs, ("FAIL", a, b)
        count += 1
        nodes += n + 1
    return count, nodes


def main():
    os.chdir(os.path.dirname(os.path.abspath(__file__)))
    with open("row.json") as f:
        row = json.load(f)
    # BoxSpec.lean, BoxCheck.lean and BoxReplay.lean fix these shapes of row.json.
    assert row["C"] == 4096 and row["T"] == 143 and len(row["LC"]) == 8
    assert len(row["dE"]) == SPAN and len(row["dC"]) == SPAN
    assert all(len(row["LC"][str(a)]) <= 2 * SPAN for a in range(8))
    assert {int(a): k for a, k in row["K"].items() if k} == {0: 72, 1: 6}
    # The closed-form case set (InCases, boxLo..boxHi) is exactly verify.cases.
    assert sorted(all_cases(row)) == sorted((a, b) for a, b, _, _ in verify.cases(row))
    with open(os.path.join(OUT, "BoxData.lean"), "w") as f:
        f.write(data_file(row))
    total_cases = total_nodes = 0
    bounds = chunks(row)
    with open(os.path.join(OUT, "BoxReplay.lean"), "w") as f:
        f.write(replay_file(row, bounds))
    for t, (a0, a1, nodes) in enumerate(bounds):
        ncases = sum(1 for a, b in all_cases(row) if a0 <= a < a1)
        total_cases += ncases
        total_nodes += nodes
        with open(os.path.join(OUT, "BoxReplay", f"R{t:02d}.lean"), "w") as f:
            f.write(chunk_file(t, a0, a1, nodes, ncases))
        print(f"R{t:02d}: arms [{a0}, {a1}), {ncases} cases, {nodes} nodes")
    print(f"total {total_cases} cases, {total_nodes} nodes")
    if "--check" in sys.argv:
        count, nodes = check_nat(row)
        print(f"--check: {count} cases ({nodes} nodes): checker arithmetic equals "
              "verify.lhs_rhs and LHS <= RHS everywhere")


if __name__ == "__main__":
    main()
