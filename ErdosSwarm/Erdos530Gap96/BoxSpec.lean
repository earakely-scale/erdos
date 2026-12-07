import ErdosSwarm.Erdos530Gap96.BoxData

/-!
# The finite box-witness inequalities of the W5c certificate (spec for brief W5d)

`experiments/erdos530/grid-certificate-96/NOTES.md` §1 and `verify.py`, with no checker in
this file.  Heights live on the windows `v = -71..n` and are integers `H v` in units of
`1/C`, `C = 2^12`; nodes are `j = 0..n`, the centre is `i`.

* `winSum H j = S_j = ∑_{v=j-71}^{j} H v`;
* `kern t = k_t = (72 - |t|)₊ + 1728·[t = 0]`;
* `resid H i j = R_j = 2304C - 4S_j - 25C·k_{j-i}`;
* `boxLHS H n i = 600·(27648·∑_v H_v² + ∑_j (R_j)₊²)` and
  `boxRHS n = (50n - 1212)·15925248·C²` (`verify.lhs_rhs`).

`boxLHS ≤ boxRHS` is inequality (B) of NOTES §1 at the case `(n, i)`.

The witness `witness n i` is `verify.py`'s `special` for `i < 8` and `generic` otherwise,
as deviations from `6C` (`dev l k` is entry `k` of `l`, zero outside the list).
`leftCut`/`rightCut` are the conditions of Lemma S (NOTES §3) at a cut `p`, and `InCases`
is the coverage table of NOTES §4 (`verify.cases`).
-/

namespace ErdosSwarm.Erdos530Gap96.Box

open Finset

noncomputable section

/-- Entry `k` of a deviation list, zero for `k < 0` and past the end. -/
def dev (l : List ℤ) (k : ℤ) : ℤ := if 0 ≤ k then l.getD k.toNat 0 else 0

/-- `verify.generic`: `6C`, the end profile at the left (windows `-71..0`), its mirror at the
right (windows `n-71..n`), and the centre profile on the windows `i-71..i`. -/
def genericH (n i : ℕ) (v : ℤ) : ℤ :=
  6 * boxC + dev boxDE (v + 71) + dev boxDE ((n : ℤ) - v) + dev boxDC (v - (i : ℤ) + 71)

/-- `verify.special`: `6C`, the merged profile `LC[a]` from the window `-71` on, and the
mirrored end profile at the right. -/
def specialH (n a : ℕ) (v : ℤ) : ℤ :=
  6 * boxC + dev (boxLC a) (v + 71) + dev boxDE ((n : ℤ) - v)

/-- The witness of the case `(n, i)`: merged for `i < 8`, generic otherwise. -/
def witness (n i : ℕ) : ℤ → ℤ := if i < 8 then specialH n i else genericH n i

/-- `k_t = (72 - |t|)₊ + 1728·[t = 0]`. -/
def kern (t : ℤ) : ℤ := max (72 - |t|) 0 + if t = 0 then 1728 else 0

/-- `S_j`: the sum of the heights of the 72 windows that contain the node `j`. -/
def winSum (H : ℤ → ℤ) (j : ℤ) : ℤ := ∑ v ∈ Icc (j - 71) j, H v

/-- `R_j = 2304C - 4S_j - 25C·k_{j-i}`. -/
def resid (H : ℤ → ℤ) (i j : ℤ) : ℤ := 2304 * boxC - 4 * winSum H j - 25 * boxC * kern (j - i)

/-- `600·(27648·∑_{v=-71}^{n} H_v² + ∑_{j=0}^{n} (R_j)₊²)`. -/
def boxLHS (H : ℤ → ℤ) (n i : ℕ) : ℤ :=
  600 * (27648 * ∑ v ∈ Icc (-71 : ℤ) n, H v ^ 2 +
    ∑ j ∈ Icc (0 : ℤ) n, max (resid H i j) 0 ^ 2)

/-- `(50n - 1212)·15925248·C²`. -/
def boxRHS (n : ℕ) : ℤ := (50 * (n : ℤ) - 1212) * 15925248 * boxC ^ 2

/-- Lemma S at a left cut `p`: `H_v = 6C` on the windows `p-71..p-1`, and `i ≥ p + 71`. -/
def leftCut (H : ℤ → ℤ) (i p : ℤ) : Prop :=
  (∀ v ∈ Icc (p - 71) (p - 1), H v = 6 * boxC) ∧ p + 71 ≤ i

/-- The reflection `v ↦ n - 71 - v` of the windows. -/
def reflect (n : ℕ) (H : ℤ → ℤ) (v : ℤ) : ℤ := H ((n : ℤ) - 71 - v)

/-- The mirror of `leftCut`: a left cut of the reflected witness, whose centre is `n - i`. -/
def rightCut (H : ℤ → ℤ) (n : ℕ) (i p : ℤ) : Prop := leftCut (reflect n H) ((n : ℤ) - i) p

/-- The finite cases of NOTES §4 (`verify.cases`), arms `a = i`, `b = n - i`:
the base `(T, T)`; the bases `(a, T)`, `8 ≤ a < T`; the direct cases `8 ≤ a ≤ b < T`,
`a + b ≥ 150`; for `a < 8` the direct cases `a ≤ b < T + K_a`, `a + b ≥ 150`, and the base
`(a, T + K_a)`. -/
def InCases (a b : ℕ) : Prop :=
  (a = boxT ∧ b = boxT) ∨
  (8 ≤ a ∧ a < boxT ∧ b = boxT) ∨
  (8 ≤ a ∧ a ≤ b ∧ b < boxT ∧ 150 ≤ a + b) ∨
  (a < 8 ∧ a ≤ b ∧ b < boxT + boxK a ∧ 150 ≤ a + b) ∨
  (a < 8 ∧ b = boxT + boxK a)

end

end ErdosSwarm.Erdos530Gap96.Box
