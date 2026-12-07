import ErdosSwarm.Erdos530Gap96.BoxData
import ErdosSwarm.Erdos530Gap78.GridCheck

/-!
# A kernel-evaluable test of the W5c box witnesses (brief W5d of the 24/25 plan)

`caseOK n a` is `verify.py`'s test of the case `(n, i = a)` of
`experiments/erdos530/grid-certificate-96/` on natural numbers.  The heights are shifted by
`8192` (`hxN - hyN = H + 8192`, and the test checks `hyN ≤ hxN`), the window sums are kept
as a running sum, and the positive part `(R_j)₊` is a truncated subtraction.  The style is
that of `Erdos530Gap78/GridCheck.lean`: bare recursor loops, values used twice evaluated
first (`forceN`), and `Nat.add`, `Nat.mul`, … called directly.
-/

namespace ErdosSwarm.Erdos530Gap96.Box

open Finset ErdosSwarm.Erdos530Gap428.Packed
open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq sumR sumR_eq dig16 dig16_eq)

/-! ## Loops -/

/-- `p 0 && … && p (n - 1)`, as a bare recursor. -/
def allR (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun k ih => p k && ih) n

theorem allR_spec {p : ℕ → Bool} {n : ℕ} (h : allR p n = true) : ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    have h' : (p n && allR p n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
    · exact ih h'.2 k hk'
    · exact h'.1

/-! ## One case -/

/-- The merged-profile tables, selected once per case. -/
def tablePL : ℕ → ℕ
  | 0 => tablePL0 | 1 => tablePL1 | 2 => tablePL2 | 3 => tablePL3
  | 4 => tablePL4 | 5 => tablePL5 | 6 => tablePL6 | 7 => tablePL7 | _ => 0

/-- The merged-profile tables (negative parts). -/
def tableNL : ℕ → ℕ
  | 0 => tableNL0 | 1 => tableNL1 | 2 => tableNL2 | 3 => tableNL3
  | 4 => tableNL4 | 5 => tableNL5 | 6 => tableNL6 | 7 => tableNL7 | _ => 0

/-- `6C + 8192` plus the positive parts of the deviations at the index `k` (window `k - 71`):
the left profile `PA`, the mirrored end profile, and the centre profile `PB` (read at
`k + 72 - i`, so that its digit `72 + t` sits at the window `i - 71 + t`). -/
def hxN (n i PA PB k : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add 32768 (dig16 PA k)) (dig16 tablePE (Nat.sub (Nat.add n 71) k)))
    (dig16 PB (Nat.sub (Nat.add k 72) i))

/-- The negative parts of the deviations at the index `k`. -/
def hyN (n i NA NB k : ℕ) : ℕ :=
  Nat.add (Nat.add (dig16 NA k) (dig16 tableNE (Nat.sub (Nat.add n 71) k)))
    (dig16 NB (Nat.sub (Nat.add k 72) i))

/-- `(H - 8192)²` from the shifted height `h = H + 8192`... written `(|h - 8192|)²`. -/
def sqDev (h : ℕ) : ℕ :=
  forceN (Nat.add (Nat.sub h 8192) (Nat.sub 8192 h)) fun e => Nat.mul e e

/-- `k_t = (72 - |t|)₊ + 1728·[t = 0]` at `t = j - i`. -/
def kerN (i j : ℕ) : ℕ :=
  forceN (Nat.add (Nat.sub j i) (Nat.sub i j)) fun d =>
    Nat.add (Nat.sub 72 d) (Nat.mul 1728 (Nat.sub 1 d))

/-- `(R_j)₊` from the shifted window sum `s = S_j + 72·8192`:
`R_j = 2304C + 288·8192 - 4s - 25C·k_{j-i}`. -/
def rposN (i j s : ℕ) : ℕ :=
  Nat.sub 11796480 (Nat.add (Nat.mul 4 s) (Nat.mul 102400 (kerN i j)))

/-- The node loop: from node `j` with shifted window sum `s` and accumulator `acc`, run `m`
more nodes; returns `acc + ∑ (R)₊²`. -/
def nodeLoop (hv : ℕ → ℕ) (i m : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih j s acc =>
      forceN (rposN i j s) fun r =>
      forceN (Nat.add acc (Nat.mul r r)) fun acc' =>
      forceN (Nat.sub (Nat.add s (hv (Nat.add j 72))) (hv j)) fun s' =>
      ih (Nat.add j 1) s' acc') m

/-- The test of one case with explicit tables: no truncation in the heights, `50n ≥ 1212`,
and `600·(27648·∑ H² + ∑ (R)₊²) ≤ (50n - 1212)·15925248·C²`. -/
def caseCore (n i PA NA PB NB : ℕ) : Bool :=
  allR (fun k => Nat.ble (hyN n i NA NB k) (hxN n i PA PB k)) (Nat.add n 72) &&
  (Nat.ble 1212 (Nat.mul 50 n) &&
  Nat.ble
    (Nat.mul 600 (Nat.add
      (Nat.mul 27648 (sumR (fun k => sqDev (Nat.sub (hxN n i PA PB k) (hyN n i NA NB k)))
        (Nat.add n 72)))
      (nodeLoop (fun k => Nat.sub (hxN n i PA PB k) (hyN n i NA NB k)) i (Nat.add n 1) 0
        (sumR (fun k => Nat.sub (hxN n i PA PB k) (hyN n i NA NB k)) 72) 0)))
    (Nat.mul (Nat.sub (Nat.mul 50 n) 1212) 267181325549568))

/-- The test of the case `(n, i = a)`: the merged profile `LC[a]` for `a < 8`, the generic
witness otherwise. -/
def caseOK (n a : ℕ) : Bool :=
  cond (Nat.blt a 8) (caseCore n a (tablePL a) (tableNL a) 0 0)
    (caseCore n a tablePE tableNE tablePC tableNC)

/-- The least right arm checked with the left arm `a`. -/
def boxLo (a : ℕ) : ℕ := min (max a (150 - a)) (143 + boxK a)

/-- The largest right arm checked with the left arm `a` (the stretching base). -/
def boxHi (a : ℕ) : ℕ := 143 + boxK a

/-- Every case `(a + b, a)` with `a0 ≤ a < a1` and `boxLo a ≤ b ≤ boxHi a`. -/
def chunkOK (a0 a1 : ℕ) : Bool :=
  allR (fun t => forceN (Nat.add a0 t) fun a =>
    forceN (boxLo a) fun lo =>
    allR (fun u => caseOK (Nat.add a (Nat.add lo u)) a) (Nat.sub (Nat.add (boxHi a) 1) lo))
    (Nat.sub a1 a0)

/-! ## The cuts of Lemma S -/

/-- The shifted height at the index `k` is exactly `6C + 8192` (no truncation). -/
def cutAt (n a k : ℕ) : Bool :=
  cond (Nat.blt a 8)
    (Nat.beq (hxN n a (tablePL a) 0 k) (Nat.add (hyN n a (tableNL a) 0 k) 32768))
    (Nat.beq (hxN n a tablePE tablePC k) (Nat.add (hyN n a tableNE tableNC k) 32768))

/-- The heights at the 71 indices `k0, …, k0 + 70` are `6C`. -/
def cutOK (n a k0 : ℕ) : Bool := allR (fun t => cutAt n a (Nat.add k0 t)) 71

end ErdosSwarm.Erdos530Gap96.Box
