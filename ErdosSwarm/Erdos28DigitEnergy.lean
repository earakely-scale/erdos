import ErdosSwarm.Erdos28BaseFiveEnergy

/-!
# Additive energy of radix digit blocks for Erdős #28

Let `f(s)` count ordered digit pairs with sum `s`, and put
`C(h) = ∑ s < 2q, f(s) f(s+h)`. Two quantities determine the additive energy
at every width. They are the energy `E` itself and the overlap `H` of the
ordinary and overflow representation counts at equal residues. Adding a high
digit sends them to `C(0) E + 2 C(1) H` and
`C(q) E + (C(q - 1) + C(q + 1)) H`, respectively.

The proof uses the high-digit carry formula and the finite energy identity
from the base-five development. The largest possible digit sum is `2q-2`,
so shifting a count by one in the correlation sums has zero boundary term.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Correlation of ordered digit-pair counts at nonnegative lag `h`. -/
def digitSumCorrelation (q : ℕ) (D : Finset ℕ) (h : ℕ) : ℕ :=
  ∑ t ∈ range (q + q), cnt D t * cnt D (t + h)

/-- Additive energy of the `k`-digit block. -/
def digitBlockEnergy (q : ℕ) (D : Finset ℕ) (k : ℕ) : ℕ :=
  (digitBlock q D k).addEnergy (digitBlock q D k)

/-- Count pairs of ordered block representations whose sums differ by `q ^ k`. -/
def digitBlockOverlap (q : ℕ) (D : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ n ∈ range (q ^ k), cnt (digitBlock q D k) n * cnt (digitBlock q D k) (q ^ k + n)

private theorem cnt_zero_at_end {q t : ℕ} {D : Finset ℕ}
    (hD : D ⊆ range q) (ht : q + q ≤ t + 1) : cnt D t = 0 := by
  rw [cnt, card_eq_zero, filter_eq_empty_iff]
  intro a ha h
  have ha' := mem_range.mp (hD ha)
  have hb' := mem_range.mp (hD h.2)
  omega

private def previous (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => f t

private def corr (f g : ℕ → ℕ) (m h : ℕ) : ℕ :=
  ∑ t ∈ range m, f t * g (t + h)

private theorem sum_previous (f : ℕ → ℕ) (m : ℕ) (hz : f (m - 1) = 0) :
    ∑ t ∈ range m, previous f t = ∑ t ∈ range m, f t := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_sub_one] at hz
    rw [sum_range_succ', sum_range_succ f, hz]
    rfl

private theorem corr_previous_left (f g : ℕ → ℕ) (m h : ℕ)
    (hz : f (m - 1) * g (m - 1 + (h + 1)) = 0) :
    corr (previous f) g m h = corr f g m (h + 1) := by
  refine (sum_congr rfl ?_).trans (sum_previous (fun t => f t * g (t + (h + 1))) m hz)
  rintro (_ | t) _
  · simp [previous]
  · simp only [previous, Nat.succ_add, Nat.add_succ]

private theorem corr_previous_right (f g : ℕ → ℕ) (m h : ℕ) :
    corr f (previous g) m (h + 1) = corr f g m h := by
  rfl

private theorem corr_digits {q m h : ℕ} {D : Finset ℕ} (hD : D ⊆ range q)
    (hm : m ≤ q + q) (hend : q + q ≤ m + h + 1) :
    corr (cnt D) (cnt D) m h = digitSumCorrelation q D h := by
  apply sum_subset (range_mono hm)
  intro t _ ht
  have hmt : m ≤ t := Nat.le_of_not_gt (fun h => ht (mem_range.mpr h))
  rw [cnt_zero_at_end hD (show q + q ≤ t + h + 1 by omega), mul_zero]

private theorem corr_left_digits {q m h : ℕ} {D : Finset ℕ} (hD : D ⊆ range q)
    (hm : 0 < m) (hle : m ≤ q + q) (hend : q + q ≤ m + h + 1) :
    corr (previous (cnt D)) (cnt D) m h = digitSumCorrelation q D (h + 1) := by
  rw [corr_previous_left]
  · exact corr_digits hD hle (by omega)
  · rw [cnt_zero_at_end hD (show q + q ≤ m - 1 + (h + 1) + 1 by omega), mul_zero]

private theorem corr_both_previous {q m h : ℕ} {D : Finset ℕ} (hD : D ⊆ range q)
    (hm : 0 < m) (hle : m ≤ q + q) (hend : q + q ≤ m + h) :
    corr (previous (cnt D)) (previous (cnt D)) m h = digitSumCorrelation q D h := by
  rw [corr_previous_left, corr_previous_right]
  · exact corr_digits hD hle (by omega)
  · change cnt D (m - 1) * cnt D (m - 1 + h) = 0
    rw [cnt_zero_at_end hD (show q + q ≤ m - 1 + h + 1 by omega), mul_zero]

/-- Counts at high target `t` with ordinary and overflow low counts `a` and `b`. -/
private def highCount (f : ℕ → ℕ) (a b t : ℕ) : ℕ :=
  a * f t + b * previous f t

private theorem corr_highCount (f : ℕ → ℕ) (a b m h : ℕ) :
    corr (highCount f a b) (highCount f a b) m h =
      a ^ 2 * corr f f m h + a * b * corr f (previous f) m h +
      a * b * corr (previous f) f m h + b ^ 2 * corr (previous f) (previous f) m h := by
  simp only [corr, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  dsimp [highCount]
  ring

private theorem highCount_energy {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (a b : ℕ) :
    corr (highCount (cnt D) a b) (highCount (cnt D) a b) (q + q) 0 =
      digitSumCorrelation q D 0 * (a ^ 2 + b ^ 2) + 2 * digitSumCorrelation q D 1 * (a * b) := by
  have hright : corr (cnt D) (previous (cnt D)) (q + q) 0 =
      corr (previous (cnt D)) (cnt D) (q + q) 0 := by simp [corr, mul_comm]
  rw [corr_highCount, hright, corr_left_digits hD (by omega) le_rfl (by omega),
    corr_both_previous hD (by omega) le_rfl (by omega), corr_digits hD le_rfl (by omega)]
  ring

private theorem highCount_overlap {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (a b : ℕ) :
    corr (highCount (cnt D) a b) (highCount (cnt D) a b) q q =
      digitSumCorrelation q D q * (a ^ 2 + b ^ 2) +
        (digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1)) * (a * b) := by
  have hright : corr (cnt D) (previous (cnt D)) q q = digitSumCorrelation q D (q - 1) := by
    calc
      _ = corr (cnt D) (previous (cnt D)) q ((q - 1) + 1) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
      _ = _ := (corr_previous_right _ _ _ _).trans (corr_digits hD (by omega) (by omega))
  rw [corr_highCount, hright, corr_left_digits hD (by omega) (by omega) (by omega),
    corr_both_previous hD (by omega) (by omega) (by omega), corr_digits hD (by omega) (by omega)]
  ring

private theorem cnt_block_high {q k n : ℕ} {D : Finset ℕ} (hD : D ⊆ range q)
    (hn : n < q ^ k) (t : ℕ) :
    cnt (digitBlock q D (k + 1)) (n + q ^ k * t) =
      highCount (cnt D) (cnt (digitBlock q D k) n) (cnt (digitBlock q D k) (q ^ k + n)) t := by
  rw [cnt_eq_sumRep, Nat.add_comm n, sumRep_digitBlock_succ_high hD hn, ← cnt_eq_sumRep,
    ← cnt_eq_sumRep, ← cnt_eq_sumRep, ← cnt_eq_sumRep]
  cases t <;> simp [highCount, previous]

private theorem energy_eq_sum {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    digitBlockEnergy q D k = ∑ n ∈ range (q ^ k + q ^ k), cnt (digitBlock q D k) n ^ 2 := by
  rw [digitBlockEnergy, addEnergy_self_eq_sum_range_sumRep_sq (digitBlock_subset_range hD k)]
  simp_rw [cnt_eq_sumRep]

/-- Sum the squares of the two counts at each residue. -/
theorem digitBlockEnergy_eq_sum_pair {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    digitBlockEnergy q D k = ∑ n ∈ range (q ^ k),
      (cnt (digitBlock q D k) n ^ 2 + cnt (digitBlock q D k) (q ^ k + n) ^ 2) := by
  rw [energy_eq_sum hD, sum_range_add, sum_add_distrib]

/-- The empty word has a single additive quadruple, for every alphabet. -/
theorem digitBlockEnergy_zero (q : ℕ) (D : Finset ℕ) : digitBlockEnergy q D 0 = 1 := by
  rfl

/-- The empty word has no overlap at distance one. -/
theorem digitBlockOverlap_zero (q : ℕ) (D : Finset ℕ) : digitBlockOverlap q D 0 = 0 := by
  rfl

/-- Twice the product of the two carry counts is at most the sum of their squares. -/
theorem two_mul_digitBlockOverlap_le {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (k : ℕ) :
    2 * digitBlockOverlap q D k ≤ digitBlockEnergy q D k := by
  rw [digitBlockOverlap, mul_sum, digitBlockEnergy_eq_sum_pair hD]
  refine sum_le_sum fun n _ => ?_
  simpa only [mul_assoc] using
    two_mul_le_add_sq (cnt (digitBlock q D k) n) (cnt (digitBlock q D k) (q ^ k + n))

/-- The energy after adding a high digit. -/
theorem digitBlockEnergy_succ {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (k : ℕ) :
    digitBlockEnergy q D (k + 1) = digitSumCorrelation q D 0 * digitBlockEnergy q D k +
      2 * digitSumCorrelation q D 1 * digitBlockOverlap q D k := by
  rw [energy_eq_sum hD, show q ^ (k + 1) + q ^ (k + 1) = (q + q) * q ^ k by rw [pow_succ']; ring,
    sum_range_mul_radix, sum_comm, digitBlockEnergy_eq_sum_pair hD, digitBlockOverlap,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  simp_rw [cnt_block_high hD (mem_range.mp hn)]
  simpa only [corr, Nat.add_zero, sq] using highCount_energy hq hD
    (cnt (digitBlock q D k) n) (cnt (digitBlock q D k) (q ^ k + n))

/-- The overlap after adding a high digit. -/
theorem digitBlockOverlap_succ {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q) (k : ℕ) :
    digitBlockOverlap q D (k + 1) = digitSumCorrelation q D q * digitBlockEnergy q D k +
      (digitSumCorrelation q D (q - 1) + digitSumCorrelation q D (q + 1)) * digitBlockOverlap q D k := by
  rw [digitBlockOverlap, pow_succ' q k, sum_range_mul_radix, sum_comm,
    digitBlockEnergy_eq_sum_pair hD, digitBlockOverlap, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hshift (t : ℕ) : q * q ^ k + (n + q ^ k * t) = n + q ^ k * (t + q) := by ring
  simp_rw [hshift, cnt_block_high hD (mem_range.mp hn)]
  exact highCount_overlap hq hD _ _

end ErdosSwarm.Erdos28Windows
