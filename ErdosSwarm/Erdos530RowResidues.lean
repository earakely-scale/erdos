import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Ring

/-!
# Residue counts in rows for Erdős problem 530

The full-row identity, the residue count bound for rows with holes and the resulting bound on the
summand of (2) in Theorem 2 of `experiments/erdos530/lower-middle-energy/NOTES.md`, §2, are
Lean-checked here.
Inequality (2) itself and the passage from (2) to (3), which uses these bounds, are Lean-checked in
`ErdosSwarm.Erdos530RowGcd`, and (3) also in `ErdosSwarm.Erdos530RowProjection`. The asymptotic
(4) remains a paper proof.
-/

namespace ErdosSwarm.Erdos530RowResidues

/-- The scaled sum of squared residue counts for the offsets of a full row of length `L`. -/
theorem full_row_residue_sq_sum (L g : ℕ) (hg : 0 < g) :
    g * ∑ r ∈ Finset.range g, ((Finset.range L).filter (fun j => j % g = r)).card ^ 2 =
      L ^ 2 + (L % g) * (g - L % g) := by
  let a := L / g
  let v := L % g
  have hv : v < g := Nat.mod_lt L hg
  have hfilter : (Finset.range g).filter (fun r => r < v) = Finset.range v := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hr => hr.trans hv
  calc
    _ = g * ∑ r ∈ Finset.range g, (a ^ 2 + if r < v then 2 * a + 1 else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hcount : ((Finset.range L).filter (fun j => j % g = r)).card =
          a + if r < v then 1 else 0 := by
        simpa only [Nat.count_eq_card_filter_range, Nat.ModEq,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] using Nat.count_modEq_card L hg r
      rw [hcount]
      by_cases h : r < v
      · simp only [if_pos h]
        ring
      · simp [h]
    _ = g * (g * a ^ 2 + v * (2 * a + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp [nsmul_eq_mul]
    _ = (g * a + v) ^ 2 + v * (g - v) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv.le
      rw [hd, Nat.add_sub_cancel_left]
      ring
    _ = _ := by rw [show g * a + v = L from Nat.div_add_mod L g]

/-- In a row with holes, a residue occurs at most `⌈L / g⌉` times. This is the Lean-checked
count bound used in Theorem 2, in the passage from (2) to (3)
(`Erdos530RowGcd.two_mul_sum_rows_le`). The asymptotic (4) of that theorem remains a paper
proof. -/
theorem mul_residue_count_le (L g r : ℕ) (hg : 0 < g) (J : Finset ℕ) (hJ : J ⊆ Finset.range L) :
    g * (J.filter (fun j => j % g = r)).card ≤ L + g - 1 := by
  have hcard : (J.filter (fun j => j % g = r)).card ≤ L.count (· ≡ r [MOD g]) := by
    rw [Nat.count_eq_card_filter_range]
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hjJ, hjr⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hJ hjJ, by simp only [Nat.ModEq, ← hjr, Nat.mod_mod]⟩
  refine (Nat.mul_le_mul_left g hcard).trans ?_
  rw [Nat.count_modEq_card L hg r, Nat.mul_add]
  have hL := Nat.div_add_mod L g
  split_ifs with hr
  · rw [Nat.mul_one]
    omega
  · rw [Nat.mul_zero]
    omega

/-- The summand of (2) in Theorem 2 for two rows `J`, `J'` with holes: with
`n(r; g) = #{j ∈ J : j ≡ r (mod g)}`, `g · ∑_r n_J(r; g) · n_{J'}(r; g) ≤ (L + g − 1) · min(|J|, |J'|)`.
This bound on the summand is Lean-checked (from `mul_residue_count_le`); with `g ≤ q − 1` it is the
note's `(L + q − 2) · min(n_x, n_y)`. The random dilation, the collision count and `g ∣ q − 1`
are Lean-checked in `ErdosSwarm.Erdos530RowGcd`; the choice of the prime in the asymptotic (4)
remains a paper proof. -/
theorem holes_summand_le (L g : ℕ) (hg : 0 < g) (J J' : Finset ℕ)
    (hJ : J ⊆ Finset.range L) (hJ' : J' ⊆ Finset.range L) :
    g * ∑ r ∈ Finset.range g,
        (J.filter (fun j => j % g = r)).card * (J'.filter (fun j => j % g = r)).card ≤
      (L + g - 1) * min J.card J'.card := by
  have hfib : ∀ K : Finset ℕ,
      ∑ r ∈ Finset.range g, (K.filter (fun j => j % g = r)).card = K.card := fun K =>
    (Finset.card_eq_sum_card_fiberwise fun j _ => Finset.mem_range.mpr (Nat.mod_lt j hg)).symm
  have hone : ∀ K K' : Finset ℕ, K ⊆ Finset.range L →
      g * ∑ r ∈ Finset.range g,
          (K.filter (fun j => j % g = r)).card * (K'.filter (fun j => j % g = r)).card ≤
        (L + g - 1) * K'.card := by
    intro K K' hK
    rw [Finset.mul_sum, ← hfib K', Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (mul_residue_count_le L g r hg K hK)
  rcases le_total J.card J'.card with h | h
  · rw [min_eq_left h]
    simpa only [Nat.mul_comm] using hone J' J hJ'
  · rw [min_eq_right h]
    exact hone J J' hJ

end ErdosSwarm.Erdos530RowResidues
