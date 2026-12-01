import ErdosSwarm.Erdos69CRT
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Real.Basic

/-!
# Residue probabilities on a finite interval

A complete block contributes one point in every residue class. This bounds
the error between an actual CRT count and its independent-model probability.
-/

namespace ErdosSwarm.Erdos69

private theorem card_filter_modEq_ge {p M r : ℕ} (hp : 0 < p) :
    M / p ≤ ((Finset.range M).filter fun t ↦ t ≡ r [MOD p]).card := by
  rw [← Finset.card_range (M / p)]
  apply Finset.card_le_card_of_injOn (fun t ↦ r % p + p * t)
  · intro t ht
    have ht' : t < M / p := Finset.mem_range.mp ht
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_range.mpr
      calc
        _ < p * (t + 1) := by
          rw [Nat.mul_succ, Nat.add_comm (p * t)]
          exact Nat.add_lt_add_right (Nat.mod_lt _ hp) _
        _ ≤ p * (M / p) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt ht')
        _ ≤ M := Nat.mul_div_le _ _
    · have hzero : p * t ≡ 0 [MOD p] := (dvd_mul_right p t).modEq_zero_nat
      simpa using (Nat.mod_modEq r p).add hzero
  · intro a _ b _ hab
    change r % p + p * a = r % p + p * b at hab
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel hab)

private theorem card_filter_modEq_le {p M r : ℕ} :
    ((Finset.range M).filter fun t ↦ t ≡ r [MOD p]).card ≤ M / p + 1 := by
  rw [← Finset.card_range (M / p + 1)]
  apply Finset.card_le_card_of_injOn (fun t ↦ t / p)
  · intro t ht
    have ht' := (Finset.mem_filter.mp ht).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp ht').le))
  · intro a ha b hb hab
    change a / p = b / p at hab
    have hmod : a % p = b % p :=
      (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    calc
      a = a % p + p * (a / p) := (Nat.mod_add_div _ _).symm
      _ = b % p + p * (b / p) := by rw [hmod, hab]
      _ = b := Nat.mod_add_div _ _

/-- An interval's residue count differs from its expected count by at most one. -/
theorem abs_card_filter_modEq_sub_div_le {p M r : ℕ} (hp : 0 < p) :
    |(((Finset.range M).filter fun t ↦ t ≡ r [MOD p]).card : ℝ) - (M : ℝ) / p| ≤ 1 := by
  have hlow : ((M / p : ℕ) : ℝ) ≤ (((Finset.range M).filter fun t ↦ t ≡ r [MOD p]).card : ℝ) := by
    exact_mod_cast card_filter_modEq_ge (M := M) (r := r) hp
  have hupp : (((Finset.range M).filter fun t ↦ t ≡ r [MOD p]).card : ℝ) ≤
      ((M / p : ℕ) : ℝ) + 1 := by
    exact_mod_cast card_filter_modEq_le (M := M) (r := r) (p := p)
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hdiv_ge : ((M / p : ℕ) : ℝ) ≤ (M : ℝ) / p := Nat.cast_div_le
  have hdiv_lt : (M : ℝ) / p < ((M / p : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hpR).mpr
    have hdecomp : ((M % p : ℕ) : ℝ) + (p : ℝ) * ((M / p : ℕ) : ℝ) = M := by
      exact_mod_cast Nat.mod_add_div M p
    have hmod : ((M % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt M hp
    nlinarith
  rw [abs_le]
  constructor <;> linarith

open Classical in
/-- A compatible family of congruences has the count of one residue modulo the product. -/
theorem abs_card_joint_modEq_sub_div_le {ι : Type*} (l : List ι) (p r : ι → ℕ)
    (hpair : l.Pairwise (fun i j ↦ (p i).Coprime (p j))) (hp : ∀ i ∈ l, 0 < p i) (M : ℕ) :
    |(((Finset.range M).filter fun t ↦ ∀ i ∈ l, t ≡ r i [MOD p i]).card : ℝ) -
      (M : ℝ) / (l.map p).prod| ≤ 1 := by
  let x := Nat.chineseRemainderOfList r p l hpair
  have hpos : 0 < (l.map p).prod := by
    clear x hpair
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons]
      exact Nat.mul_pos (hp i (by simp)) (ih fun j hj ↦ hp j (by simp [hj]))
  have hfilter : (Finset.range M).filter (fun t ↦ ∀ i ∈ l, t ≡ r i [MOD p i]) =
      (Finset.range M).filter (fun t ↦ t ≡ (x : ℕ) [MOD (l.map p).prod]) := by
    ext t
    rw [Finset.mem_filter, Finset.mem_filter, Nat.modEq_list_map_prod_iff hpair]
    apply and_congr_right
    intro _
    constructor
    · intro h i hi
      exact (h i hi).trans (x.property i hi).symm
    · intro h i hi
      exact (h i hi).trans (x.property i hi)
  rw [hfilter]
  exact abs_card_filter_modEq_sub_div_le hpos

end ErdosSwarm.Erdos69
