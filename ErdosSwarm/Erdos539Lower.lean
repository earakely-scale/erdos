import FormalConjectures.ErdosProblems.«539»

/-!
# Erdős problem 539: the lower bound `√n ≪ h(n)`

`h(n) = cofactorThreshold n` is the least number of distinct cofactors `a / (a, b)`
(`a, b ∈ A`) over all sets `A` of `n` natural numbers. Erdős and Szemerédi proved
`√n ≪ h(n)`, which is FC's `erdos_539.variants.sq_isBigO`.

Proof. Let `D` be the set of cofactors of `A` and fix `b ∈ A` with `b > 0`. With
`g = (a, b)`, both `a / g` and `b / g` lie in `D`, and `a * (b / g) = (a / g) * b`.
Since `b / g > 0`, the pair `(a / g, b / g)` determines `a`. So `a ↦ (a / g, b / g)`
is injective from `A` into `D × D`, and `#A ≤ #D ^ 2`. Hence `Nat.sqrt n ≤ h(n)` for
`n ≥ 2`, and `√n < Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n ≤ 2 * h(n)`.
-/

namespace ErdosSwarm.Erdos539Lower

open Finset Filter Asymptotics Erdos539

/-- The cofactor set `{a / (a, b) : a, b ∈ A}` from FC's `IsCofactorLowerBound`. -/
abbrev cofactors (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun (a, b) ↦ a / a.gcd b

/-- `x * (b / (b, x)) = (x / (x, b)) * b`. -/
lemma mul_cofactor_eq (x b : ℕ) : x * (b / b.gcd x) = x / x.gcd b * b := by
  rw [Nat.gcd_comm b x, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right x b),
    Nat.div_mul_right_comm (Nat.gcd_dvd_left x b)]

/-- If `A` has a positive element, then `#A ≤ #(cofactors A) ^ 2`. -/
lemma card_le_sq_card_cofactors {A : Finset ℕ} {b : ℕ} (hb : b ∈ A) (hb0 : 0 < b) :
    #A ≤ #(cofactors A) ^ 2 := by
  have hmaps : Set.MapsTo (fun a ↦ (a / a.gcd b, b / b.gcd a)) (A : Set ℕ)
      (cofactors A ×ˢ cofactors A : Finset (ℕ × ℕ)) := by
    intro a ha
    simp only [coe_product, Set.mem_prod, mem_coe, mem_image, mem_product, Prod.exists]
    exact ⟨⟨a, b, ⟨ha, hb⟩, rfl⟩, ⟨b, a, ⟨hb, ha⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun a ↦ (a / a.gcd b, b / b.gcd a)) (A : Set ℕ) := by
    intro a _ a' _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hy : 0 < b / b.gcd a :=
      Nat.div_pos (Nat.gcd_le_left a hb0) (Nat.gcd_pos_of_pos_left a hb0)
    have e1 := mul_cofactor_eq a b
    have e2 := mul_cofactor_eq a' b
    rw [← h1, ← h2] at e2
    exact Nat.eq_of_mul_eq_mul_right hy (e1.trans e2.symm)
  calc #A ≤ #(cofactors A ×ˢ cofactors A) := card_le_card_of_injOn _ hmaps hinj
    _ = #(cofactors A) ^ 2 := by rw [card_product, sq]

/-- Every set of `n ≥ 2` natural numbers has at least `Nat.sqrt n` cofactors. -/
lemma isCofactorLowerBound_sqrt {n : ℕ} (hn : 2 ≤ n) : IsCofactorLowerBound n (Nat.sqrt n) := by
  intro A hA
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ A, 0 < b := by
    by_contra h
    simp only [not_exists, not_and, not_lt] at h
    have hsub : A ⊆ {0} := fun x hx ↦ mem_singleton.2 (Nat.le_zero.1 (h x hx))
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  have h := card_le_sq_card_cofactors hb hb0
  rw [hA] at h
  calc Nat.sqrt n ≤ Nat.sqrt (#(cofactors A) ^ 2) := Nat.sqrt_le_sqrt h
    _ = #(cofactors A) := Nat.sqrt_eq' _

/-- `Nat.sqrt n ≤ h(n)` for `n ≥ 2`. -/
lemma sqrt_le_cofactorThreshold {n : ℕ} (hn : 2 ≤ n) : Nat.sqrt n ≤ cofactorThreshold n := by
  refine le_csSup ⟨#(cofactors (range n)), fun m hm ↦ ?_⟩ (isCofactorLowerBound_sqrt hn)
  exact hm (range n) (card_range n)

/-- Erdős–Szemerédi: `√n ≪ h(n)`, as stated in FC's `erdos_539.variants.sq_isBigO`. -/
theorem sq_isBigO : type_of% @_root_.Erdos539.erdos_539.variants.sq_isBigO := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (Nat.sqrt n : ℝ) ≤ cofactorThreshold n := by
    exact_mod_cast sqrt_le_cofactorThreshold hn
  have h2 : √(n : ℝ) < Nat.sqrt n + 1 := Real.real_sqrt_lt_nat_sqrt_succ
  have h3 : (1 : ℝ) ≤ Nat.sqrt n := by exact_mod_cast Nat.sqrt_pos.2 (by omega)
  linarith

end ErdosSwarm.Erdos539Lower
