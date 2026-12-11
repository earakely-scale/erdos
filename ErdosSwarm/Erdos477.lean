import FormalConjectures.ErdosProblems.«477»

/-!
# Erdős Problem 477, `variants.S_sq`: the squares have no complement in `ℤ` (Sekanina 1959)

There is no set `A ⊆ ℤ` such that every integer is `a + k²` for exactly one pair
`(a, k²)` with `a ∈ A`.

Proof. Write `S = {k² : k ∈ ℤ}`. If `a ≠ b` lie in `A` and `a + s = b + t` with `s, t ∈ S`,
then `z = a + s` has two representations. So `a - b ∉ S - S`. But `S - S` contains every
odd number, `2k + 1 = (k + 1)² - k²`, and every multiple of `4`, `4k = (k + 1)² - (k - 1)²`.
Hence `a - b ≡ 2 (mod 4)` for all distinct `a, b ∈ A`, and `A` has no three distinct
elements. On the other hand `S ≥ 0`, so a representation of `z` uses some `a ≤ z`. Taking
`z = 0`, then `z = a₀ - 1`, then `z = a₁ - 1` gives `a₂ < a₁ < a₀` in `A`: a contradiction.

* `eq_of_add_sq_eq`: uniqueness forces `a = b` from `a + j² = b + k²`.
* `sub_emod_four`: distinct elements of `A` differ by `2 (mod 4)`.
* `exists_le`: at or below any `z` there is an element of `A` (`a ≤ z - k²`).
* `S_sq`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos477

open Polynomial Set

/-- The evaluation of `X ^ 2` at `k`. -/
theorem eval_X_sq (k : ℤ) : (X ^ 2 : ℤ[X]).eval k = k ^ 2 := by
  simp

/-- Every integer has exactly one representation `a + s` with `a ∈ A` and `s` a square. -/
def UniqueRep (A : Set ℤ) : Prop :=
  ∀ z, ∃! a ∈ A ×ˢ (Set.range (X ^ 2 : ℤ[X]).eval), z = a.1 + a.2

/-- Under unique representation, `a + j² = b + k²` with `a, b ∈ A` forces `a = b`. -/
theorem eq_of_add_sq_eq {A : Set ℤ} (h : UniqueRep A) {a b j k : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (hab : a + j ^ 2 = b + k ^ 2) : a = b := by
  obtain ⟨p, -, huniq⟩ := h (a + j ^ 2)
  have h1 : (a, j ^ 2) = p := huniq _ ⟨Set.mk_mem_prod ha ⟨j, eval_X_sq j⟩, rfl⟩
  have h2 : (b, k ^ 2) = p := huniq _ ⟨Set.mk_mem_prod hb ⟨k, eval_X_sq k⟩, hab⟩
  exact (Prod.ext_iff.1 (h1.trans h2.symm)).1

/-- Under unique representation, distinct elements of `A` differ by `2 (mod 4)`: odd
differences are `(k + 1)² - k²` and multiples of `4` are `(k + 1)² - (k - 1)²`. -/
theorem sub_emod_four {A : Set ℤ} (h : UniqueRep A) {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A)
    (hne : a ≠ b) : (a - b) % 4 = 2 := by
  by_contra hmod
  have hcases : (a - b) % 2 = 1 ∨ (a - b) % 4 = 0 := by omega
  rcases hcases with hodd | h0
  · have hk : a - b = 2 * ((a - b) / 2) + 1 := by omega
    exact hne (eq_of_add_sq_eq h ha hb (j := (a - b) / 2) (k := (a - b) / 2 + 1)
      (by linear_combination hk))
  · have hk : a - b = 4 * ((a - b) / 4) := by omega
    exact hne (eq_of_add_sq_eq h ha hb (j := (a - b) / 4 - 1) (k := (a - b) / 4 + 1)
      (by linear_combination hk))

/-- Under unique representation, every `z` is at least some element of `A`. -/
theorem exists_le {A : Set ℤ} (h : UniqueRep A) (z : ℤ) : ∃ a ∈ A, a ≤ z := by
  obtain ⟨p, ⟨hp, hz⟩, -⟩ := h z
  obtain ⟨k, hk⟩ := (Set.mem_prod.1 hp).2
  refine ⟨p.1, (Set.mem_prod.1 hp).1, ?_⟩
  have hk' : p.2 = k ^ 2 := by rw [← hk]; exact eval_X_sq k
  rw [hz, hk']
  nlinarith [sq_nonneg k]

/-- No set has unique representation by the squares. -/
theorem not_uniqueRep (A : Set ℤ) : ¬ UniqueRep A := by
  intro h
  obtain ⟨a₀, h₀, -⟩ := exists_le h 0
  obtain ⟨a₁, h₁, hle₁⟩ := exists_le h (a₀ - 1)
  obtain ⟨a₂, h₂, hle₂⟩ := exists_le h (a₁ - 1)
  have e01 := sub_emod_four h h₀ h₁ (by omega)
  have e12 := sub_emod_four h h₁ h₂ (by omega)
  have e02 := sub_emod_four h h₀ h₂ (by omega)
  omega

/-- **Erdős #477, `variants.S_sq`** (Sekanina 1959): for `f = X²` no `A ⊆ ℤ` represents every
integer uniquely as `a + f(k)`. -/
theorem S_sq : type_of% @_root_.Erdos477.erdos_477.variants.S_sq := by
  intro A
  by_contra hcon
  exact not_uniqueRep A fun z => not_not.1 fun hz => hcon ⟨z, hz⟩

end ErdosSwarm.Erdos477
