import Mathlib
import FormalConjectures.ErdosProblems.«338»

/-!
# Erdős #338: the squares have basis order exactly 4

This proves the first conjunct of the Formal Conjectures statement `erdos_338.variants.squares`
(FC 338.lean:328), `basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4`. The second conjunct,
restricted order `5` (Pall 1933), is not proved here, so nothing is added to `Results.lean`.

* `hasOrder_sq_four`: every `m` is a sum of four squares (`Nat.sum_four_squares`, Lagrange), so the
  multiset `{a², b², c², d²}` witnesses `HasOrder _ 4`.
* `not_hasOrder_sq_three`: a square is `0`, `1` or `4` mod `8`, so a multiset of at most three
  squares never sums to `7` mod `8`. If every `m ≥ N` were a sum of at most three squares,
  `8N + 7` would be one.
* `basisOrder_sq`: `HasOrder` is monotone in the number of summands, so every `h` with
  `HasOrder _ h` has `h ≥ 4`, and the infimum is attained at `4`.
-/

namespace ErdosSwarm.Erdos338

open Filter

/-- More summands allowed: `HasOrder A h` is monotone in `h`. -/
theorem hasOrder_mono {A : Set ℕ} {h h' : ℕ} (hA : Erdos338.HasOrder A h) (hle : h ≤ h') :
    Erdos338.HasOrder A h' :=
  hA.mono fun _ ⟨S, hS, hc, hs⟩ => ⟨S, hS, hc.trans hle, hs⟩

/-- Lagrange's four-square theorem: the squares are a basis of order `4`. -/
theorem hasOrder_sq_four : Erdos338.HasOrder (Set.range fun k : ℕ ↦ k ^ 2) 4 := by
  refine Eventually.of_forall fun m => ?_
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  refine ⟨{a ^ 2, b ^ 2, c ^ 2, d ^ 2}, ?_, by simp, ?_⟩
  · intro x hx
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · simp [← h, add_assoc]

/-- A square is `0`, `1` or `4` mod `8`. -/
theorem sq_mod_eight (k : ℕ) : k ^ 2 % 8 = 0 ∨ k ^ 2 % 8 = 1 ∨ k ^ 2 % 8 = 4 := by
  have hk := Nat.mod_lt k (by norm_num : 8 > 0)
  rw [Nat.pow_mod]
  interval_cases k % 8 <;> simp

/-- A multiset of at most three squares does not sum to `7` mod `8`. -/
theorem sum_mod_eight_ne_seven (S : Multiset ℕ) (hS : ∀ x ∈ S, x ∈ Set.range fun k : ℕ ↦ k ^ 2)
    (hc : S.card ≤ 3) : S.sum % 8 ≠ 7 := by
  have sq : ∀ x ∈ S, x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 4 := by
    intro x hx
    obtain ⟨k, rfl⟩ := hS x hx
    exact sq_mod_eight k
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3) with h | h | h | h
  · rw [Multiset.card_eq_zero.1 h]
    simp
  · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h
    have := sq x (by simp)
    simp only [Multiset.sum_singleton]
    omega
  · obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
    have := sq x (by simp)
    have := sq y (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega
  · obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 h
    have := sq x (by simp)
    have := sq y (by simp)
    have := sq z (by simp)
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
    omega

/-- Numbers `≡ 7 (mod 8)` are not sums of three squares, so the squares are not a basis of
order `3`. -/
theorem not_hasOrder_sq_three : ¬ Erdos338.HasOrder (Set.range fun k : ℕ ↦ k ^ 2) 3 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  obtain ⟨S, hS, hc, hs⟩ := hN (8 * N + 7) (by omega)
  exact sum_mod_eight_ne_seven S hS hc (by omega)

/-- The first conjunct of FC `erdos_338.variants.squares`: the squares have basis order `4`. -/
theorem basisOrder_sq : Erdos338.basisOrder (Set.range fun k : ℕ ↦ k ^ 2) = 4 := by
  refine le_antisymm (iInf₂_le 4 hasOrder_sq_four) (le_iInf₂ fun h hh => ?_)
  have : 4 ≤ h := by
    by_contra hlt
    exact not_hasOrder_sq_three (hasOrder_mono hh (by omega))
  exact_mod_cast this

end ErdosSwarm.Erdos338
