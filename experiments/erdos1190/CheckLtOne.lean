import ErdosSwarm

/-!
# Check: Erdős #1190, `erdos_1190.variants.lt_one` (Mirsky–Newman)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1190/CheckLtOne.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1190.erdos_1190.variants.lt_one :=
  ErdosSwarm.Results.erdos_1190_variants_lt_one

-- The same statement, written out token for token as in FC 1190.lean.
section Literal

open Filter Real

open scoped Topology

namespace Erdos1190

example (m : ℕ) (hm : 1 ≤ m) (S : Finset ℕ) (a : ℕ → ℤ)
    (hS : ∀ n ∈ S, m < n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 :=
  ErdosSwarm.Results.erdos_1190_variants_lt_one m hm S a hS hdisj

end Erdos1190

end Literal

section Cases

open ErdosSwarm.Erdos1190

-- The general form used: moduli at least `2`, no `m`.
example (S : Finset ℕ) (a : ℕ → ℤ) (hS : ∀ n ∈ S, 2 ≤ n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 :=
  sum_inv_lt_one S a hS hdisj

/-- The classes `0 mod 2`, `1 mod 4`, `3 mod 8` (`a n = n / 2 - 1`) are pairwise disjoint. -/
theorem disj_2_4_8 : ∀ n ∈ ({2, 4, 8} : Finset ℕ), ∀ n' ∈ ({2, 4, 8} : Finset ℕ), n ≠ n' →
    ¬ ∃ x : ℤ, x ≡ ((n / 2 : ℕ) : ℤ) - 1 [ZMOD n] ∧ x ≡ ((n' / 2 : ℕ) : ℤ) - 1 [ZMOD n'] := by
  intro n hn n' hn' hne ⟨x, hx, hx'⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn hn'
  rcases hn with rfl | rfl | rfl <;> rcases hn' with rfl | rfl | rfl <;>
    simp_all [Int.ModEq] <;> omega

-- Their reciprocal sum is `7 / 8 < 1`, as the theorem says.
example : (∑ n ∈ ({2, 4, 8} : Finset ℕ), (n : ℝ)⁻¹) = 7 / 8 := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

example : (∑ n ∈ ({2, 4, 8} : Finset ℕ), (n : ℝ)⁻¹) < 1 :=
  ErdosSwarm.Results.erdos_1190_variants_lt_one 1 le_rfl {2, 4, 8}
    (fun n => ((n / 2 : ℕ) : ℤ) - 1) (by decide) disj_2_4_8

-- The hypothesis `1 ≤ m` is needed: at `m = 0` the single class `0 mod 1` is all of `ℤ`, has
-- no partner to meet, and its reciprocal sum is exactly `1`.
example : ¬ ∀ (S : Finset ℕ) (a : ℕ → ℤ), (∀ n ∈ S, 0 < n) →
    (∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) →
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 := by
  intro h
  have := h {1} (fun _ => 0) (by decide) (by simp)
  norm_num at this

-- Distinct moduli are needed too: `0 mod 2` and `1 mod 2` are disjoint and sum to `1`; a
-- `Finset` of moduli cannot repeat `2`.

end Cases

/--
info: 'ErdosSwarm.Results.erdos_1190_variants_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1190_variants_lt_one
