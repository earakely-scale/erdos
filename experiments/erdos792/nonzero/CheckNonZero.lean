import ErdosSwarm

/-!
Root-only fixture for `ErdosSwarm/Erdos792NonZero.lean` (Erdős #792).

* The three theorems restated: Alon–Kleitman for nonzero integers, `n ≤ 3 f(n)` for `n ≥ 2`
  with FC's `Erdos792.f` (zero and negative integers allowed), and `f 3 = 1`.
* The nonzero bound applied to `{-2, -1, 1, 2}`, which has negative elements and so is outside
  the scope of `alon_kleitman_of_pos`: it gives a sum-free subset with at least two elements
  (for example `{-2, 2}`, whose sums `-4, 0, 4` miss it).
* `2 ≤ f 4` from `le_three_mul_f`.
* Axiom pins for all three theorems.
-/

open Finset

namespace ErdosSwarm.Erdos792.CheckNonZero

theorem check_alon_kleitman_of_ne_zero (A : Finset ℤ) (h_ne_zero : ∀ a ∈ A, a ≠ 0)
    (h_ne : A.Nonempty) :
    ∃ B ⊆ A, IsSumFree (B : Set ℤ) ∧ A.card + 1 ≤ 3 * B.card :=
  ErdosSwarm.Erdos792.alon_kleitman_of_ne_zero A h_ne_zero h_ne

theorem check_le_three_mul_f {n : ℕ} (hn : 2 ≤ n) : n ≤ 3 * _root_.Erdos792.f n :=
  ErdosSwarm.Erdos792.le_three_mul_f hn

theorem check_f_three : _root_.Erdos792.f 3 = 1 :=
  ErdosSwarm.Erdos792.f_three

/-- `{-2, -1, 1, 2}` has a sum-free subset with `4 + 1 ≤ 3 |B|`, i.e. at least two elements. -/
example : ∃ B ⊆ ({-2, -1, 1, 2} : Finset ℤ), IsSumFree (B : Set ℤ) ∧ 2 ≤ B.card := by
  obtain ⟨B, hB, hfree, hle⟩ :=
    check_alon_kleitman_of_ne_zero {-2, -1, 1, 2} (by decide) (by decide)
  rw [show ({-2, -1, 1, 2} : Finset ℤ).card = 4 by decide] at hle
  exact ⟨B, hB, hfree, by omega⟩

/-- A concrete such subset: `{-2, 2}` is sum-free (`-4, 0, 4 ∉ {-2, 2}`). -/
example : IsSumFree (({-2, 2} : Finset ℤ) : Set ℤ) := by
  rw [isSumFree_iff]
  norm_num

/-- `2 ≤ f 4`, from `4 ≤ 3 f 4`. -/
example : 2 ≤ _root_.Erdos792.f 4 := by
  have := check_le_three_mul_f (n := 4) (by norm_num)
  omega

/-- The bound is tight at `n = 3`: `3 = 3 f 3`. -/
example : 3 = 3 * _root_.Erdos792.f 3 := by
  rw [check_f_three]

end ErdosSwarm.Erdos792.CheckNonZero

/--
info: 'ErdosSwarm.Erdos792.alon_kleitman_of_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos792.alon_kleitman_of_ne_zero

/--
info: 'ErdosSwarm.Erdos792.le_three_mul_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos792.le_three_mul_f

/--
info: 'ErdosSwarm.Erdos792.f_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos792.f_three
