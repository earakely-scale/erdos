import ErdosSwarm

/-!
Fixture for Erdős #133, the main statement `erdos_133`: `f(n)/√n` does not tend to infinity,
where `f n` is the least maximum degree of a triangle-free graph on `n` vertices with diameter `2`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos133.erdos_133 :=
  ErdosSwarm.Results.erdos_133

example : type_of% @_root_.Erdos133.erdos_133 :=
  ErdosSwarm.Erdos133.erdos_133

open Filter Asymptotics SimpleGraph

namespace Erdos133

-- the FC statement, token for token (FC 133.lean:68, inside `namespace Erdos133`)
example : ¬ Tendsto (fun n : ℕ ↦ (f n : ℝ) / √n) atTop atTop :=
  ErdosSwarm.Results.erdos_133

end Erdos133

open ErdosSwarm.Erdos133

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

-- the connection set at `p = 11`: `(1, 1)` and `(1, -1)` lie in `S`, `(0, 1)` does not
example : InS ((1, 1) : ZMod 11 × ZMod 11) := ⟨by decide, Or.inl (by decide)⟩
example : InS ((1, -1) : ZMod 11 × ZMod 11) := ⟨by decide, Or.inr (by decide)⟩
example : ¬ InS ((0, 1) : ZMod 11 × ZMod 11) := fun h => h.1 rfl

-- `S + S` misses `S` (triangle-freeness): `(1, 1) + (2, 4) = (3, 5)` is not in `S` mod 11
example : ¬ InS (((1, 1) : ZMod 11 × ZMod 11) + (2, 4)) := by
  exact not_inS_add (by norm_num) ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inl (by decide)⟩

-- `(0, 1)` is a sum of two elements of `S` mod 11 (`-1` is a non-square mod 11)
example : ∃ x y : ZMod 11 × ZMod 11, InS x ∧ InS y ∧ x + y = (0, 1) := by
  rcases inS_or_add (p := 11) (by norm_num) (z := (0, 1)) (by decide) with h | h
  · exact absurd h.1 (by decide)
  · exact h

-- the Cayley graph on `11 * 11 = 121` vertices: triangle-free, diameter `2`, degrees `≤ 22`
example : (cay 11).CliqueFree 3 := by
  exact cay_cliqueFree (by norm_num)
example : (cay 11).diam = 2 := by
  exact cay_diam (by norm_num)

-- so `f 121 ≤ 22`; with the accepted lower bound `√n - 1 < f n`, `10 < f 121 ≤ 22`
example : Erdos133.f (11 * 11) ≤ 2 * 11 := by
  exact f_mul_self_le (by norm_num)
example : (10 : ℝ) < Erdos133.f 121 ∧ Erdos133.f 121 ≤ 22 := by
  refine ⟨?_, f_mul_self_le (p := 11) (by norm_num)⟩
  have h := sqrt_sub_one_lt_f (n := 121) (by norm_num)
  have h11 : Real.sqrt ((121 : ℕ) : ℝ) = 11 := by
    rw [show ((121 : ℕ) : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h11] at h
  linarith

-- the next prime `p ≡ 11 (mod 12)`: `f (23 * 23) ≤ 46`
example : Erdos133.f (23 * 23) ≤ 2 * 23 := by
  exact f_mul_self_le (by norm_num)

/--
info: 'ErdosSwarm.Results.erdos_133' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_133
