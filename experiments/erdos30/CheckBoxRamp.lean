import ErdosSwarm

/-!
# Tests for Erdos30BoxRamp
-/

open Finset ErdosSwarm.Erdos30 ErdosSwarm.Erdos30.TwoWidths

example {G : Type*} [AddCommGroup G] (g : G) (f : G → ℝ) {n b : ℕ} (hb : 0 < b) (h : b ≤ n) (x : G) :
    let P := mix g n (p n) f
    let R := mix g n (rev n) f
    2*b*mix g n (box b) f x = ((n:ℝ)+1)*(P x-P (x+b • g)) +
      ∑ i ∈ range b, (P (x+(i+1) • g)+R (x+(i+1) • g)) :=
  ErdosSwarm.Erdos30.TwoWidths.box_identity g f hb h x

#print axioms ErdosSwarm.Erdos30.TwoWidths.box_identity

example {G : Type*} [AddCommGroup G] [Fintype G] (g : G) (f : G → ℝ) {n b : ℕ} (hb : 0 < b) (h : n+1 = 10*b) :
    ∑ x, mix g n (box b) f x ^ 2 ≤ 121 * ∑ x, mix g n (p n) f x ^ 2 :=
  ErdosSwarm.Erdos30.TwoWidths.box_energy_le g f hb h

#print axioms ErdosSwarm.Erdos30.TwoWidths.box_energy_le

example (f : ZMod 13 → ℝ) :
    ∑ x, mix 0 9 (box 1) f x ^ 2 ≤ 121 * ∑ x, mix 0 9 (p 9) f x ^ 2 :=
  box_energy_le 0 f (by decide) (by decide)

/- The same scale with a nonzero step, and the next admissible scale. -/
example (f : ZMod 13 → ℝ) :
    ∑ x, mix 1 9 (box 1) f x ^ 2 ≤ 121 * ∑ x, mix 1 9 (p 9) f x ^ 2 :=
  box_energy_le 1 f (by decide) (by decide)

example (f : ZMod 37 → ℝ) :
    ∑ x, mix 5 19 (box 2) f x ^ 2 ≤ 121 * ∑ x, mix 5 19 (p 19) f x ^ 2 :=
  box_energy_le 5 f (by decide) (by decide)

/- Both kernels have total weight one at the smallest scale, and at b = 1
the box average is the function itself. -/
example : ∑ i ∈ range 9, p 9 i = 1 := by norm_num [sum_range_succ, p]

example : ∑ i ∈ range 9, box 1 i = 1 := by norm_num [sum_range_succ, TwoWidths.box]

example (f : ZMod 13 → ℝ) (x : ZMod 13) : mix 1 9 (box 1) f x = f x := by
  simp [mix, TwoWidths.box]
