import ErdosSwarm

/-! Check the centered moment bound for brief C of the Erdős #530 marginal plan. -/

open Finset ErdosSwarm.Erdos530Marginal

example (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    bern U b (fun S => Real.exp (t * (f S - bern U b f))) ≤
      Real.exp ((U.card : ℝ) * t ^ 2 / 8) :=
  bounded_differences_mgf U f hf hb0 hb1 t

-- The empty cube is deterministic for every retention and tilt.
example (f : Finset ℕ → ℝ) (b t : ℝ) :
    bern ∅ b (fun S => Real.exp (t * (f S - bern ∅ b f))) = 1 := by
  simp [bern]

-- At tilt zero the bound is an equality for any finite cube.
example (U : Finset ℕ) (f : Finset ℕ → ℝ) (b : ℝ) :
    bern U b (fun S => Real.exp (0 * (f S - bern U b f))) = 1 := by
  simp [bern, sum_pow_mul_eq_add_pow]

private abbrev sites : Finset ℕ := {2, 5}

private def exactlyOne (S : Finset ℕ) : ℝ := if S.card = 1 then 1 else 0

private theorem exactlyOne_lipschitz (U : Finset ℕ) :
    ∀ S ⊆ U, ∀ v ∈ U, |exactlyOne (insert v S) - exactlyOne (S.erase v)| ≤ 1 := by
  intro S _ v _
  unfold exactlyOne
  split_ifs <;> norm_num

-- With a single biased bit this also tests the orientation of the retention weights.
example {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (t : ℝ) :
    (1 - b) * Real.exp (t * (-b)) + b * Real.exp (t * (1 - b)) ≤ Real.exp (t ^ 2 / 8) := by
  have single (f : Finset ℕ → ℝ) :
      bern {2} b f = (1 - b) * f ∅ + b * f {2} := by
    unfold bern
    rw [show ({2} : Finset ℕ).powerset = {∅, {2}} by decide, sum_insert (by decide)]
    simp
  have hmean : bern {2} b exactlyOne = b := by simp [single, exactlyOne]
  have h := bounded_differences_mgf {2} exactlyOne (exactlyOne_lipschitz {2}) hb0 hb1 t
  simpa [hmean, single, exactlyOne] using h

private theorem fair_two_sites (f : Finset ℕ → ℝ) :
    bern sites (1 / 2) f = (f ∅ + f {2} + f {5} + f sites) / 4 := by
  unfold bern
  rw [show sites.powerset = {∅, {2}, {5}, sites} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [sites]
  ring

-- A nonlinear statistic on two independent fair bits takes both values with probability 1/2.
example (t : ℝ) :
    (Real.exp (-(t / 2)) + Real.exp (t / 2)) / 2 ≤ Real.exp (t ^ 2 / 4) := by
  have hmean : bern sites (1 / 2) exactlyOne = 1 / 2 := by
    rw [fair_two_sites]
    norm_num [exactlyOne, sites]
  have h := bounded_differences_mgf sites exactlyOne (exactlyOne_lipschitz sites)
    (b := 1 / 2) (by norm_num) (by norm_num) t
  rw [hmean, fair_two_sites] at h
  norm_num [sites, exactlyOne] at h
  convert h using 1 <;> ring_nf

/-- info: 'ErdosSwarm.Erdos530Marginal.bounded_differences_mgf' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.bounded_differences_mgf
