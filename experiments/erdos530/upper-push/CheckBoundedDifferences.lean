import ErdosSwarm

/-! Check brief C (`bounded_differences`) of the Erdős #530 marginal plan through the root. -/

open Finset ErdosSwarm.Erdos530Marginal
open scoped Classical

-- The exact statement of `Plan.lean`'s brief C, closed by the root export.
example (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ S ⊆ U, ∀ v ∈ U, |f (insert v S) - f (S.erase v)| ≤ 1) {b t : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (ht : 0 ≤ t) :
    bern U b (fun S => if bern U b f + t ≤ f S then 1 else 0) ≤
      Real.exp (-2 * t ^ 2 / U.card) :=
  bounded_differences U f hf hb0 hb1 ht

-- The empty cube: the right side is `exp 0 = 1`, and the theorem gives a probability bound.
example (f : Finset ℕ → ℝ) {b t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (ht : 0 ≤ t) :
    bern ∅ b (fun S => if bern ∅ b f + t ≤ f S then 1 else 0) ≤ 1 := by
  have h := bounded_differences ∅ f (by simp) hb0 hb1 ht
  simpa using h

-- At `t = 0` the bound is `1`, and it is attained by a constant statistic.
example (U : Finset ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    bern U b (fun S => if bern U b (fun _ => 0) + 0 ≤ (fun _ => (0 : ℝ)) S then 1 else 0) = 1 ∧
      bern U b (fun S => if bern U b (fun _ => 0) + 0 ≤ (fun _ => (0 : ℝ)) S then 1 else 0) ≤
        Real.exp (-2 * 0 ^ 2 / U.card) := by
  refine ⟨by simp [bern, sum_pow_mul_eq_add_pow], ?_⟩
  exact bounded_differences U (fun _ => 0) (by simp) hb0 hb1 le_rfl

private abbrev sites : Finset ℕ := {2, 5}

private theorem card_lipschitz (U : Finset ℕ) :
    ∀ S ⊆ U, ∀ v ∈ U, |((insert v S).card : ℝ) - ((S.erase v).card : ℝ)| ≤ 1 := by
  intro S _ v _
  have h : insert v S = insert v (S.erase v) := by
    ext x
    by_cases hx : x = v <;> simp [hx]
  rw [h, card_insert_of_notMem (notMem_erase v S), Nat.cast_add, Nat.cast_one]
  norm_num

private theorem fair_two_sites (f : Finset ℕ → ℝ) :
    bern sites (1 / 2) f = (f ∅ + f {2} + f {5} + f sites) / 4 := by
  unfold bern
  rw [show sites.powerset = {∅, {2}, {5}, sites} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  norm_num [sites]
  ring

-- A nonconstant statistic: the number of retained sites of two fair bits. Its mean is `1`,
-- both sites survive with probability `1/4`, and the theorem at `t = 1` bounds this by `e⁻¹`.
example : bern sites (1 / 2) (fun S => (S.card : ℝ)) = 1 ∧
    bern sites (1 / 2) (fun S =>
      if bern sites (1 / 2) (fun S => (S.card : ℝ)) + 1 ≤ (S.card : ℝ) then 1 else 0) = 1 / 4 ∧
    (1 : ℝ) / 4 ≤ Real.exp (-1) := by
  have hmean : bern sites (1 / 2) (fun S => (S.card : ℝ)) = 1 := by
    rw [fair_two_sites]
    norm_num [sites]
  have hprob : bern sites (1 / 2) (fun S =>
      if bern sites (1 / 2) (fun S => (S.card : ℝ)) + 1 ≤ (S.card : ℝ) then 1 else 0) =
        1 / 4 := by
    rw [hmean, fair_two_sites]
    norm_num [sites]
  refine ⟨hmean, hprob, ?_⟩
  have h := bounded_differences sites (fun S => (S.card : ℝ)) (card_lipschitz sites)
    (b := 1 / 2) (t := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [hprob] at h
  convert h using 2
  norm_num [sites]

/-- info: 'ErdosSwarm.Erdos530Marginal.bounded_differences' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.bounded_differences
