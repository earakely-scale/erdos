import ErdosSwarm

/-!
Fixture for Erdős #318, `erdos_318.variants.contain_single_even` and `erdos_318.parts.i`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open Set

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos318.erdos_318.variants.contain_single_even :=
  ErdosSwarm.Results.erdos_318_single_even

example : type_of% @_root_.Erdos318.erdos_318.parts.i :=
  ErdosSwarm.Results.erdos_318_parts_i

/-- `contain_single_even`, written out literally. -/
example {A : Set ℕ} (hA : A.Infinite) (hA' : {n | n ∈ A \ {0} ∧ Even n}.ncard = 1) :
    ¬ Erdos318.P₁ A :=
  ErdosSwarm.Results.erdos_318_single_even hA hA'

/-- `parts.i`, written out literally. -/
example : ∃ A : Set ℕ, A.HasPosDensity ∧ ¬ Erdos318.P₁ A :=
  ErdosSwarm.Results.erdos_318_parts_i

/-- The parity step: `1/e` is never a sum of reciprocals of distinct odd numbers when `e` is even.
For instance `1/2 ≠ 1/3 + 1/5 + 1/7 + 1/9 + 1/11`. -/
example : (1 / (2 : ℕ) : ℝ) ≠ ∑ n ∈ ({3, 5, 7, 9, 11} : Finset ℕ), (1 / n : ℝ) :=
  ErdosSwarm.Erdos318.one_div_ne_sum_one_div_of_odd even_two two_ne_zero _ (by decide)

/-- The witness `{n | Odd n} ∪ {2}` has density `1/2`, and `2` is its only positive even
element. -/
example : ErdosSwarm.Erdos318.oddWithTwo.HasDensity (1 / 2) :=
  ErdosSwarm.Erdos318.hasDensity_oddWithTwo

example : {n | n ∈ ErdosSwarm.Erdos318.oddWithTwo \ {0} ∧ Even n} = {2} :=
  ErdosSwarm.Erdos318.even_part_oddWithTwo

example : 2 ∈ ErdosSwarm.Erdos318.oddWithTwo ∧ 7 ∈ ErdosSwarm.Erdos318.oddWithTwo ∧
    4 ∉ ErdosSwarm.Erdos318.oddWithTwo := by
  refine ⟨Or.inr rfl, Or.inl ⟨3, rfl⟩, ?_⟩
  rintro (h | h)
  · exact (Nat.not_even_iff_odd.2 h) ⟨2, rfl⟩
  · exact absurd h (by decide)

/-- Below `10`, the witness has the `6` elements `1, 2, 3, 5, 7, 9`. -/
example : ((ErdosSwarm.Erdos318.oddWithTwo ∩ Iio 10).ncard : ℝ) = 6 := by
  rw [ErdosSwarm.Erdos318.ncard_oddWithTwo_inter_Iio (by norm_num)]
  have : ({n : ℕ | Even n} ∩ Iio 10) = ((Finset.range 10).filter Even : Finset ℕ) := by
    ext n
    simp [and_comm]
  have hc : ((Finset.range 10).filter Even).card = 5 := by decide
  rw [this, Set.ncard_coe_finset, hc]
  norm_num

/-- The odd numbers alone have no positive even element, so the hypothesis of
`contain_single_even` is what separates them: FC records (`variants.odd`, Sattler) that they do
have `P₁`. Adding the single even number `2` destroys it. -/
example : ¬ Erdos318.P₁ ({n | Odd n} ∪ {2}) :=
  ErdosSwarm.Erdos318.contain_single_even
    (Nat.infinite_of_hasDensity_pos ErdosSwarm.Erdos318.hasDensity_oddWithTwo (by norm_num))
    (by rw [show ({n | Odd n} ∪ {2} : Set ℕ) = ErdosSwarm.Erdos318.oddWithTwo from rfl,
      ErdosSwarm.Erdos318.even_part_oddWithTwo, Set.ncard_singleton])

#print axioms ErdosSwarm.Results.erdos_318_single_even
#print axioms ErdosSwarm.Results.erdos_318_parts_i
#print axioms ErdosSwarm.Erdos318.contain_single_even
#print axioms ErdosSwarm.Erdos318.parts_i
