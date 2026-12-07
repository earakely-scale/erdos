import ErdosSwarm

/-!
# Check: Erdős #261, Borwein–Loring, `parts.i` and two representations of `7/4`

Restates the four Formal Conjectures statements through the root import, `_root_`-qualified by
`type_of%` and token for token, and closes them with the exported results. Instances: `m = 2`
gives `n = 4` and `4/2^4 = 5/2^5 + 6/2^6`; the two representations of `7/4` differ at index 3.
-/

open scoped Cardinal
open ErdosSwarm.Erdos261

example : type_of% @_root_.Erdos261.erdos_261.variants.borwein_loring :=
  ErdosSwarm.Results.erdos_261_variants_borwein_loring
example : type_of% @_root_.Erdos261.erdos_261.variants.borwein_loring_property :=
  ErdosSwarm.Results.erdos_261_variants_borwein_loring_property
example : type_of% @_root_.Erdos261.erdos_261.parts.i :=
  ErdosSwarm.Results.erdos_261_parts_i
example : type_of% @_root_.Erdos261.erdos_261.variants.two_representations :=
  ErdosSwarm.Results.erdos_261_variants_two_representations

-- The upstream statements, token for token (pinned FC 261.lean lines 58, 66, 77 and 113).
section Literal
open _root_.Erdos261

example (m : ℕ) (hm : 0 < m) :
    let n := 2 ^ (m + 1) - m - 2
    n / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), k / (2 ^ k : ℚ) :=
  ErdosSwarm.Results.erdos_261_variants_borwein_loring m hm

example (m : ℕ) (hm : 2 ≤ m) :
    Erdos261Prop (2 ^ (m + 1) - m - 2) :=
  ErdosSwarm.Results.erdos_261_variants_borwein_loring_property m hm

example : {n : ℕ | 0 < n ∧ Erdos261Prop n}.Infinite :=
  ErdosSwarm.Results.erdos_261_parts_i

example : ∃ x : ℚ,
    2 ≤ #{a : ℕ → ℕ | Erdos261InfiniteRepresentation x a} :=
  ErdosSwarm.Results.erdos_261_variants_two_representations

end Literal

/-- The identity holds for every `m`, also `m = 0`. -/
example (m : ℕ) :
    let n := 2 ^ (m + 1) - m - 2
    n / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), k / (2 ^ k : ℚ) :=
  borwein_loring m

/-- The instance `m = 2`, `n = 4`: `4/2^4 = 5/2^5 + 6/2^6`. -/
example : ((4 : ℕ) : ℚ) / 2 ^ 4 = 5 / 2 ^ 5 + 6 / 2 ^ 6 := by
  have h := ErdosSwarm.Results.erdos_261_variants_borwein_loring 2 (by norm_num)
  have hn : 2 ^ (2 + 1) - 2 - 2 = 4 := by norm_num
  simp only [hn] at h
  rw [h, show Finset.Ioc 4 (4 + 2) = {5, 6} by decide, Finset.sum_pair (by norm_num)]
  norm_num

example : _root_.Erdos261.Erdos261Prop 4 :=
  ErdosSwarm.Results.erdos_261_variants_borwein_loring_property 2 le_rfl

/-- The two representations of `7/4`: `a₁` skips `4`, `a₂` skips `5` and `6`. -/
example : a₁ 3 = 5 ∧ a₂ 3 = 4 ∧ a₁ 2 = 3 ∧ a₂ 4 = 7 := by decide
example : _root_.Erdos261.Erdos261InfiniteRepresentation (7 / 4) a₁ := rep_a₁
example : _root_.Erdos261.Erdos261InfiniteRepresentation (7 / 4) a₂ := rep_a₂

#print axioms ErdosSwarm.Results.erdos_261_variants_borwein_loring
#print axioms ErdosSwarm.Results.erdos_261_variants_borwein_loring_property
#print axioms ErdosSwarm.Results.erdos_261_parts_i
#print axioms ErdosSwarm.Results.erdos_261_variants_two_representations
