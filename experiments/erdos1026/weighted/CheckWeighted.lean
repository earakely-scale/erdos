import ErdosSwarm

/-!
Fixture for Erdős #1026: the weighted Erdős–Szekeres theorem
(`erdos_1026.variants.weighted_erdos_szekeres`), the main statement `erdos_1026` and
`erdos_1026.variants.lower_bound`. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file.
-/

open Finset

/-- The Results exports have the verbatim FC types. -/
example : type_of% @_root_.Erdos1026.erdos_1026.variants.weighted_erdos_szekeres :=
  ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres

example : type_of% @_root_.Erdos1026.erdos_1026 := ErdosSwarm.Results.erdos_1026

example : type_of% @_root_.Erdos1026.erdos_1026.variants.lower_bound :=
  ErdosSwarm.Results.erdos_1026_variants_lower_bound

/-- The weighted statement, written out literally. -/
example : ∀ (k : ℕ), 0 < k → ∀ (x : Fin (k ^ 2) → ℝ), Function.Injective x → (∀ i, 0 < x i) →
    (∑ i, x i) = 1 → ∃ S ∈ Erdos1026.monotonicSubsequenceSums x, 1 / (k : ℝ) ≤ S :=
  ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres

/-- `erdos_1026`, written out literally: `1` is the largest admissible constant. -/
example : IsGreatest Erdos1026.admissibleConstants 1 := ErdosSwarm.Results.erdos_1026

example : 1 / Real.sqrt 2 ∈ Erdos1026.admissibleConstants :=
  ErdosSwarm.Results.erdos_1026_variants_lower_bound

/-- `k = 1`: a single positive value `1`; the monotonic subsequence has sum at least `1`. -/
example : ∃ S ∈ Erdos1026.monotonicSubsequenceSums (fun _ : Fin (1 ^ 2) => (1 : ℝ)),
    1 / ((1 : ℕ) : ℝ) ≤ S :=
  ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres 1 one_pos _
    (fun i j _ => Subsingleton.elim (α := Fin 1) i j) (fun _ => one_pos) (by simp)

/-- `k = 2`: the values `0.4, 0.1, 0.3, 0.2` (sum `1`) have a monotonic subsequence with sum at
least `1/2` (here `0.4 + 0.3 + 0.2` is decreasing). -/
example : ∃ S ∈ Erdos1026.monotonicSubsequenceSums (![0.4, 0.1, 0.3, 0.2] : Fin (2 ^ 2) → ℝ),
    1 / ((2 : ℕ) : ℝ) ≤ S := by
  refine ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres 2 two_pos _ ?_ ?_ ?_
  · intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h
  · intro i
    fin_cases i <;> norm_num
  · simp [Fin.sum_univ_succ]
    norm_num

/-- The key lemma at `n = 1`: `x₀² ≤ S²` for some monotonic subsequence sum `S ≥ 0`. -/
example : ∃ S ∈ Erdos1026.monotonicSubsequenceSums (fun _ : Fin 1 => (3 : ℝ)),
    ∑ i, (fun _ : Fin 1 => (3 : ℝ)) i ^ 2 ≤ S ^ 2 ∧ 0 ≤ S :=
  ErdosSwarm.Erdos1026Weighted.exists_sum_sq_le _ (fun i j _ => Subsingleton.elim i j)
    (fun _ => by norm_num)

/-- The key lemma at `n = 4`, as stated in the module. -/
example (x : Fin 4 → ℝ) (hx : Function.Injective x) (hpos : ∀ i, 0 < x i) :
    ∃ S ∈ Erdos1026.monotonicSubsequenceSums x, ∑ i, x i ^ 2 ≤ S ^ 2 :=
  let ⟨S, hS, h, _⟩ := ErdosSwarm.Erdos1026Weighted.exists_sum_sq_le x hx hpos
  ⟨S, hS, h⟩

/-- info: 'ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1026_variants_weighted_erdos_szekeres

/-- info: 'ErdosSwarm.Results.erdos_1026' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1026

/-- info: 'ErdosSwarm.Results.erdos_1026_variants_lower_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Results.erdos_1026_variants_lower_bound

/-- info: 'ErdosSwarm.Erdos1026Weighted.exists_sum_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos1026Weighted.exists_sum_sq_le
