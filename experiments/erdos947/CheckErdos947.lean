import ErdosSwarm

/-! # Checking Erdős Problem 947 (no exact covering system with distinct moduli) -/

open Function ErdosSwarm.Erdos947

/-- The FC statement, restated token for token, proved by the module theorem. -/
example : ¬ ∃ c : StrictCoveringSystem ℤ, Pairwise (Disjoint on c.coset) :=
  ErdosSwarm.Erdos947.erdos_947

/-- The same literal statement, proved by the Results export. -/
example : ¬ ∃ c : StrictCoveringSystem ℤ, Pairwise (Disjoint on c.coset) :=
  ErdosSwarm.Results.erdos_947

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos947.erdos_947 := ErdosSwarm.Erdos947.erdos_947
example : type_of% @_root_.Erdos947.erdos_947 := ErdosSwarm.Results.erdos_947

/- ## Distinct moduli are needed: `{0 mod 2, 1 mod 2}` is an exact covering system of `ℤ` -/

/-- The exact cover `0 (mod 2)`, `1 (mod 2)` as an FC `CoveringSystem ℤ`. -/
noncomputable abbrev evenOdd : CoveringSystem ℤ where
  ι := Fin 2
  residue := ![0, 1]
  moduli := fun _ => Ideal.span {2}
  unionCovers := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · refine ⟨0, Set.mem_add.mpr ⟨0, rfl, x, ?_, by simp⟩⟩
      exact Ideal.mem_span_singleton.mpr (Int.dvd_of_emod_eq_zero h)
    · refine ⟨1, Set.mem_add.mpr ⟨1, rfl, x - 1, ?_, by simp⟩⟩
      exact Ideal.mem_span_singleton.mpr (Int.ModEq.dvd h.symm)
  ne_bot := fun _ => by simp
  ne_top := fun _ => by
    rw [Ne, Ideal.span_singleton_eq_top]
    decide

/-- Its two cosets are disjoint (`mem_coset_iff` reads membership as `2 ∣ x - r`). -/
example : Pairwise (Disjoint on evenOdd.coset) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rw [mem_coset_iff] at hi hj
  have h2 : ∀ k : Fin 2, Ideal.absNorm (evenOdd.moduli k) = 2 := fun k => by
    change Ideal.absNorm (Ideal.span {(2 : ℤ)}) = 2
    rw [Ideal.absNorm_span_singleton]; simp
  rw [h2 i] at hi
  rw [h2 j] at hj
  fin_cases i <;> fin_cases j <;> simp_all [evenOdd] <;> omega

/-- …but its moduli repeat, so it is not a `StrictCoveringSystem`. -/
example : ¬ Injective evenOdd.moduli := fun h =>
  absurd (h (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl) (by decide)

/-- `mem_coset_iff` on an instance: `5 ≡ 1 (mod 2)`, so `5` lies in the odd coset. -/
example : (5 : ℤ) ∈ evenOdd.coset (1 : Fin 2) := by
  rw [mem_coset_iff]
  change ((Ideal.absNorm (Ideal.span {(2 : ℤ)}) : ℕ) : ℤ) ∣ 5 - 1
  rw [Ideal.absNorm_span_singleton]
  simp

/- ## Disjointness is needed: a covering with distinct moduli `2, 3, 4, 6, 12` -/

/-- `0 (2), 0 (3), 1 (4), 5 (6), 7 (12)` covers every natural number… -/
example : ∀ x : ℕ, ∃ i : Fin 5,
    x % (![2, 3, 4, 6, 12] : Fin 5 → ℕ) i = (![0, 0, 1, 5, 7] : Fin 5 → ℕ) i := by
  intro x
  have : x % 2 = 0 ∨ x % 3 = 0 ∨ x % 4 = 1 ∨ x % 6 = 5 ∨ x % 12 = 7 := by omega
  rcases this with h | h | h | h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h⟩
  · exact ⟨2, by simpa using h⟩
  · exact ⟨3, by simpa using h⟩
  · exact ⟨4, by simpa using h⟩

/-- …with distinct moduli, but not exactly once: `0` is in the first two classes. -/
example : Injective (![2, 3, 4, 6, 12] : Fin 5 → ℕ) := by decide
example : 0 % 2 = 0 ∧ 0 % 3 = 0 := by decide

/- ## The two counting facts behind the proof, at `m = 3` -/

/-- A primitive cube root of unity sums to zero over a period. -/
example : ∑ j ∈ Finset.range 3, Complex.exp (2 * Real.pi * Complex.I / 3) ^ j = 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  push_cast at hζ
  exact geom_sum_eq_zero_of_pow_eq_one (hζ.ne_one (by norm_num)) hζ.pow_eq_one

/-- The sum identity at `m = 3` with moduli `2, 3` and `N = 6`: the class of modulus `2 < m`
contributes `ζ^a · ∑_{j < 6/2} (ζ²)^j = 0`, and the class of modulus `m = 3` contributes
`ζ^b · ∑_{j < 6/3} (ζ³)^j = ζ^b · N/m = 2 ζ^b`. -/
example (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ a *
        ∑ j ∈ Finset.range (6 / 2), (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ 2) ^ j +
      Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ b *
        ∑ j ∈ Finset.range (6 / 3), (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ 3) ^ j =
      Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ b * 2 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have h0 : ∑ j ∈ Finset.range (6 / 2),
      (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) ^ 2) ^ j = 0 := by
    apply geom_sum_eq_zero_of_pow_eq_one
    · intro h
      have := (hζ.pow_eq_one_iff_dvd 2).mp h
      omega
    · rw [← pow_mul, show 2 * (6 / 2) = 3 * 2 by norm_num, pow_mul, hζ.pow_eq_one, one_pow]
  rw [h0, hζ.pow_eq_one]
  norm_num

/-- The exact cover `0, 1, 2 (mod 3)`: `(i, j) ↦ aᵢ + 3 j` (`j < 9 / 3`) is a bijection onto
`[0, 9)`, so any sum over `[0, 9)` regroups by residue class. -/
example (f : ℕ → ℤ) :
    ∑ p ∈ Finset.univ.sigma (fun i : Fin 3 => Finset.range (9 / (![3, 3, 3] : Fin 3 → ℕ) i)),
      f ((![0, 1, 2] : Fin 3 → ℕ) p.1 + (![3, 3, 3] : Fin 3 → ℕ) p.1 * p.2) =
      ∑ x ∈ Finset.range 9, f x := by
  apply sum_range_eq_sum_sigma
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro x
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩
  · intro x i i' hi hi'
    fin_cases i <;> fin_cases i' <;> simp_all

/-- info: 'ErdosSwarm.Erdos947.erdos_947' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos947.erdos_947

/-- info: 'ErdosSwarm.Results.erdos_947' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_947

/-- info: 'ErdosSwarm.Erdos947.no_exact_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos947.no_exact_cover

/-- info: 'ErdosSwarm.Erdos947.sum_range_eq_sum_sigma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos947.sum_range_eq_sum_sigma

/-- info: 'ErdosSwarm.Erdos947.geom_sum_eq_zero_of_pow_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos947.geom_sum_eq_zero_of_pow_eq_one

/-- info: 'ErdosSwarm.Erdos947.mem_coset_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos947.mem_coset_iff
