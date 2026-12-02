import ErdosSwarm.Erdos530
import ErdosSwarm.Erdos30Turan

/-!
# Erdős Problem 530, part i, for real sets: `ℓ(N) = Θ(√N)`

Formal Conjectures PR #8984 states `erdos_530.parts.i` for the function `ell` below. The
definitions in `Erdos530FC` are local copies of that PR's definitions, verbatim, so that the
statement can switch to `type_of%` once the PR merges.

* Lower bound: a finite set `A ⊂ ℝ` admits an injective map `f : ℝ → ℤ` that preserves every
  additive relation `a + b = c + d` inside `A` (a ℚ-linear functional `ℝ → ℚ` that is nonzero on
  the finitely many nonzero differences of `A`, scaled by a common denominator). Sidon subsets of
  `f '' A` pull back, so `exists_sidon_subset_sqrt` (for integer sets) gives
  `ell N ≥ (7/32) (√N - 1)`.
* Upper bound: `{1, …, N} ⊂ ℝ` has no Sidon subset larger than `√N + N^{1/4} + 1`
  (`ErdosSwarm.Erdos30.card_le_sqrt_add_quarter_of_pos`).
-/

namespace Erdos530FC

/-- Verbatim copy of the definition in Formal Conjectures PR #8984. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop := ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- Verbatim copy of the definition in Formal Conjectures PR #8984. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop := ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- Verbatim copy of the definition in Formal Conjectures PR #8984. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

end Erdos530FC

namespace ErdosSwarm.Erdos530Real

open Finset Erdos530FC

/-- A ℚ-linear functional on `ℝ` that vanishes at no point of a finite set avoiding `0`. -/
theorem exists_functional_ne_zero (D : Finset ℝ) (hD : (0 : ℝ) ∉ D) :
    ∃ φ : ℝ →ₗ[ℚ] ℚ, ∀ v ∈ D, φ v ≠ 0 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert v D hvD ih =>
    obtain ⟨φ, hφ⟩ := ih (fun h => hD (mem_insert_of_mem h))
    have hv : v ≠ 0 := fun h => hD (h ▸ mem_insert_self v D)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero ℚ hv
    let B : Finset ℚ := (insert v D).image fun w => -φ w / ψ w
    obtain ⟨x, ⟨t, rfl⟩, htB⟩ :=
      (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).exists_notMem_finset B
    refine ⟨φ + (t : ℚ) • ψ, fun w hw => ?_⟩
    intro hzero
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
    by_cases hψw : ψ w = 0
    · rw [hψw, mul_zero, add_zero] at hzero
      rcases mem_insert.mp hw with rfl | hwD
      · exact hψ hψw
      · exact hφ w hwD hzero
    · apply htB
      refine mem_image.mpr ⟨w, hw, ?_⟩
      field_simp
      linarith

private theorem exists_int_mul_eq (A : Finset ℝ) (φ : ℝ →ₗ[ℚ] ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ A, ∃ z : ℤ, (N : ℚ) * φ a = z := by
  refine ⟨∏ a ∈ A, (φ a).den, Finset.prod_pos fun a _ => (φ a).den_pos, fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun a => (φ a).den) ha
  refine ⟨k * (φ a).num, ?_⟩
  rw [hk]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

/-- Every finite set of reals has an injective map into `ℤ` preserving its additive
relations `a + b = c + d`. -/
theorem exists_freiman_int (A : Finset ℝ) :
    ∃ f : ℝ → ℤ, Set.InjOn f A ∧
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → f a + f b = f c + f d := by
  classical
  let D : Finset ℝ := ((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => p.1 - p.2
  have hD : (0 : ℝ) ∉ D := by
    intro h
    obtain ⟨p, hp, hp0⟩ := mem_image.mp h
    exact (mem_filter.mp hp).2 (sub_eq_zero.mp hp0)
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero D hD
  obtain ⟨N, hN, hint⟩ := exists_int_mul_eq A φ
  refine ⟨fun x => ⌊(N : ℚ) * φ x⌋, ?_⟩
  have key : ∀ a ∈ A, ((⌊(N : ℚ) * φ a⌋ : ℤ) : ℚ) = (N : ℚ) * φ a := by
    intro a ha
    obtain ⟨z, hz⟩ := hint a ha
    rw [hz, Int.floor_intCast]
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun a ha b hb hab => ?_, fun a ha b hb c hc d hd h => ?_⟩
  · by_contra hne
    have hmem : a - b ∈ D :=
      mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩
    apply hφ _ hmem
    have h1 := key a ha
    have h2 := key b hb
    simp only at hab
    rw [hab] at h1
    rw [map_sub]
    have : (N : ℚ) * φ a = (N : ℚ) * φ b := h1.symm.trans h2
    have := mul_left_cancel₀ hNq this
    rw [this, sub_self]
  · have hφe : φ a + φ b = φ c + φ d := by rw [← map_add, ← map_add, h]
    have : ((⌊(N : ℚ) * φ a⌋ + ⌊(N : ℚ) * φ b⌋ : ℤ) : ℚ) =
        ((⌊(N : ℚ) * φ c⌋ + ⌊(N : ℚ) * φ d⌋ : ℤ) : ℚ) := by
      push_cast
      rw [key a ha, key b hb, key c hc, key d hd, ← mul_add, ← mul_add, hφe]
    exact_mod_cast this

/-- Every finite set of reals has a Sidon subset of size at least `(7/32) (√|A| - 1)`. -/
theorem exists_sidon_subset_sqrt_real (A : Finset ℝ) :
    ∃ T ⊆ A, IsSidon (T : Set ℝ) ∧
      (7 / 32 : ℝ) * Real.sqrt A.card - 7 / 32 ≤ T.card := by
  classical
  obtain ⟨f, hinj, hf⟩ := exists_freiman_int A
  obtain ⟨T', hT'A, hT'S, hT'⟩ := ErdosSwarm.Erdos530.exists_sidon_subset_sqrt (A.image f)
  have hcardA : (A.image f).card = A.card := card_image_of_injOn hinj
  let T := A.filter fun a => f a ∈ T'
  have hTimage : T.image f = T' := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ha).2
    · intro hz
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (hT'A hz)
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hz⟩, rfl⟩
  have hTA : T ⊆ A := filter_subset _ _
  have hcardT : T.card = T'.card := by
    rw [← hTimage, card_image_of_injOn (hinj.mono (by simpa using hTA))]
  refine ⟨T, hTA, ?_, ?_⟩
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
    have mi₁ := mem_filter.mp hi₁
    have mj₁ := mem_filter.mp hj₁
    have mi₂ := mem_filter.mp hi₂
    have mj₂ := mem_filter.mp hj₂
    have hz := hf i₁ mi₁.1 i₂ mi₂.1 j₁ mj₁.1 j₂ mj₂.1 h
    rcases hT'S (f i₁) mi₁.2 (f j₁) mj₁.2 (f i₂) mi₂.2 (f j₂) mj₂.2 hz with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hinj mi₁.1 mj₁.1 h1, hinj mi₂.1 mj₂.1 h2⟩
    · exact Or.inr ⟨hinj mi₁.1 mj₂.1 h1, hinj mi₂.1 mj₁.1 h2⟩
  · rw [hcardT]
    rw [hcardA] at hT'
    exact hT'

theorem isSidon_subset {S T : Set ℝ} (h : S ⊆ T) (hT : IsSidon T) : IsSidon S :=
  fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ => hT i₁ (h hi₁) j₁ (h hj₁) i₂ (h hi₂) j₂ (h hj₂)

/-- The predicate behind `ell` holds at `0`. -/
theorem uniformSidonSubsetSize_zero (N : ℕ) : UniformSidonSubsetSize N 0 :=
  fun _ _ => ⟨∅, empty_subset _, by simp [IsSidon], rfl⟩

theorem uniformSidonSubsetSize_ell (N : ℕ) : UniformSidonSubsetSize N (ell N) := by
  classical
  unfold ell
  exact Nat.findGreatest_spec (Nat.zero_le N) (uniformSidonSubsetSize_zero N)

/-- Explicit lower bound: `ell N ≥ (7/32) (√N - 1)`. -/
theorem ell_ge (N : ℕ) : (7 / 32 : ℝ) * (Real.sqrt N - 1) ≤ ell N := by
  classical
  set b : ℝ := (7 / 32 : ℝ) * (Real.sqrt N - 1) with hb
  let k := ⌈b⌉₊
  have hbN : b ≤ N := by
    have h1 : Real.sqrt N ≤ N + 1 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ)]
    rw [hb]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hkN : k ≤ N := Nat.ceil_le.mpr hbN
  have hk : UniformSidonSubsetSize N k := by
    intro A hA
    obtain ⟨T, hTA, hTS, hT⟩ := exists_sidon_subset_sqrt_real A
    have hkT : k ≤ T.card := by
      apply Nat.ceil_le.mpr
      rw [hA] at hT
      linarith
    obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hkT
    exact ⟨S, hST.trans hTA, isSidon_subset (by exact_mod_cast hST) hTS, hS⟩
  have hle : k ≤ ell N := by
    unfold ell
    exact Nat.le_findGreatest hkN hk
  exact (Nat.le_ceil b).trans (by exact_mod_cast hle)

/-- Explicit upper bound: `ell N ≤ √N + N^{1/4} + 1` for `N ≥ 1`. -/
theorem ell_le (N : ℕ) (hN : 1 ≤ N) :
    (ell N : ℝ) ≤ Real.sqrt N + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  classical
  let I : Finset ℕ := Finset.Icc 1 N
  let A : Finset ℝ := I.image (Nat.cast : ℕ → ℝ)
  have hcast : Function.Injective (Nat.cast : ℕ → ℝ) := Nat.cast_injective
  have hA : A.card = N := by
    rw [card_image_of_injective _ hcast]
    simp [I]
  obtain ⟨S, hSA, hSS, hS⟩ := uniformSidonSubsetSize_ell N A hA
  let S' : Finset ℕ := I.filter fun n => (n : ℝ) ∈ S
  have hS'img : S'.image (Nat.cast : ℕ → ℝ) = S := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hn).2
    · intro hx
      obtain ⟨n, hn, rfl⟩ := mem_image.mp (hSA hx)
      exact mem_image.mpr ⟨n, mem_filter.mpr ⟨hn, hx⟩, rfl⟩
  have hcard : S'.card = S.card := by
    rw [← hS'img, card_image_of_injective _ hcast]
  have hS'S : IsSidon (S' : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
    have m := fun (n : ℕ) (hn : n ∈ (S' : Set ℕ)) => (mem_filter.mp hn).2
    have hR : (i₁ : ℝ) + i₂ = j₁ + j₂ := by exact_mod_cast h
    rcases hSS _ (m i₁ hi₁) _ (m j₁ hj₁) _ (m i₂ hi₂) _ (m j₂ hj₂) hR with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have := ErdosSwarm.Erdos30.card_le_sqrt_add_quarter_of_pos hN
    (filter_subset _ _ : S' ⊆ I) hS'S
  rw [hcard, hS] at this
  exact this

/-- `erdos_530.parts.i` of Formal Conjectures PR #8984, for the verbatim local copy of `ell`. -/
theorem erdos_530_parts_i :
    (fun N ↦ (ell N : ℝ)) =Θ[Filter.atTop] (fun N ↦ Real.sqrt N) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound 3 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr hN'
    have hq : (N : ℝ) ^ (4⁻¹ : ℝ) ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hN' (by norm_num)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith [ell_le N hN]
  · refine Asymptotics.IsBigO.of_bound (64 / 7) ?_
    filter_upwards [Filter.eventually_ge_atTop 4] with N hN
    have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hs : 2 ≤ Real.sqrt N := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hN'
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith [ell_ge N]

end ErdosSwarm.Erdos530Real
