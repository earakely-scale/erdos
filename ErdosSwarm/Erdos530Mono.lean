import ErdosSwarm.Erdos530Real

/-!
# Monotonicity of `ell` and the coefficient `2/(3√3)` along a sequence for Erdős Problem 530

The October 2026 sidon-palomar report proves the asymptotic bound for integer and real sets.
Dohyun Park gave an independent proof in November. Both repositories include Lean formalizations.
[October report, Theorem 1.1](https://github.com/xinjiegit/sidon-palomar/blob/HEAD/docs/research-report.tex#L73-L89) ·
[Park, Theorem 1](https://doi.org/10.5281/zenodo.24528338).
This file derives the bound along a subsequence using the prime-field grid.

* `ell_mono` : `ell` is monotone.
* `ell_ge_prime` : for every prime `p` and every `N`,
  `ell N ≥ (1/p) (N/2 - N(N-1)/(8 p (p-1)))` (Ruzsa's Sidon set of size `p - 1` in
  `ZMod (p(p-1))` plus the cyclic compression bound `exists_sidon_subset_of_cyclic`, pulled back
  from `ℤ` to `ℝ` by `exists_freiman_int`).
* `ell_ge_ruzsa` : along `N_p = ⌊4p(p-1)/3⌋`, `ell N_p ≥ (2/(3√3) - 1/p) √N_p`.
  (The optimum of `N/2 - N²/(8m)` against `√N` is at `m = 3N/4`, i.e. `N = 4m/3`.)
* `limsup_ell_div_sqrt_ge` : `limsup ell N / √N ≥ 2/(3√3)`.
-/

namespace ErdosSwarm.Erdos530Mono

open Finset Filter Erdos530FC ErdosSwarm.Erdos530Real

/-- Any lower bound for Sidon subsets of finite integer sets that depends only on the size
transfers to finite real sets. -/
theorem exists_sidon_subset_real_of_int (B : ℕ → ℝ)
    (h : ∀ A : Finset ℤ, ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧ B A.card ≤ T.card) (A : Finset ℝ) :
    ∃ T ⊆ A, IsSidon (T : Set ℝ) ∧ B A.card ≤ T.card := by
  classical
  obtain ⟨f, hinj, hf⟩ := exists_freiman_int A
  obtain ⟨T', hT'A, hT'S, hT'⟩ := h (A.image f)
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

/-- A real number `b ≤ N` that bounds the largest Sidon subset of every `N`-element real set
from below is a lower bound for `ell N`. -/
theorem le_ell_of_forall (N : ℕ) (b : ℝ) (hbN : b ≤ N)
    (h : ∀ A : Finset ℝ, A.card = N → ∃ T ⊆ A, IsSidon (T : Set ℝ) ∧ b ≤ T.card) :
    b ≤ ell N := by
  classical
  let k := ⌈b⌉₊
  have hkN : k ≤ N := Nat.ceil_le.mpr hbN
  have hk : UniformSidonSubsetSize N k := by
    intro A hA
    obtain ⟨T, hTA, hTS, hT⟩ := h A hA
    have hkT : k ≤ T.card := Nat.ceil_le.mpr hT
    obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hkT
    exact ⟨S, hST.trans hTA, isSidon_subset (by exact_mod_cast hST) hTS, hS⟩
  have hle : k ≤ ell N := by
    unfold ell
    exact Nat.le_findGreatest hkN hk
  exact (Nat.le_ceil b).trans (by exact_mod_cast hle)

theorem ell_le_self (N : ℕ) : ell N ≤ N := by
  classical
  unfold ell
  exact Nat.findGreatest_le N

/-- `ell N ≤ ell (N + 1)`. -/
theorem ell_le_succ (N : ℕ) : ell N ≤ ell (N + 1) := by
  classical
  have hP : UniformSidonSubsetSize (N + 1) (ell N) := by
    intro A hA
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨S, hS, hSS, hSc⟩ :=
      uniformSidonSubsetSize_ell N (A.erase a) (by rw [card_erase_of_mem ha, hA]; rfl)
    exact ⟨S, hS.trans (erase_subset a A), hSS, hSc⟩
  have h := ell_le_self N
  show ell N ≤ Nat.findGreatest (UniformSidonSubsetSize (N + 1)) (N + 1)
  exact Nat.le_findGreatest (by omega) hP

theorem ell_mono : Monotone ell := monotone_nat_of_le_succ ell_le_succ

private theorem exists_ruzsa_sidon' {p : ℕ} [Fact p.Prime] :
    ∃ S : Finset (ZMod (p * (p - 1))), S.card = p - 1 ∧
      IsSidon (S : Set (ZMod (p * (p - 1)))) := by
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
  have hprim : IsPrimitiveRoot u (p - 1) := hu ▸ IsPrimitiveRoot.orderOf u
  exact ⟨_, ErdosSwarm.Erdos530.ruzsa_sidon
    (hprim.map_of_injective (f := Units.coeHom (ZMod p)) Units.val_injective)⟩

/-- For every prime `p` and every `N`: `ell N ≥ (1/p) (N/2 - N(N-1)/(8 p (p-1)))`. -/
theorem ell_ge_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1)))) ≤ ell N := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.one_le
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hm : 0 < p * (p - 1) := Nat.mul_pos hp.pos hpos
  let : NeZero (p * (p - 1)) := ⟨hm.ne'⟩
  obtain ⟨S, hcard, hS⟩ := exists_ruzsa_sidon' (p := p)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hmR : ((p * (p - 1) : ℕ) : ℝ) = (p : ℝ) * (p - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
  have hdensity : (S.card : ℝ) / ((p * (p - 1) : ℕ) : ℝ) = 1 / (p : ℝ) := by
    rw [hcard, hmR, Nat.cast_sub hp1, Nat.cast_one]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  apply le_ell_of_forall
  · have hNN : 0 ≤ (N : ℝ) * (N - 1) := by
      rcases Nat.eq_zero_or_pos N with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    have hq : 0 ≤ (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1))) := by
      apply div_nonneg hNN; nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1p : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h1p0 : 0 < 1 / (p : ℝ) := by positivity
    rcases le_or_gt 0 ((N : ℝ) / 2 - (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1)))) with hX | hX
    · nlinarith
    · nlinarith
  · intro A hA
    have := exists_sidon_subset_real_of_int
      (fun n => (1 / (p : ℝ)) * ((n : ℝ) / 2 - (n : ℝ) * (n - 1) / (8 * ((p : ℝ) * (p - 1)))))
      (fun B => by
        obtain ⟨T, hTB, hTS, hT⟩ :=
          ErdosSwarm.Erdos530.exists_sidon_subset_of_cyclic (m := p * (p - 1)) B S hS
        refine ⟨T, hTB, hTS, ?_⟩
        rw [hdensity, hmR] at hT
        exact hT) A
    rw [hA] at this
    exact this

/-- Along `N_p = ⌊4p(p-1)/3⌋`: `ell N_p ≥ (2/(3√3) - 1/p) √N_p`. -/
theorem ell_ge_ruzsa {p : ℕ} (hp : p.Prime) :
    (2 / (3 * Real.sqrt 3) - 1 / (p : ℝ)) * Real.sqrt ((4 * (p * (p - 1)) / 3 : ℕ) : ℝ) ≤
      ell (4 * (p * (p - 1)) / 3) := by
  set N := 4 * (p * (p - 1)) / 3 with hNdef
  have hp1 : 1 ≤ p := hp.one_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hdm := Nat.div_add_mod (4 * (p * (p - 1))) 3
  have hmod := Nat.mod_lt (4 * (p * (p - 1))) (show 3 > 0 by norm_num)
  have hN1 : 3 * N ≤ 4 * (p * (p - 1)) := by omega
  have hN2 : 4 * (p * (p - 1)) < 3 * N + 3 := by omega
  have hcast : ((4 * (p * (p - 1)) : ℕ) : ℝ) = 4 * ((p : ℝ) * (p - 1)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1]; norm_num
  have hN1R : 3 * (N : ℝ) ≤ 4 * ((p : ℝ) * (p - 1)) := by
    rw [← hcast]; exact_mod_cast hN1
  have hN2R : 4 * ((p : ℝ) * (p - 1)) < 3 * (N : ℝ) + 3 := by
    rw [← hcast]; exact_mod_cast hN2
  have hb := ell_ge_prime hp N
  have hmpos : 0 < (p : ℝ) * (p - 1) := by nlinarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- the bound is at least `N / (3p)`
  have hstep : (N : ℝ) / (3 * p) ≤
      (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1)))) := by
    have hid : (1 / (p : ℝ)) * ((N : ℝ) / 2 - (N : ℝ) * (N - 1) / (8 * ((p : ℝ) * (p - 1)))) -
        (N : ℝ) / (3 * p) = (N : ℝ) * (4 * ((p : ℝ) * (p - 1)) - 3 * (N - 1)) /
          (24 * (p : ℝ) * ((p : ℝ) * (p - 1))) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    have : 0 ≤ (N : ℝ) * (4 * ((p : ℝ) * (p - 1)) - 3 * (N - 1)) /
        (24 * (p : ℝ) * ((p : ℝ) * (p - 1))) := by
      apply div_nonneg (mul_nonneg hN0 (by linarith)) (by positivity)
    linarith
  set s := Real.sqrt (N : ℝ) with hs
  set t := Real.sqrt 3 with ht
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = N := Real.sq_sqrt hN0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have htt : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht17 : 1.7 ≤ t := by nlinarith
  have hcoef : 2 / (3 * t) = 2 * t / 9 := by
    have : t ≠ 0 := by linarith
    field_simp
    nlinarith
  have h3s : 2 * t * p - 9 ≤ 3 * s := by
    rcases le_or_gt (2 * t * p - 9) 0 with h | h
    · linarith
    · have hsq : (2 * t * p - 9) ^ 2 ≤ (3 * s) ^ 2 := by
        have : (2 * t * p - 9) ^ 2 = 4 * 3 * (p : ℝ) ^ 2 - 36 * t * p + 81 := by
          rw [← htt]; ring
        rw [this, mul_pow, hss]
        nlinarith
      nlinarith
  have hfinal : (2 / (3 * t) - 1 / (p : ℝ)) * s ≤ (N : ℝ) / (3 * p) := by
    rw [hcoef, ← hss]
    have hid : s ^ 2 / (3 * p) - (2 * t / 9 - 1 / (p : ℝ)) * s =
        s * (3 * s - (2 * t * p - 9)) / (9 * p) := by
      field_simp
      ring
    have : 0 ≤ s * (3 * s - (2 * t * p - 9)) / (9 * p) :=
      div_nonneg (mul_nonneg hs0 (by linarith)) (by positivity)
    linarith
  exact hfinal.trans (hstep.trans hb)

/-- `ell N / √N` is frequently above `2/(3√3) - ε`. -/
theorem frequently_ell_ge (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ N : ℕ in atTop, (2 / (3 * Real.sqrt 3) - ε) * Real.sqrt (N : ℝ) ≤ (ell N : ℝ) := by
  rw [Nat.frequently_atTop_iff_infinite]
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨p, hpM, hp⟩ := Nat.exists_infinite_primes (M + ⌈1 / ε⌉₊ + 3)
  refine ⟨4 * (p * (p - 1)) / 3, ?_, ?_⟩
  · show (2 / (3 * Real.sqrt 3) - ε) * Real.sqrt ((4 * (p * (p - 1)) / 3 : ℕ) : ℝ) ≤
      ell (4 * (p * (p - 1)) / 3)
    refine le_trans ?_ (ell_ge_ruzsa hp)
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h1 : 1 / ε ≤ (p : ℝ) := by
      have := Nat.le_ceil (1 / ε)
      have h2 : (⌈1 / ε⌉₊ : ℝ) ≤ p := by exact_mod_cast (show ⌈1 / ε⌉₊ ≤ p by omega)
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have : 1 / (p : ℝ) ≤ ε := by
      rw [div_le_iff₀ hp0]
      rw [div_le_iff₀ hε] at h1
      linarith
    linarith
  · have h2 : 2 ≤ p - 1 := by omega
    have : p * 2 ≤ p * (p - 1) := Nat.mul_le_mul_left p h2
    show M < 4 * (p * (p - 1)) / 3
    omega

/-- `limsup_{N → ∞} ell N / √N ≥ 2/(3√3)`. -/
theorem limsup_ell_div_sqrt_ge :
    2 / (3 * Real.sqrt 3) ≤ limsup (fun N : ℕ => (ell N : ℝ) / Real.sqrt N) atTop := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ => (ell N : ℝ) / Real.sqrt N) := by
    refine ⟨3, ?_⟩
    rw [eventually_map, eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hs1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hNR
    have hle := ell_le N hN
    have hq : (N : ℝ) ^ (4⁻¹ : ℝ) ≤ Real.sqrt N := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num)
    show (ell N : ℝ) / Real.sqrt N ≤ 3
    rw [div_le_iff₀ (by linarith)]
    linarith
  apply le_of_forall_sub_le
  intro ε hε
  apply le_limsup_of_frequently_le _ hbdd
  apply ((frequently_ell_ge ε hε).and_eventually (eventually_ge_atTop 1)).mono
  rintro N ⟨hN, h⟩
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast h)
  rw [le_div_iff₀ hs]
  exact hN

end ErdosSwarm.Erdos530Mono
