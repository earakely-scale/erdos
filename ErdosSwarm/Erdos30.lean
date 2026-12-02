import FormalConjectures.ErdosProblems.«30»
import ErdosSwarm.Erdos329
import ErdosSwarm.Erdos30Energy
import ErdosSwarm.Sidon

/-!
# Erdős Problem 30: bounds about `h N`, the largest Sidon subset size of `[1, N]`
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

theorem card_le_h {F : Finset ℕ} {N : ℕ} (hS : IsSidon (F : Set ℕ)) (hF : F ⊆ Finset.Icc 1 N) :
    F.card ≤ h N := by
  classical
  unfold _root_.Erdos30.h Finset.maxSidonSubsetCard
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF, hS⟩)

theorem exists_eq_h (N : ℕ) : ∃ F ⊆ Finset.Icc 1 N, IsSidon (F : Set ℕ) ∧ F.card = h N := by
  classical
  unfold _root_.Erdos30.h Finset.maxSidonSubsetCard
  have hne : ((Finset.Icc 1 N).powerset.filter fun B : Finset ℕ => IsSidon (B : Set ℕ)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsSidon]⟩⟩
  obtain ⟨F, hF, hc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hF
  exact ⟨F, Finset.mem_powerset.mp h1, h2, hc.symm⟩

theorem h_mono : Monotone h := by
  intro M N hMN
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h M
  rw [← hc]
  exact card_le_h hS (hF.trans (Finset.Icc_subset_Icc_right hMN))

/-- Splitting an interval into two consecutive intervals of lengths `N` and `M`
gives subadditivity of the maximum Sidon subset size. -/
theorem h_add_le (N M : ℕ) : h (N + M) ≤ h N + h M := by
  obtain ⟨F, hF, hS, hcard⟩ := exists_eq_h (N + M)
  have hleft : (F.filter (· ≤ N)).card ≤ h N := by
    refine card_le_h (Set.IsSidon.subset hS (Finset.filter_subset _ _)) ?_
    intro x hx
    obtain ⟨hxF, hxN⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hF hxF)).1, hxN⟩
  let B := (Finset.Icc 1 M).filter fun x => N + x ∈ F
  have hright : B.card ≤ h M := by
    refine card_le_h ?_ (Finset.filter_subset _ _)
    have mem_add {x : ℕ} (hx : x ∈ B) : N + x ∈ F := (Finset.mem_filter.mp hx).2
    intro a ha b hb c hc d hd hsum
    simpa only [add_right_inj] using
      hS _ (mem_add ha) _ (mem_add hb) _ (mem_add hc) _ (mem_add hd) (by omega)
  have hmap : B.map (addLeftEmbedding N) = F.filter (fun x => ¬ x ≤ N) := by
    calc
      _ = ((Finset.Icc 1 M).map (addLeftEmbedding N)).filter (· ∈ F) :=
        Finset.filter_map.symm
      _ = _ := by
        rw [Finset.map_add_left_Icc]
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc, not_le]
        exact ⟨fun ⟨⟨hx, _⟩, hxF⟩ => ⟨hxF, hx⟩,
          fun ⟨hxF, hx⟩ => ⟨⟨hx, (Finset.mem_Icc.mp (hF hxF)).2⟩, hxF⟩⟩
  rw [← hcard, ← Finset.card_filter_add_card_filter_not (· ≤ N), ← hmap, Finset.card_map]
  exact Nat.add_le_add hleft hright

theorem h_zero : h 0 = 0 := by
  obtain ⟨F, hF, _, hc⟩ := exists_eq_h 0
  apply Nat.eq_zero_of_le_zero
  rw [← hc]
  simpa using Finset.card_le_card hF

/-- The whole interval `{1, 2}` is Sidon, so its maximum Sidon subset has size two. -/
theorem h_two : h 2 = 2 := by
  apply le_antisymm
  · obtain ⟨F, hF, _, hc⟩ := exists_eq_h 2
    rw [← hc]
    simpa using Finset.card_le_card hF
  · have hS : IsSidon (({1, 2} : Finset ℕ) : Set ℕ) := by
      intro a ha b hb c hc d hd hsum
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb hc hd
      omega
    have hF : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 2 := by decide
    simpa using card_le_h hS hF

theorem h_one : h 1 = 1 := by
  apply le_antisymm
  · obtain ⟨F, hF, _, hc⟩ := exists_eq_h 1
    rw [← hc]
    simpa using Finset.card_le_card hF
  · have hS : IsSidon (({1} : Finset ℕ) : Set ℕ) := by simp [IsSidon]
    have hF : ({1} : Finset ℕ) ⊆ Finset.Icc 1 1 := by simp
    simpa using card_le_h hS hF

/-- Enlarging the interval by one point raises `h` by at most one. -/
theorem h_succ_le (N : ℕ) : h (N + 1) ≤ h N + 1 := by
  simpa only [h_one] using h_add_le N 1

/-- A Sidon subset of `[1, N]` has at most `N` elements. -/
theorem h_le_self (N : ℕ) : h N ≤ N := by
  obtain ⟨F, hF, _, hcard⟩ := exists_eq_h N
  simpa only [hcard] using card_le_of_subset_Icc_one hF

/-- Extending `[1, N]` to `[1, M]` raises the maximum Sidon subset size by at most `M - N`. -/
theorem h_le_h_add_sub {N M : ℕ} (hNM : N ≤ M) : h M ≤ h N + (M - N) := by
  calc
    h M = h (N + (M - N)) := by rw [add_tsub_cancel_of_le hNM]
    _ ≤ h N + h (M - N) := h_add_le N (M - N)
    _ ≤ h N + (M - N) := Nat.add_le_add_left (h_le_self (M - N)) (h N)

/-- For positive `N`, the largest Sidon subset of `[1, N]` has at least one element. -/
theorem one_le_h (N : ℕ) (hN : 1 ≤ N) : 1 ≤ h N := by
  simpa only [h_one] using h_mono hN

/-- The collision `1 + 3 = 2 + 2` prevents all three points from lying in a Sidon set. -/
theorem h_three : h 3 = 2 := by
  apply le_antisymm
  · by_contra! hlarge
    obtain ⟨F, hF, hS, hc⟩ := exists_eq_h 3
    have hfull : F = Finset.Icc 1 3 :=
      Finset.eq_of_subset_of_card_le hF (by rw [Nat.card_Icc, hc]; exact hlarge)
    subst F
    have hcollision := hS 1 (by decide) 2 (by decide) 3 (by decide) 2 (by decide) rfl
    norm_num at hcollision
  · simpa only [h_two] using h_mono (show 2 ≤ 3 by decide)

/-- The Sidon set `{1, 2, 4}` attains the one-point extension bound at four. -/
theorem h_four : h 4 = 3 := by
  apply le_antisymm
  · simpa only [h_three] using h_succ_le 3
  · have hS : IsSidon (({1, 2, 4} : Finset ℕ) : Set ℕ) := by
      simp only [IsSidon, Finset.mem_coe]
      decide
    have hF : ({1, 2, 4} : Finset ℕ) ⊆ Finset.Icc 1 4 := by decide
    simpa using card_le_h hS hF

/-- The Sidon set `{1, 2, 5, 7}` gives a four-element witness in `[1, 7]`. -/
theorem four_le_h_seven : 4 ≤ h 7 := by
  change ({1, 2, 5, 7} : Finset ℕ).card ≤ h 7
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide
  · decide

/-- The Sidon set `{1, 2, 5, 10, 12}` gives a five-element witness in `[1, 12]`. -/
theorem five_le_h_twelve : 5 ≤ h 12 := by
  change ({1, 2, 5, 10, 12} : Finset ℕ).card ≤ h 12
  apply card_le_h
  · simp only [IsSidon, Finset.mem_coe]
    decide
  · decide

/-- The Sidon triple in `[1, 4]` stays maximal in size in `[1, 5]`,
where every four-element subset has a repeated pair sum. -/
theorem h_five : h 5 = 3 := by
  apply le_antisymm
  · by_contra! hlarge
    obtain ⟨F, hF, hS, hcard⟩ := exists_eq_h 5
    obtain ⟨G, hGF, hGcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ F.card by omega)
    have hcollision : ∀ G ∈ (Finset.Icc 1 5 : Finset ℕ).powersetCard 4,
        ¬ IsSidon (G : Set ℕ) := by
      simp only [IsSidon, Finset.mem_coe]
      decide
    exact hcollision G (Finset.mem_powersetCard.mpr ⟨hGF.trans hF, hGcard⟩)
      (Set.IsSidon.subset hS hGF)
  · simpa only [h_four] using h_mono (show 4 ≤ 5 by decide)

theorem h_le_two_sqrt (N : ℕ) : (h N : ℝ) ≤ 2 * Real.sqrt N := by
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h N
  have hsq := ErdosSwarm.Erdos329.sidon_card_sq hS (fun x hx => hF hx)
  rw [← hc]
  have hk : (F.card : ℝ) * F.card ≤ 4 * N := by exact_mod_cast (by omega : F.card * F.card ≤ 4 * N)
  have hs := Real.sq_sqrt (Nat.cast_nonneg N : (0:ℝ) ≤ N)
  have hs0 := Real.sqrt_nonneg (N : ℝ)
  have hk0 : (0:ℝ) ≤ F.card := Nat.cast_nonneg _
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- Every Sidon subset of `[1, N]` has at most `2 * Nat.sqrt N + 1` elements. -/
theorem h_le_two_mul_nat_sqrt_add_one (N : ℕ) : h N ≤ 2 * Nat.sqrt N + 1 := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.cast_lt (α := ℝ)).mp
  push_cast
  linarith [h_le_two_sqrt N, Real.real_sqrt_lt_nat_sqrt_succ (a := N)]

open ErdosSwarm.Erdos329 in
/-- The Erdős–Turán set `{2pk + (k² mod p) : k < p}` is Sidon for an odd prime `p`.
The arithmetic lemma `et_sidon` recovers the sum of the indices by division by `2 * p`
and uses the sum of their squares modulo `p` to recover the unordered pair. -/
theorem isSidon_erdosTuran (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSidon (((Finset.range p).image fun k => 2 * p * k + k ^ 2 % p : Finset ℕ) : Set ℕ) := by
  intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx₁ hy₁ hx₂ hy₂
  obtain ⟨a, ha, rfl⟩ := hx₁
  obtain ⟨c, hc, rfl⟩ := hy₁
  obtain ⟨b, hb, rfl⟩ := hx₂
  obtain ⟨d, hd, rfl⟩ := hy₂
  rcases et_sidon hp hp2 ha hb hc hd hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

open ErdosSwarm.Erdos329 in
/-- `h (2p²) ≥ p` for an odd prime `p`.
The Erdős–Turán construction has `p` distinct elements below `2p²`.
Translating each element by one preserves the Sidon property and places the set in `[1, 2p²]`. -/
theorem le_h_two_mul_sq (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : p ≤ h (2 * p ^ 2) := by
  classical
  have hp0 : 0 < p := hp.pos
  set S : Finset ℕ := (Finset.range p).image fun k => 2 * p * k + k ^ 2 % p with hS
  have hinj : Function.Injective (fun k => 2 * p * k + k ^ 2 % p) := (et_strictMono hp0).injective
  have hcard : S.card = p := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_range]
  set T : Finset ℕ := S.image (· + 1) with hT
  have hTcard : T.card = p := by
    rw [hT, Finset.card_image_of_injective _ (add_left_injective 1), hcard]
  have hTsub : T ⊆ Finset.Icc 1 (2 * p ^ 2) := by
    intro x hx
    simp only [hT, hS, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨y, ⟨k, hk, rfl⟩, rfl⟩ := hx
    have := et_lt hp0 hk
    unfold et at this
    simp only [Finset.mem_Icc]
    constructor
    · omega
    · have e : 2 * p ^ 2 = 2 * p * p := by ring
      omega
  have hTS : IsSidon (T : Set ℕ) := by
    have hs := isSidon_erdosTuran p hp hp2
    intro x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ hsum
    simp only [hT, Finset.coe_image, Set.mem_image] at hx₁ hy₁ hx₂ hy₂
    obtain ⟨a, ha, rfl⟩ := hx₁
    obtain ⟨c, hc, rfl⟩ := hy₁
    obtain ⟨b, hb, rfl⟩ := hx₂
    obtain ⟨d, hd, rfl⟩ := hy₂
    rcases hs a ha c hc b hb d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩
  calc p = T.card := hTcard.symm
    _ ≤ h (2 * p ^ 2) := card_le_h hTS hTsub

/-- `h N > ⌊√(N/8)⌋` for every `N ≥ 32`. -/
theorem sqrt_div_eight_lt_h (N : ℕ) (hN : 32 ≤ N) : Nat.sqrt (N / 8) < h N := by
  set n := Nat.sqrt (N / 8) with hn
  have hn2 : 2 ≤ n := by
    rw [hn, Nat.le_sqrt]; omega
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hp2 : p ≠ 2 := by omega
  have hsq : n * n ≤ N / 8 := Nat.sqrt_le (N / 8)
  have h8 : 8 * (N / 8) ≤ N := Nat.mul_div_le N 8
  have hpp : p * p ≤ 4 * (n * n) := by nlinarith
  have hle : 2 * p ^ 2 ≤ N := by rw [sq]; omega
  calc n < p := hnp
    _ ≤ h (2 * p ^ 2) := le_h_two_mul_sq p hp hp2
    _ ≤ h N := h_mono hle

/-- The largest Sidon subset has size at least a positive constant times `√N`
for all sufficiently large `N`. -/
theorem h_ge_sqrt : ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop, c * Real.sqrt N ≤ h N := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (32 : ℕ)] with N hN
  have hfloor := sqrt_div_eight_lt_h N hN
  have hsq : N / 8 < h N ^ 2 :=
    (Nat.lt_succ_sqrt' (N / 8)).trans_le (Nat.pow_le_pow_left hfloor 2)
  have hNlt : N < 8 * h N ^ 2 := by omega
  have hreal : (N : ℝ) < 8 * (h N : ℝ) ^ 2 := by exact_mod_cast hNlt
  have hroot : Real.sqrt N ≤ 4 * (h N : ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [sq_nonneg (h N : ℝ)]
  linarith

/-- Erdős–Turán window inequality: for a Sidon `A ⊆ [1, N]` and `u ≥ 1`,
`|A|² u ≤ (N + u - 1)(|A| + u - 1)`. -/
theorem window_bound {A : Finset ℕ} {N u : ℕ} (hS : IsSidon (A : Set ℕ))
    (hA : A ⊆ Finset.Icc 1 N) (hu : 1 ≤ u) :
    A.card ^ 2 * u ≤ (N + u - 1) * (A.card + u - 1) := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  set M := A.sup id with hM
  have hMN : M ≤ N := Finset.sup_le fun a ha => (Finset.mem_Icc.mp (hA ha)).2
  have hM1 : 1 ≤ M := by
    obtain ⟨a, ha⟩ := hne
    exact le_trans (Finset.mem_Icc.mp (hA ha)).1 (Finset.le_sup (f := id) ha)
  set c : ℤ → ℤ := fun x => ((A.filter fun a : ℕ => x < a ∧ (a : ℤ) ≤ x + u).card : ℤ) with hc
  set W := Finset.Icc (-(u : ℤ)) (M : ℤ) with hW
  set S := Finset.Icc (1 - (u : ℤ)) ((M : ℤ) - 1) with hSdef
  have hSW : S ⊆ W := by
    intro x hx; simp only [hSdef, hW, Finset.mem_Icc] at hx ⊢; omega
  have hzero : ∀ x ∈ W, x ∉ S → c x = 0 := by
    intro x hx hxS
    simp only [hSdef, hW, Finset.mem_Icc] at hx hxS
    simp only [hc, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    have h1 := (Finset.mem_Icc.mp (hA ha)).1
    have h2 : a ≤ M := Finset.le_sup (f := id) ha
    omega
  have hsum : ∑ x ∈ S, c x = A.card * u := by
    rw [Finset.sum_subset hSW hzero]; exact sum_window_card A u
  have hen : ∑ x ∈ S, c x ^ 2 ≤ A.card * u + u * (u - 1) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hSW (fun _ _ _ => sq_nonneg _)) ?_
    exact window_energy_le A hS u hu
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := c)
  rw [hsum, hSdef, Int.card_Icc] at hcs
  have hcard : (((M : ℤ) - 1 + 1 - (1 - (u : ℤ))).toNat : ℤ) = M + u - 1 := by omega
  rw [hcard] at hcs
  have hk : (0:ℤ) ≤ A.card := by positivity
  have hmul : ((M:ℤ) + u - 1) * (∑ x ∈ S, c x ^ 2) ≤ ((N:ℤ) + u - 1) * (A.card * u + u * (u - 1)) := by
    have h1 : (0:ℤ) ≤ (M:ℤ) + u - 1 := by omega
    have h2 : (0:ℤ) ≤ A.card * u + u * (u - 1) := by
      have : (1:ℤ) ≤ u := by exact_mod_cast hu
      nlinarith
    calc _ ≤ ((M:ℤ) + u - 1) * (A.card * u + u * (u - 1)) := mul_le_mul_of_nonneg_left hen h1
      _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) h2
  have key : ((A.card : ℤ) ^ 2 * u) * u ≤ (((N:ℤ) + u - 1) * (A.card + u - 1)) * u := by
    nlinarith
  have hu0 : (0:ℤ) < u := by exact_mod_cast hu
  have := le_of_mul_le_mul_right key hu0
  have e1 : ((N + u - 1 : ℕ) : ℤ) = N + u - 1 := by omega
  have e2 : ((A.card + u - 1 : ℕ) : ℤ) = A.card + u - 1 := by omega
  zify [e1, e2]
  · exact this

end ErdosSwarm.Erdos30
