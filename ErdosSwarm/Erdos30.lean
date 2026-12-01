import FormalConjectures.ErdosProblems.«30»
import ErdosSwarm.Erdos329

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

end ErdosSwarm.Erdos30
