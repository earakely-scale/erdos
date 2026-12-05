import ErdosSwarm.Erdos30FactorialPrimeInterval
import ErdosSwarm.Erdos530LevelSpan
import ErdosSwarm.Erdos530SymbolSpace
import ErdosSwarm.Erdos530TripleSpan

/-!
# Uniform Sidon bounds for eight-digit boxes and their squared-norm levels

Sections 2–3 of `experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`.
The finite triple-span estimate retains the endpoint coefficient at finite
cardinality. The prime interval from Erdős #30 supplies a threshold depending
only on the cardinality of the input.
-/

namespace ErdosSwarm.Erdos530BoxOccupancy

open Filter Finset

/-- The coefficient in (5) for a triple-span cap `M` and prime ratio `x = p / √n`. -/
noncomputable def spanCoefficient (M x : ℝ) : ℝ :=
  (M * x ^ 2 + 1 - M / 2) / (x * (M * x ^ 2 + 1))

/-- Dropping the finite-cardinality corrections from (1) gives a lower bound
when `M z ≥ 2n`, where `z = p²`. -/
private theorem finite_correction {n z M : ℝ} (hn : 3 ≤ n) (hz : 0 < z)
    (hM : 2 * n ≤ M * z) :
    n - M * n ^ 2 / (2 * (M * z + n)) ≤
      n - n * (n - 1) / 2 / z + n * (n - 1) / 2 * (n - 2) / (z * (M * z + n - 3)) := by
  have hden : 0 < M * z + n - 3 := by linarith
  have hnpos : 0 < n := by linarith
  have hMpos : 0 < M := pos_of_mul_pos_left (by linarith : 0 < M * z) hz.le
  calc
    _ ≤ n - n * (n - 1) / 2 / z + n * (n - 1) / 2 * (n - 2) / (z * (M * z + n)) := by
      apply sub_nonneg.mp
      have hid : n - n * (n - 1) / 2 / z + n * (n - 1) / 2 * (n - 2) / (z * (M * z + n))
          - (n - M * n ^ 2 / (2 * (M * z + n))) =
          n * (M * z - 2 * n + 2) / (2 * z * (M * z + n)) := by
        field_simp
        ring
      rw [hid]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    _ ≤ _ := by
      apply add_le_add_right
      have hnum : 0 ≤ n * (n - 1) / 2 * (n - 2) :=
        mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (by linarith)
      apply div_le_div_of_nonneg_left hnum (mul_pos hz hden)
      exact mul_le_mul_of_nonneg_left (by linarith) hz.le

/-- The finite inequality (1) implies (5) with its exact coefficient for every
`n ≥ 3` and `M x² ≥ 2`. -/
theorem spanCoefficient_mul_sqrt_le_of_finite_bound {n : ℕ} (hn : 3 ≤ n) {M p x s : ℝ}
    (hx : 0 < x) (hpx : p = x * Real.sqrt n) (hM : 2 ≤ M * x ^ 2)
    (hbound : (n : ℝ) - (n.choose 2 : ℝ) / p ^ 2 +
        3 * (n.choose 3 : ℝ) / (p ^ 4 * (M + ((n : ℝ) - 3) / p ^ 2)) ≤ p * s) :
    spanCoefficient M x * Real.sqrt n ≤ s := by
  have hn' : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hp : 0 < p := hpx ▸ mul_pos hx (Real.sqrt_pos.2 hnpos)
  have hp2 : p ^ 2 = x ^ 2 * n := by rw [hpx, mul_pow, Real.sq_sqrt hnpos.le]
  have hcap : 2 * (n : ℝ) ≤ M * p ^ 2 := by
    rw [hp2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hM hnpos.le
  have hMpos : 0 < M := pos_of_mul_pos_left (by linarith : 0 < M * x ^ 2) (sq_nonneg x)
  have hchoose : 3 * (n.choose 3 : ℝ) = (n.choose 2 : ℝ) * ((n : ℝ) - 2) := by
    rw [mul_comm, ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_sub (by omega : 2 ≤ n)]
    exact_mod_cast Nat.choose_succ_right_eq n 2
  have hden : p ^ 4 * (M + ((n : ℝ) - 3) / p ^ 2) = p ^ 2 * (M * p ^ 2 + n - 3) := by
    field_simp
    ring
  rw [hchoose, Nat.cast_choose_two, hden] at hbound
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    p * (spanCoefficient M x * Real.sqrt n) =
        (x * spanCoefficient M x) * (Real.sqrt n) ^ 2 := by rw [hpx]; ring
    _ = n - M * (n : ℝ) ^ 2 / (2 * (M * p ^ 2 + n)) := by
      rw [Real.sq_sqrt hnpos.le, hp2,
        show M * (x ^ 2 * (n : ℝ)) + n = (M * x ^ 2 + 1) * n by ring]
      unfold spanCoefficient
      field_simp
    _ ≤ _ := (finite_correction hn' (sq_pos_of_pos hp) hcap).trans hbound

/-- On the whole closed prime interval, the right endpoint gives the smallest
coefficient for a cap of 64 points. -/
theorem le_spanCoefficient_64 {x : ℝ} (hlo : 7 / 6 ≤ x) (hhi : x ≤ 9 / 7) :
    25655 / 47097 ≤ spanCoefficient 64 x := by
  have hx : 0 < x := by linarith
  -- After clearing denominators, the difference factors as (9 - 7x) times this quadratic.
  have hquad : 0 < 234560 * x ^ 2 - 129024 * x - 162223 := by
    nlinarith only [sq_nonneg (x - 7 / 6), hlo]
  have hprod := mul_nonneg (by linarith : 0 ≤ 9 - 7 * x) hquad.le
  unfold spanCoefficient
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hprod]

/-- For a squared-norm level, the right endpoint of the prime interval
also gives the smallest coefficient. -/
theorem le_spanCoefficient_16 {x : ℝ} (hlo : 7 / 6 ≤ x) (hhi : x ≤ 9 / 7) :
    6671 / 12105 ≤ spanCoefficient 16 x := by
  have hx : 0 < x := by linarith
  have hquad : 0 < 15248 * x ^ 2 - 8064 * x - 9415 := by
    nlinarith only [sq_nonneg (x - 7 / 6), hlo]
  have hprod := mul_nonneg (by linarith : 0 ≤ 9 - 7 * x) hquad.le
  unfold spanCoefficient
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hprod]

/-- The same interval supplies a prime above any fixed cutoff for all
sufficiently large cardinalities. -/
private theorem eventually_box_prime (cutoff : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ cutoff < p ∧
      7 / 6 ≤ (p : ℝ) / Real.sqrt n ∧ (p : ℝ) / Real.sqrt n ≤ 9 / 7 := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hy := hs.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 7)
  filter_upwards [hy.eventually Erdos30.eventually_exists_prime_457_div_500,
    hs.eventually_ge_atTop ((cutoff : ℝ) + 1)] with n ⟨p, hp, hlo, hhi⟩ hcut
  change 457 / 500 * (9 / 7 * Real.sqrt n) < (p : ℝ) at hlo
  change (p : ℝ) ≤ 9 / 7 * Real.sqrt n at hhi
  change (cutoff : ℝ) + 1 ≤ Real.sqrt n at hcut
  have hcutoff : 0 ≤ (cutoff : ℝ) := Nat.cast_nonneg _
  have hspos : 0 < Real.sqrt n := by linarith
  refine ⟨p, hp, ?_, (le_div_iff₀ hspos).2 (by linarith), (div_le_iff₀ hspos).2 hhi⟩
  exact_mod_cast (by linarith : (cutoff : ℝ) < p)

section Reduction

open scoped Classical
variable {α : Type*} {A : Finset α} {r p : ℕ}

/-- Reduction of the digit labels, extended to the ambient type for (1). -/
private noncomputable def modDigits (p : ℕ) (f : A → Fin r → ℤ) (a : α) (i : Fin r) : ZMod p :=
  if ha : a ∈ A then (f ⟨a, ha⟩ i : ZMod p) else 0

private theorem modDigits_val [Fact p.Prime] (hp : 7 < p) {f : A → Fin r → ℤ}
    (hbox : ∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) (a : A) (i : Fin r) :
    ((modDigits p f a i).val : ℤ) = f a i := by
  rw [modDigits, dif_pos a.property, ZMod.val_intCast,
    Int.emod_eq_of_lt (hbox a i).1 (by have := (hbox a i).2; omega)]

private theorem modDigits_box [Fact p.Prime] (hp : 7 < p) {f : A → Fin r → ℤ}
    (hbox : ∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) :
    ∀ x ∈ A.image (modDigits p f), ∀ i, (x i).val < 8 := by
  intro x hx i
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  exact_mod_cast (modDigits_val hp hbox ⟨a, ha⟩ i).trans_lt
    ((hbox ⟨a, ha⟩ i).2.trans_lt (by decide : (7 : ℤ) < 8))

/-- Transfer any triple-span cap for the reduced labels to the source,
keeping the finite correction in (1). -/
private theorem exists_sidon_subset_of_modDigits_span [AddCommMonoid α] [Fact p.Prime]
    (hp : 7 < p) (hn : 3 ≤ A.card) (f : A → Fin r → ℤ) (hinj : Function.Injective f)
    (hbox : ∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) (hsums : Erdos530SymbolSpace.PreservesSums A f)
    {M c : ℝ} (hM : 2 ≤ M) (hlo : 7 / 6 ≤ (p : ℝ) / Real.sqrt A.card)
    (hc : c ≤ spanCoefficient M ((p : ℝ) / Real.sqrt A.card))
    (hcap : ∀ T ∈ (A.image (modDigits p f)).powersetCard 3,
      (Erdos530ProjectionMoments.spanCount (ZMod p) (A.image (modDigits p f)) T : ℝ) ≤ M) :
    ∃ S ⊆ A, IsSidon (S : Set α) ∧ c * Real.sqrt A.card ≤ S.card := by
  have hginj : Set.InjOn (modDigits p f) (A : Set α) := by
    intro a ha b hb hab
    have heq : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      funext i
      rw [← modDigits_val hp hbox ⟨a, ha⟩ i, ← modDigits_val hp hbox ⟨b, hb⟩ i]
      exact congrArg (fun z : ZMod p => (z.val : ℤ)) (congrFun hab i)
    exact congrArg Subtype.val (hinj heq)
  obtain ⟨S, hSA, hS, hbound⟩ :=
    Erdos530TripleSpan.exists_sidon_subset_of_triple_span_bound (p := p) (by omega)
      A hn (modDigits p f) hginj (by
        intro a ha b hb c hc d hd habcd
        funext i
        have h := congrFun (hsums ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ habcd) i
        simpa only [Pi.add_apply, modDigits, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd,
          Int.cast_add] using congrArg (fun z : ℤ => (z : ZMod p)) h) M hcap
  let x := (p : ℝ) / Real.sqrt A.card
  have hxlo : 7 / 6 ≤ x := hlo
  have hs : 0 < Real.sqrt A.card := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < A.card))
  have hpx : (p : ℝ) = x * Real.sqrt A.card := (div_mul_cancel₀ _ hs.ne').symm
  have hx2 : 1 ≤ x ^ 2 := by nlinarith only [hxlo, sq_nonneg (x - 1)]
  refine ⟨S, hSA, hS, (mul_le_mul_of_nonneg_right hc hs.le).trans ?_⟩
  exact spanCoefficient_mul_sqrt_le_of_finite_bound hn (by linarith) hpx
    (hM.trans (le_mul_of_one_le_right (by linarith) hx2)) hbound

end Reduction

universe u

/-- Every sufficiently large eight-digit box model contains a Sidon subset
of size at least `(25655/47097) √n`. One threshold works for all ambient
additive commutative monoids, dimensions, point sets, and coordinate maps. -/
theorem exists_threshold_sidon_subset_of_eight_digit_box :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {α : Type u} [AddCommMonoid α] {r : ℕ}
      (A : Finset α), A.card = n → ∀ f : A → Fin r → ℤ, Function.Injective f →
      (∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) → Erdos530SymbolSpace.PreservesSums A f →
      ∃ S ⊆ A, IsSidon (S : Set α) ∧ (25655 / 47097 : ℝ) * Real.sqrt n ≤ S.card := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp ((eventually_box_prime 7).and (eventually_ge_atTop 3))
  refine ⟨n₀, ?_⟩
  rintro n hn α _ r A rfl f hinj hbox hsums
  obtain ⟨⟨p, hp, hp7, hlo, hhi⟩, hn3⟩ := h₀ _ hn
  let : Fact p.Prime := ⟨hp⟩
  apply exists_sidon_subset_of_modDigits_span hp7 hn3 f hinj hbox hsums
    (by norm_num : (2 : ℝ) ≤ 64) hlo (le_spanCoefficient_64 hlo hhi)
  intro T hT
  exact_mod_cast Erdos530BoxSpan.spanCount_le_64_of_digit_box (modDigits_box hp7 hbox) hT

/-- On a single integer squared-norm level, the cap of 16 gives a Sidon
subset of size at least `(6671/12105) √n`. The threshold is uniform in the
source, dimension, digit map and level. -/
theorem exists_threshold_sidon_subset_of_eight_digit_level :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {α : Type u} [AddCommMonoid α] {r : ℕ}
      (A : Finset α), A.card = n → ∀ f : A → Fin r → ℤ, Function.Injective f →
      (∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) → Erdos530SymbolSpace.PreservesSums A f →
      ∀ {t : ℤ}, (∀ a, ∑ i, f a i ^ 2 = t) →
      ∃ S ⊆ A, IsSidon (S : Set α) ∧ (6671 / 12105 : ℝ) * Real.sqrt n ≤ S.card := by
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp ((eventually_box_prime 98).and (eventually_ge_atTop 3))
  refine ⟨n₀, ?_⟩
  rintro n hn α _ r A rfl f hinj hbox hsums t hlevel
  obtain ⟨⟨p, hp, hp98, hlo, hhi⟩, hn3⟩ := h₀ _ hn
  let : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 < p := by omega
  apply exists_sidon_subset_of_modDigits_span hp7 hn3 f hinj hbox hsums
    (by norm_num : (2 : ℝ) ≤ 16) hlo (le_spanCoefficient_16 hlo hhi)
  intro T hT
  have hnorm (x) (hx : x ∈ A.image (modDigits p f)) : ∑ i, (x i).val ^ 2 = t.toNat := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have h : ((∑ i, (modDigits p f a i).val ^ 2 : ℕ) : ℤ) = t := by
      simpa only [Nat.cast_sum, Nat.cast_pow, modDigits_val hp7 hbox ⟨a, ha⟩] using hlevel ⟨a, ha⟩
    exact congrArg Int.toNat h
  exact_mod_cast Erdos530LevelSpan.spanCount_le_16_of_digit_level hp98
    (modDigits_box hp7 hbox) hnorm hT

end ErdosSwarm.Erdos530BoxOccupancy
