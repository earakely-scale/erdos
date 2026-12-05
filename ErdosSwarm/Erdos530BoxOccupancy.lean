import ErdosSwarm.Erdos30FactorialPrimeInterval
import ErdosSwarm.Erdos530BoxSpan
import ErdosSwarm.Erdos530SymbolSpace
import ErdosSwarm.Erdos530TripleSpan

/-!
# A uniform Sidon bound for eight-digit boxes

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

/-- The prime and its threshold depend only on `n`. -/
private theorem eventually_box_prime :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ 7 < p ∧
      7 / 6 ≤ (p : ℝ) / Real.sqrt n ∧ (p : ℝ) / Real.sqrt n ≤ 9 / 7 := by
  have hs : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hy := hs.const_mul_atTop (by norm_num : (0 : ℝ) < 9 / 7)
  filter_upwards [hy.eventually Erdos30.eventually_exists_prime_457_div_500,
    hs.eventually_ge_atTop 8] with n ⟨p, hp, hlo, hhi⟩ hs8
  change 457 / 500 * (9 / 7 * Real.sqrt n) < (p : ℝ) at hlo
  change (p : ℝ) ≤ 9 / 7 * Real.sqrt n at hhi
  change 8 ≤ Real.sqrt n at hs8
  have hspos : 0 < Real.sqrt n := by linarith
  refine ⟨p, hp, ?_, (le_div_iff₀ hspos).2 (by linarith), (div_le_iff₀ hspos).2 hhi⟩
  exact_mod_cast (by linarith : (7 : ℝ) < p)

universe u

/-- Every sufficiently large eight-digit box model contains a Sidon subset
of size at least `(25655/47097) √n`. One threshold works for all ambient
additive commutative monoids, dimensions, point sets, and coordinate maps. -/
theorem exists_threshold_sidon_subset_of_eight_digit_box :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {α : Type u} [AddCommMonoid α] {r : ℕ}
      (A : Finset α), A.card = n → ∀ f : A → Fin r → ℤ, Function.Injective f →
      (∀ a i, 0 ≤ f a i ∧ f a i ≤ 7) → Erdos530SymbolSpace.PreservesSums A f →
      ∃ S ⊆ A, IsSidon (S : Set α) ∧ (25655 / 47097 : ℝ) * Real.sqrt n ≤ S.card := by
  classical
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp (eventually_box_prime.and (eventually_ge_atTop 3))
  refine ⟨n₀, ?_⟩
  intro n hn α _ r A hA f hinj hbox hsums
  obtain ⟨⟨p, hp, hp7, hlo, hhi⟩, hn3⟩ := h₀ n hn
  let : Fact p.Prime := ⟨hp⟩
  let g (a : α) (i : Fin r) : ZMod p := if ha : a ∈ A then (f ⟨a, ha⟩ i : ZMod p) else 0
  have hg (a : A) (i : Fin r) : g a i = (f a i : ZMod p) := dif_pos a.property
  have hval (a : A) (i : Fin r) : ((g a i).val : ℤ) = f a i := by
    rw [hg, ZMod.val_intCast, Int.emod_eq_of_lt (hbox a i).1 (by have := (hbox a i).2; omega)]
  have hginj : Set.InjOn g (A : Set α) := by
    intro a ha b hb hab
    have heq : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
      funext i
      rw [← hval ⟨a, ha⟩ i, ← hval ⟨b, hb⟩ i]
      exact congrArg (fun z : ZMod p => (z.val : ℤ)) (congrFun hab i)
    exact congrArg Subtype.val (hinj heq)
  have hboxg : ∀ x ∈ A.image g, ∀ i, (x i).val < 8 := by
    intro x hx i
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have hv : ((g a i).val : ℤ) = f ⟨a, ha⟩ i := hval ⟨a, ha⟩ i
    exact_mod_cast hv.trans_lt ((hbox ⟨a, ha⟩ i).2.trans_lt (by decide : (7 : ℤ) < 8))
  obtain ⟨S, hSA, hS, hbound⟩ :=
    Erdos530TripleSpan.exists_sidon_subset_of_triple_span_bound (p := p) (by omega)
      A (hA ▸ hn3) g hginj (by
        intro a ha b hb c hc d hd habcd
        funext i
        have h := congrFun (hsums ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ habcd) i
        simpa only [Pi.add_apply, g, dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd, Int.cast_add]
          using congrArg (fun z : ℤ => (z : ZMod p)) h) 64 (by
        intro T hT
        exact_mod_cast Erdos530BoxSpan.spanCount_le_64_of_digit_box hboxg hT)
  rw [hA] at hbound
  let x := (p : ℝ) / Real.sqrt n
  have hxlo : 7 / 6 ≤ x := hlo
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < n))
  have hpx : (p : ℝ) = x * Real.sqrt n := (div_mul_cancel₀ _ hs.ne').symm
  refine ⟨S, hSA, hS, ?_⟩
  calc
    (25655 / 47097 : ℝ) * Real.sqrt n ≤ spanCoefficient 64 x * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (le_spanCoefficient_64 hlo hhi) hs.le
    _ ≤ S.card := spanCoefficient_mul_sqrt_le_of_finite_bound hn3 (by linarith) hpx
      (by nlinarith only [hxlo, sq_nonneg (x - 1)]) hbound

end ErdosSwarm.Erdos530BoxOccupancy
