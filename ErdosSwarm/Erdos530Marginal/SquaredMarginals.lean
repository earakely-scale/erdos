import ErdosSwarm.Erdos530Marginal.Defs

/-!
# Lemma 1 of the squared-marginal plan from the threshold bound (brief L1)

Brief L1 of `PLAN.md` (Erdős #530, `ℓ(N) < (41/50)√N`), with the threshold bound L1d (4)
taken as a hypothesis:

* `sq_sum_le_of_threshold` is pure real analysis. Let `h = b(1 − b)`, and let `0 ≤ p_i ≤ b` and
  `w_i ≥ 0`. If `∑ w_i (p_i − u)₊ ≤ (1 − u/b)² A` for every `u ∈ [0, h]`, then
  `∑ w_i p_i² ≤ d(b) A` with `d(b) = b(2 + b³)/3`. Integrate the hypothesis over `[0, h]` and add
  `(b − h)` times it at `u = h`. Pointwise `2∫₀ʰ (p − u)₊ du + (b − h)(p − h)₊ ≥ p²`
  (`sq_le_two_integral`), while `2∫₀ʰ (1 − u/b)² du + (b − h)(1 − h/b)² = d(b)`.
* `bern_mono`, `bern_mem` and `marg_le` give `0 ≤ p_v ≤ b` for the marginals of a selection.
* `squared_marginals_of_threshold` is Lemma 1 (3), `∑ w_v p_v² ≤ d(q) α_w(G)`, from L1d at a
  fixed graph, weight and selection.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset intervalIntegral
open MeasureTheory (volume)
open scoped Classical

noncomputable section

/-- Pointwise: `p² ≤ 2∫₀ʰ (p − u)₊ du + (b − h)(p − h)₊` for `0 ≤ p ≤ b` and `0 ≤ h ≤ b`. -/
theorem sq_le_two_integral {p h b : ℝ} (hp0 : 0 ≤ p) (hpb : p ≤ b) (hh0 : 0 ≤ h) :
    p ^ 2 ≤ 2 * (∫ u in (0 : ℝ)..h, max (p - u) 0) + (b - h) * max (p - h) 0 := by
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun u : ℝ => max (p - u) 0) volume x y :=
    fun x y => (by fun_prop : Continuous fun u : ℝ => max (p - u) 0).intervalIntegrable x y
  have hlin : ∀ c : ℝ, ∫ u in (0 : ℝ)..c, (p - u) = p * c - c ^ 2 / 2 := by
    intro c
    rw [integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      integral_const, integral_id]
    simp
    ring
  rcases le_total p h with hph | hph
  · rw [← integral_add_adjacent_intervals (hint 0 p) (hint p h)]
    have h1 : ∫ u in (0 : ℝ)..p, max (p - u) 0 = ∫ u in (0 : ℝ)..p, (p - u) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hp0] at hu
      exact max_eq_left (by linarith [hu.2])
    have h2 : 0 ≤ ∫ u in p..h, max (p - u) 0 :=
      integral_nonneg hph fun u _ => le_max_right _ _
    have h3 : max (p - h) 0 = 0 := max_eq_right (by linarith)
    rw [h1, hlin, h3]
    nlinarith
  · have h1 : ∫ u in (0 : ℝ)..h, max (p - u) 0 = ∫ u in (0 : ℝ)..h, (p - u) := by
      refine integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hh0] at hu
      exact max_eq_left (by linarith [hu.2])
    have h3 : max (p - h) 0 = p - h := max_eq_left (by linarith)
    rw [h1, hlin, h3]
    nlinarith

/-- `2∫₀ʰ (1 − u/b)² A du + (b − h)(1 − h/b)² A = d(b) A` at `h = b(1 − b)`. -/
theorem two_integral_threshold {b : ℝ} (hb0 : 0 < b) (A : ℝ) :
    2 * (∫ u in (0 : ℝ)..b * (1 - b), (1 - u / b) ^ 2 * A) +
        (b - b * (1 - b)) * ((1 - b * (1 - b) / b) ^ 2 * A) = dq b * A := by
  have hb : b ≠ 0 := hb0.ne'
  have hfun : (fun u : ℝ => (1 - u / b) ^ 2 * A) =
      fun u => A - (2 * A / b) * u + (A / b ^ 2) * u ^ 2 := by
    funext u
    field_simp
    ring
  rw [hfun, integral_add, integral_sub, integral_const, integral_const_mul, integral_const_mul,
    integral_id, integral_pow]
  · simp only [dq, smul_eq_mul]
    field_simp
    ring
  · exact intervalIntegrable_const
  · exact (intervalIntegral.intervalIntegrable_id).const_mul _
  · exact (intervalIntegrable_const.sub (intervalIntegral.intervalIntegrable_id.const_mul _))
  · exact ((continuous_pow 2).intervalIntegrable _ _).const_mul _

/-- Lemma 1 as real analysis: the threshold bound for every `u ∈ [0, b(1 − b)]` gives
`∑ w_i p_i² ≤ d(b) A` when `0 ≤ p_i ≤ b` and `w_i ≥ 0`. -/
theorem sq_sum_le_of_threshold {ι : Type*} (s : Finset ι) (w p : ι → ℝ) {b A : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hw : ∀ i ∈ s, 0 ≤ w i) (hp0 : ∀ i ∈ s, 0 ≤ p i)
    (hpb : ∀ i ∈ s, p i ≤ b)
    (hth : ∀ u, 0 ≤ u → u ≤ b * (1 - b) →
      ∑ i ∈ s, w i * max (p i - u) 0 ≤ (1 - u / b) ^ 2 * A) :
    ∑ i ∈ s, w i * p i ^ 2 ≤ dq b * A := by
  set h := b * (1 - b) with hdef
  have hh0 : 0 ≤ h := mul_nonneg hb0.le (by linarith)
  have hhb : 0 ≤ b - h := by rw [hdef]; nlinarith
  have hint : ∀ i, IntervalIntegrable (fun u : ℝ => w i * max (p i - u) 0) volume 0 h :=
    fun i => (by fun_prop : Continuous fun u : ℝ => w i * max (p i - u) 0).intervalIntegrable _ _
  calc ∑ i ∈ s, w i * p i ^ 2
      ≤ ∑ i ∈ s, w i * (2 * (∫ u in (0 : ℝ)..h, max (p i - u) 0) +
          (b - h) * max (p i - h) 0) :=
        sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (sq_le_two_integral (hp0 i hi) (hpb i hi) hh0) (hw i hi)
    _ = 2 * (∫ u in (0 : ℝ)..h, ∑ i ∈ s, w i * max (p i - u) 0) +
          (b - h) * ∑ i ∈ s, w i * max (p i - h) 0 := by
        rw [integral_finsetSum fun i _ => hint i, mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [integral_const_mul]
        ring
    _ ≤ 2 * (∫ u in (0 : ℝ)..h, (1 - u / b) ^ 2 * A) + (b - h) * ((1 - h / b) ^ 2 * A) := by
        have hmono : (∫ u in (0 : ℝ)..h, ∑ i ∈ s, w i * max (p i - u) 0) ≤
            ∫ u in (0 : ℝ)..h, (1 - u / b) ^ 2 * A :=
          integral_mono_on hh0
            ((continuous_finsetSum s fun i _ => by fun_prop).intervalIntegrable _ _)
            ((by fun_prop : Continuous fun u : ℝ => (1 - u / b) ^ 2 * A).intervalIntegrable _ _)
            fun u hu => hth u hu.1 hu.2
        have hend := mul_le_mul_of_nonneg_left (hth h hh0 le_rfl) hhb
        linarith
    _ = dq b * A := two_integral_threshold hb0 A

/-- `bern` is monotone in `f` for `0 ≤ b ≤ 1`. -/
theorem bern_mono (U : Finset ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {f g : Finset ℕ → ℝ}
    (hfg : ∀ S ⊆ U, f S ≤ g S) : bern U b f ≤ bern U b g :=
  sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hfg S (mem_powerset.1 hS))
    (mul_nonneg (pow_nonneg hb0 _) (pow_nonneg (by linarith) _))

/-- A site of `U` is retained with probability `b`. -/
theorem bern_mem {U : Finset ℕ} {v : ℕ} (hv : v ∈ U) (b : ℝ) :
    bern U b (fun S => if v ∈ S then 1 else 0) = b := by
  obtain ⟨T, hvT, rfl⟩ : ∃ T, v ∉ T ∧ U = insert v T :=
    ⟨U.erase v, notMem_erase v U, (insert_erase hv).symm⟩
  unfold bern
  rw [sum_powerset_insert hvT, card_insert_of_notMem hvT]
  have h1 : ∑ S ∈ T.powerset,
      b ^ S.card * (1 - b) ^ (T.card + 1 - S.card) * (if v ∈ S then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun S hS => by
      rw [if_neg fun h => hvT (mem_powerset.1 hS h), mul_zero]
  have h2 : ∀ S ∈ T.powerset,
      b ^ (insert v S).card * (1 - b) ^ (T.card + 1 - (insert v S).card) *
          (if v ∈ insert v S then (1 : ℝ) else 0) =
        b * (b ^ S.card * (1 - b) ^ (T.card - S.card)) := by
    intro S hS
    have hvS : v ∉ S := fun h => hvT (mem_powerset.1 hS h)
    rw [card_insert_of_notMem hvS, if_pos (mem_insert_self v S), Nat.add_sub_add_right]
    ring
  rw [h1, zero_add, sum_congr rfl h2, ← mul_sum, sum_pow_mul_eq_add_pow]
  simp

/-- The marginals of a selection rule satisfy `0 ≤ p_v ≤ b` on `U`. -/
theorem marg_mem_Icc {G : SimpleGraph ℕ} {U : Finset ℕ} {sel : Finset ℕ → Finset ℕ}
    (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {v : ℕ} (hv : v ∈ U) :
    0 ≤ marg U b sel v ∧ marg U b sel v ≤ b := by
  constructor
  · have := bern_mono U hb0 hb1 (f := fun _ => 0) (g := fun S => if v ∈ sel S then 1 else 0)
      fun S _ => by split_ifs <;> norm_num
    simpa [bern, marg] using this
  · refine le_trans (bern_mono U hb0 hb1 fun S hS => ?_) (bern_mem hv b).le
    by_cases h : v ∈ sel S
    · rw [if_pos h, if_pos ((hsel S hS).1 h)]
    · rw [if_neg h]
      split_ifs <;> norm_num

/-- L1 (Lemma 1, (3)) from the threshold bound L1d at this graph, weight and selection:
`∑ w_v p_v² ≤ d(q) α_w(G)`. -/
theorem squared_marginals_of_threshold (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1)
    (hth : ∀ u : ℝ, 0 ≤ u → u ≤ b * (1 - b) →
      ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 ≤ (1 - u / b) ^ 2 * alphaW G w U) :
    ∑ v ∈ U, (w v : ℝ) * marg U b sel v ^ 2 ≤ dq b * alphaW G w U :=
  sq_sum_le_of_threshold U (fun v => (w v : ℝ)) (marg U b sel) hb0 hb1
    (fun _ _ => Nat.cast_nonneg _) (fun _ hv => (marg_mem_Icc hsel hb0.le hb1.le hv).1)
    (fun _ hv => (marg_mem_Icc hsel hb0.le hb1.le hv).2) hth

end

end ErdosSwarm.Erdos530Marginal
