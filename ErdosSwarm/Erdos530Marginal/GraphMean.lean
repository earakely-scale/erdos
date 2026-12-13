import ErdosSwarm.Erdos530Marginal.ThresholdBound

/-!
# The weighted graph mean of the squared-marginal plan from L1a (brief L1b)

Brief L1b of `PLAN.md` (Erdős #530): `E α_w(G[S]) ≤ b² α_w(G[U]) + b(1 − b) w(U)` for a
Bernoulli(`b`) subset `S` of `U`, with the weighted lowering L1a taken as a hypothesis.
Put `F(b) = E τ_w(G[S])`. Double counting gives `b(1 − b) F'(b) = (1 − b) E ∑_{v ∈ S}
[τ_w(S) − τ_w(S − v)]`, so L1a gives `b F'(b) ≤ 2 F(b)`. Hence `F(b)/b²` is antitone on
`(0, 1]` and `F(b) ≥ b² τ_w(U)`. Finally `E α_w = b w(U) − F(b)`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset
open scoped Classical

noncomputable section

theorem alphaW_le_sum (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    alphaW G w T ≤ ∑ v ∈ T, w v := by
  unfold alphaW
  exact Finset.sup_le fun S hS =>
    sum_le_sum_of_subset (mem_powerset.1 (mem_filter.1 hS).1)

theorem alphaW_le_erase (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) (v : ℕ) :
    alphaW G w T ≤ alphaW G w (T.erase v) + w v := by
  conv_lhs => unfold alphaW
  refine Finset.sup_le fun S hS => ?_
  obtain ⟨hST, hind⟩ := mem_filter.1 hS
  have h1 : ∑ x ∈ S.erase v, w x ≤ alphaW G w (T.erase v) :=
    le_alphaW G w (erase_subset_erase v (mem_powerset.1 hST))
      (hind.mono (by simp))
  by_cases hv : v ∈ S
  · rw [← add_sum_erase S w hv]; omega
  · rw [← erase_eq_of_notMem hv]; omega

theorem coverW_erase_le (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) (v : ℕ) :
    coverW G w (T.erase v) ≤ coverW G w T := by
  by_cases hv : v ∈ T
  · unfold coverW
    have h1 := alphaW_le_erase G w T v
    have h2 := alphaW_le_sum G w (T.erase v)
    have h3 := add_sum_erase T w hv
    omega
  · rw [erase_eq_of_notMem hv]

theorem coverW_cast (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    (coverW G w T : ℝ) = ∑ v ∈ T, (w v : ℝ) - alphaW G w T := by
  unfold coverW
  rw [Nat.cast_sub (alphaW_le_sum G w T), Nat.cast_sum]

/-- At `b = 1` the Bernoulli subset is `U` itself. -/
theorem bern_one (U : Finset ℕ) (f : Finset ℕ → ℝ) : bern U 1 f = f U := by
  unfold bern
  rw [sum_eq_single U (fun S hS hSU => ?_) (fun h => absurd (mem_powerset.2 subset_rfl) h)]
  · simp
  · have hlt : S.card < U.card :=
      card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hS) hSU)
    rw [sub_self, zero_pow (by omega)]
    ring

/-- Double counting `(S, v ∈ S) ↔ (T = S − v, v ∈ U \ T)` (the Russo identity). -/
theorem bern_sum_erase (U : Finset ℕ) (b : ℝ) (f : Finset ℕ → ℝ) :
    (1 - b) * bern U b (fun S => ∑ v ∈ S, f (S.erase v)) =
      b * bern U b (fun T => ((U.card - T.card : ℕ) : ℝ) * f T) := by
  unfold bern
  rw [mul_sum, mul_sum]
  have hL : ∀ S ∈ U.powerset, (1 - b) * (b ^ S.card * (1 - b) ^ (U.card - S.card) *
      ∑ v ∈ S, f (S.erase v)) =
        ∑ v ∈ S, (1 - b) * (b ^ S.card * (1 - b) ^ (U.card - S.card)) * f (S.erase v) :=
    fun S _ => by rw [mul_sum, mul_sum]; exact sum_congr rfl fun v _ => by ring
  have hR : ∀ T ∈ U.powerset, b * (b ^ T.card * (1 - b) ^ (U.card - T.card) *
      (((U.card - T.card : ℕ) : ℝ) * f T)) =
        ∑ v ∈ U \ T, b * (b ^ T.card * (1 - b) ^ (U.card - T.card)) * f T :=
    fun T hT => by
      rw [sum_const, card_sdiff_of_subset (mem_powerset.1 hT), nsmul_eq_mul]; ring
  rw [sum_congr rfl hL, sum_congr rfl hR, sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1.erase x.2, x.2⟩) (fun x => ⟨insert x.2 x.1, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, v⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨(erase_subset v S).trans h.1, mem_sdiff.2 ⟨h.1 h.2, notMem_erase v S⟩⟩
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨insert_subset h.2.1 h.1, mem_insert_self v T⟩
  · rintro ⟨S, v⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp [insert_erase h.2]
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨S, v⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have hc : (S.erase v).card + 1 = S.card := card_erase_add_one h.2
    have hn : S.card ≤ U.card := card_le_card h.1
    have he : U.card - (S.erase v).card = (U.card - S.card) + 1 := by omega
    simp only
    rw [he, ← hc, pow_succ, pow_succ]
    ring

theorem bern_sub (U : Finset ℕ) (b : ℝ) (f g : Finset ℕ → ℝ) :
    bern U b (fun S => f S - g S) = bern U b f - bern U b g := by
  unfold bern
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun S _ => by ring

/-- The derivative of `b ↦ bern U b τ`. -/
def bernDeriv (U : Finset ℕ) (b : ℝ) (τ : Finset ℕ → ℝ) : ℝ :=
  ∑ S ∈ U.powerset, ((S.card : ℝ) * b ^ (S.card - 1) * (1 - b) ^ (U.card - S.card) +
    b ^ S.card * (((U.card - S.card : ℕ) : ℝ) * (1 - b) ^ (U.card - S.card - 1) * (-1))) * τ S

theorem hasDerivAt_bern (U : Finset ℕ) (τ : Finset ℕ → ℝ) (b : ℝ) :
    HasDerivAt (fun x => bern U x τ) (bernDeriv U b τ) b := by
  unfold bern bernDeriv
  refine HasDerivAt.fun_sum fun S _ => ?_
  exact ((hasDerivAt_pow S.card b).mul
    (((hasDerivAt_id' b).const_sub 1).pow (U.card - S.card))).mul_const (τ S)

theorem natCast_mul_pow_pred (x : ℝ) (k : ℕ) : (k : ℝ) * x ^ (k - 1) * x = k * x ^ k := by
  cases k with
  | zero => simp
  | succ j => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring

/-- `b(1 − b) F'(b) = E[τ(S) (|S|(1 − b) − |U \ S| b)]`. -/
theorem bernDeriv_eq (U : Finset ℕ) (b : ℝ) (τ : Finset ℕ → ℝ) :
    b * (1 - b) * bernDeriv U b τ = bern U b (fun S => τ S *
      ((S.card : ℝ) * (1 - b) - ((U.card - S.card : ℕ) : ℝ) * b)) := by
  unfold bernDeriv bern
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  have h1 := natCast_mul_pow_pred b S.card
  have h2 := natCast_mul_pow_pred (1 - b) (U.card - S.card)
  linear_combination ((1 - b) * (1 - b) ^ (U.card - S.card) * τ S) * h1 -
    (b ^ S.card * b * τ S) * h2

/-- L1a in real form gives `b F'(b) ≤ 2 F(b)`, multiplied by `1 − b`. -/
theorem bernDeriv_le (U : Finset ℕ) (τ : Finset ℕ → ℝ)
    (hlow : ∀ S ⊆ U, ∑ v ∈ S, (τ S - τ (S.erase v)) ≤ 2 * τ S) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : b * (1 - b) * bernDeriv U b τ ≤ (1 - b) * (2 * bern U b τ) := by
  have hid : bern U b (fun S => τ S *
      ((S.card : ℝ) * (1 - b) - ((U.card - S.card : ℕ) : ℝ) * b)) =
      (1 - b) * bern U b (fun S => ∑ v ∈ S, (τ S - τ (S.erase v))) := by
    have hL : bern U b (fun S => τ S *
        ((S.card : ℝ) * (1 - b) - ((U.card - S.card : ℕ) : ℝ) * b)) =
        (1 - b) * bern U b (fun S => (S.card : ℝ) * τ S) -
          b * bern U b (fun S => ((U.card - S.card : ℕ) : ℝ) * τ S) := by
      rw [← bern_const_mul, ← bern_const_mul, ← bern_sub]
      exact bern_congr U b fun S _ => by ring
    have hR : bern U b (fun S => ∑ v ∈ S, (τ S - τ (S.erase v))) =
        bern U b (fun S => (S.card : ℝ) * τ S) -
          bern U b (fun S => ∑ v ∈ S, τ (S.erase v)) := by
      rw [← bern_sub]
      exact bern_congr U b fun S _ => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [hL, hR, mul_sub, bern_sum_erase]
  rw [bernDeriv_eq, hid, ← bern_const_mul U b 2]
  exact mul_le_mul_of_nonneg_left (bern_mono U hb0 hb1 hlow) (by linarith)

/-- `F(b) ≥ b² τ(U)`: `F(b)/b²` is antitone on `(0, 1]` and equals `τ(U)` at `b = 1`. -/
theorem sq_mul_le_bern (U : Finset ℕ) (τ : Finset ℕ → ℝ) (hτ : ∀ S ⊆ U, 0 ≤ τ S)
    (hlow : ∀ S ⊆ U, ∑ v ∈ S, (τ S - τ (S.erase v)) ≤ 2 * τ S) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : b ^ 2 * τ U ≤ bern U b τ := by
  rcases hb0.eq_or_lt with rfl | hb0
  · calc (0 : ℝ) ^ 2 * τ U = bern U 0 (fun _ => 0) := by rw [bern_const]; ring
      _ ≤ bern U 0 τ := bern_mono U le_rfl zero_le_one hτ
  have hF : ∀ x, HasDerivAt (fun x => bern U x τ) (bernDeriv U x τ) x := hasDerivAt_bern U τ
  have hG : ∀ x, x ≠ 0 → HasDerivAt (fun x => bern U x τ / x ^ 2)
      ((bernDeriv U x τ * x ^ 2 - bern U x τ * ((2 : ℕ) * x ^ (2 - 1))) / (x ^ 2) ^ 2) x :=
    fun x hx => (hF x).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 hx)
  have hanti : AntitoneOn (fun x => bern U x τ / x ^ 2) (Set.Ioc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
    · exact ContinuousOn.div (fun x _ => (hF x).continuousAt.continuousWithinAt)
        (continuous_pow 2).continuousOn fun x hx => pow_ne_zero 2 (ne_of_gt hx.1)
    · rw [interior_Ioc]
      exact fun x hx => (hG x (ne_of_gt hx.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hG x (ne_of_gt hx.1)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have h := bernDeriv_le U τ hlow hx.1.le hx.2.le
      have h1x : 0 < 1 - x := by linarith [hx.2]
      have hxD : x * bernDeriv U x τ ≤ 2 * bern U x τ := by
        refine le_of_mul_le_mul_left ?_ h1x
        linarith
      norm_num
      nlinarith [hx.1]
  have h1 := hanti ⟨hb0, hb1⟩ ⟨one_pos, le_rfl⟩ hb1
  simp only [bern_one, one_pow, div_one] at h1
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- L1b, the weighted graph mean, from L1a (`hlow`). -/
theorem weighted_graph_mean_of_lowering (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlow : ∀ T : Finset ℕ,
      ∑ v ∈ T, (coverW G w T - coverW G w (T.erase v)) ≤ 2 * coverW G w T) :
    bern U b (fun S => (alphaW G w S : ℝ)) ≤
      b ^ 2 * alphaW G w U + b * (1 - b) * ∑ v ∈ U, (w v : ℝ) := by
  set τ : Finset ℕ → ℝ := fun S => (coverW G w S : ℝ) with hτ
  have hlowR : ∀ S ⊆ U, ∑ v ∈ S, (τ S - τ (S.erase v)) ≤ 2 * τ S := fun S _ => by
    have hc : ∀ v ∈ S, ((coverW G w S - coverW G w (S.erase v) : ℕ) : ℝ) =
        τ S - τ (S.erase v) := fun v _ => by
      simp only [hτ]; rw [Nat.cast_sub (coverW_erase_le G w S v)]
    rw [← sum_congr rfl hc, show τ S = (coverW G w S : ℝ) from rfl]
    exact_mod_cast hlow S
  have hmain := sq_mul_le_bern U τ (fun S _ => Nat.cast_nonneg _) hlowR hb0 hb1
  have hα : bern U b (fun S => (alphaW G w S : ℝ)) =
      b * ∑ v ∈ U, (w v : ℝ) - bern U b τ := by
    rw [← bern_sum_mem, ← bern_sub]
    exact bern_congr U b fun S _ => by simp only [hτ]; rw [coverW_cast]; ring
  have hU : τ U = ∑ v ∈ U, (w v : ℝ) - alphaW G w U := coverW_cast G w U
  rw [hα]
  rw [hU] at hmain
  nlinarith

end

end ErdosSwarm.Erdos530Marginal
