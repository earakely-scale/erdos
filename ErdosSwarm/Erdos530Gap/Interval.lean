import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An interval bound for sets with few additive quadruples

Section 2 of `experiments/erdos530/upper-canonical-deletion/NOTES.md` bounds independent
sets in the terminal graphs for Erdős #530. We count sorted quadruples and apply the
discrete sliding-window argument of Phal and Gemini, Lemma 3.2, allowing repeated
positive differences.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset

/-- The strictly increasing quadruples `a < b < c < f` in `J` with `a + f = b + c`. -/
def additiveQuadruples (J : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (J ×ˢ (J ×ˢ (J ×ˢ J))).filter fun ⟨a, b, c, f⟩ =>
    a < b ∧ b < c ∧ c < f ∧ a + f = b + c

@[simp] theorem mem_additiveQuadruples {J : Finset ℕ} {a b c f : ℕ} :
    (a, b, c, f) ∈ additiveQuadruples J ↔
      a ∈ J ∧ b ∈ J ∧ c ∈ J ∧ f ∈ J ∧ a < b ∧ b < c ∧ c < f ∧ a + f = b + c := by
  simp [additiveQuadruples, and_assoc]

/-- The possible lower endpoints of a pair in `J` at distance `d`. -/
def differenceStarts (J : Finset ℕ) (d : ℕ) : Finset ℕ :=
  J.filter fun a => a + d ∈ J

private def increasingPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 < p.2

@[simp] private lemma mem_increasingPairs {S : Finset ℕ} {a b : ℕ} :
    (a, b) ∈ increasingPairs S ↔ a ∈ S ∧ b ∈ S ∧ a < b := by
  simp [increasingPairs, and_assoc]

@[simp] private lemma card_increasingPairs (S : Finset ℕ) :
    (increasingPairs S).card = S.card.choose 2 := card_product_filter_lt

private lemma le_one_add_choose_two (n : ℕ) : n ≤ 1 + n.choose 2 := by
  cases n with
  | zero => simp
  | succ n => simp [Nat.choose_succ_succ, Nat.add_left_comm]

/-- The left endpoints of three-term progressions in `J` with a given midpoint `b ∈ J`. -/
def progressionStarts (J : Finset ℕ) (b : ℕ) : Finset ℕ :=
  J.filter fun a => a < b ∧ 2 * b - a ∈ J

/-- At a fixed midpoint, any two different progressions produce a quadruple.
The common sum of its outer and inner pairs recovers the midpoint. -/
theorem sum_choose_two_progressionStarts_le (J : Finset ℕ) :
    ∑ b ∈ J, (progressionStarts J b).card.choose 2 ≤ (additiveQuadruples J).card := by
  have hmem {b a c : ℕ} :
      (⟨b, a, c⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ J.sigma (fun m => increasingPairs (progressionStarts J m)) ↔
      b ∈ J ∧ (a ∈ J ∧ a < b ∧ 2 * b - a ∈ J) ∧ (c ∈ J ∧ c < b ∧ 2 * b - c ∈ J) ∧ a < c := by
    simp only [mem_sigma, mem_increasingPairs, progressionStarts, mem_filter]
  have hquad : (J.sigma fun b => increasingPairs (progressionStarts J b)).card ≤
      (additiveQuadruples J).card := by
    apply card_le_card_of_injOn (fun ⟨b, a, c⟩ => (a, c, 2 * b - c, 2 * b - a))
    · rintro ⟨b, a, c⟩ h
      obtain ⟨_, ⟨ha, hab, ha'⟩, ⟨hc, hcb, hc'⟩, hac⟩ := hmem.mp h
      exact mem_additiveQuadruples.mpr ⟨ha, hc, hc', ha', hac, by omega, by omega, by omega⟩
    · rintro ⟨b, a, c⟩ h ⟨b', a', c'⟩ h' he
      have hcb := (hmem.mp h).2.2.1.2.1
      have hcb' := (hmem.mp h').2.2.1.2.1
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, he, _⟩ := he
      have : b = b' := by omega
      subst b'
      rfl
  simpa only [card_sigma, card_increasingPairs] using hquad

private lemma card_progressions_le (J : Finset ℕ) :
    (J.sigma (progressionStarts J)).card ≤ J.card + (additiveQuadruples J).card := by
  rw [card_sigma]
  have hquad := sum_choose_two_progressionStarts_le J
  calc
    _ ≤ ∑ b ∈ J, (1 + (progressionStarts J b).card.choose 2) :=
      sum_le_sum fun b _ => le_one_add_choose_two _
    _ ≤ _ := by simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one]; omega

private lemma sum_choose_two_differenceStarts_le_progressions_add (J : Finset ℕ) (D : ℕ) :
    ∑ d ∈ Icc 1 D, (differenceStarts J d).card.choose 2 ≤
      (J.sigma (progressionStarts J)).card + 2 * (additiveQuadruples J).card := by
  let C := (Icc 1 D).sigma fun d => increasingPairs (differenceStarts J d)
  have hC {d x y : ℕ} : (⟨d, x, y⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ C ↔
      (1 ≤ d ∧ d ≤ D) ∧ (x ∈ J ∧ x + d ∈ J) ∧ (y ∈ J ∧ y + d ∈ J) ∧ x < y := by
    simp only [C, mem_sigma, mem_Icc, mem_increasingPairs, differenceStarts, mem_filter]
  -- For representations [x,x+d] and [y,y+d] with x < y, compare x+d with y.
  let meet (p : Σ _ : ℕ, ℕ × ℕ) := p.2.1 + p.1 = p.2.2
  let apart (p : Σ _ : ℕ, ℕ × ℕ) := p.2.1 + p.1 < p.2.2
  let F := C.filter fun p => ¬meet p
  have hm : (C.filter meet).card ≤ (J.sigma (progressionStarts J)).card := by
    apply card_le_card_of_injOn (fun ⟨_, x, y⟩ => ⟨y, x⟩)
    · rintro ⟨d, x, y⟩ h
      obtain ⟨hc, he⟩ := mem_filter.mp h
      obtain ⟨_, ⟨hx, _⟩, ⟨hy, hy'⟩, hxy⟩ := hC.mp hc
      change x + d = y at he
      exact mem_sigma.mpr ⟨hy, mem_filter.mpr ⟨hx, hxy, by rwa [show 2 * y - x = y + d by omega]⟩⟩
    · rintro ⟨d, x, y⟩ h ⟨d', x', y'⟩ h' he
      have h₁ : x + d = y := (mem_filter.mp h).2
      have h₂ : x' + d' = y' := (mem_filter.mp h').2
      obtain ⟨rfl, rfl⟩ : y = y' ∧ x = x' := by simpa [Sigma.mk.inj_iff] using he
      have : d = d' := by omega
      subst d'
      rfl
  have ha : (F.filter apart).card ≤ (additiveQuadruples J).card := by
    apply card_le_card_of_injOn (fun ⟨d, x, y⟩ => (x, x + d, y, y + d))
    · rintro ⟨d, x, y⟩ h
      obtain ⟨hf, hap⟩ := mem_filter.mp h
      obtain ⟨⟨hd, _⟩, ⟨hx, hx'⟩, ⟨hy, hy'⟩, _⟩ := hC.mp (mem_filter.mp hf).1
      exact mem_additiveQuadruples.mpr ⟨hx, hx', hy, hy', by omega, hap, by omega, by omega⟩
    · rintro ⟨d, x, y⟩ _ ⟨d', x', y'⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he, rfl, _⟩ := he
      have : d = d' := by omega
      subst d'
      rfl
  have ho : (F.filter fun p => ¬apart p).card ≤ (additiveQuadruples J).card := by
    apply card_le_card_of_injOn (fun ⟨d, x, y⟩ => (x, y, x + d, y + d))
    · rintro ⟨d, x, y⟩ h
      obtain ⟨hf, hap⟩ := mem_filter.mp h
      obtain ⟨hc, hne⟩ := mem_filter.mp hf
      obtain ⟨_, ⟨hx, hx'⟩, ⟨hy, hy'⟩, hxy⟩ := hC.mp hc
      change ¬x + d < y at hap
      change x + d ≠ y at hne
      exact mem_additiveQuadruples.mpr ⟨hx, hy, hx', hy', hxy, by omega, by omega, by omega⟩
    · rintro ⟨d, x, y⟩ _ ⟨d', x', y'⟩ _ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, he, _⟩ := he
      have : d = d' := by omega
      subst d'
      rfl
  have hsplit : (C.filter meet).card + F.card = C.card := card_filter_add_card_filter_not meet
  have hsplit' := card_filter_add_card_filter_not (s := F) apart
  have hcard : C.card = ∑ d ∈ Icc 1 D, (differenceStarts J d).card.choose 2 := by
    simp [C, card_sigma]
  omega

/-- The number of comparisons of two representations of a positive difference is at most
`|J| + 3e`, where `e` counts sorted additive quadruples. The bound holds for any cutoff. -/
theorem sum_choose_two_differenceStarts_le (J : Finset ℕ) (D : ℕ) :
    ∑ d ∈ Icc 1 D, (differenceStarts J d).card.choose 2 ≤
      J.card + 3 * (additiveQuadruples J).card := by
  have := sum_choose_two_differenceStarts_le_progressions_add J D
  have := card_progressions_le J
  omega

/-- Sum of the numbers of representations beyond the first for each positive difference
up to `u`. Restricting to one window width suffices. -/
def differenceExcess (J : Finset ℕ) (u : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 u, ((differenceStarts J d).card - 1)

/-- Each excess representation costs one three-term progression or one of the two
comparisons of differences in a sorted additive quadruple. -/
theorem differenceExcess_le_progressions_add (J : Finset ℕ) (u : ℕ) :
    differenceExcess J u ≤ (J.sigma (progressionStarts J)).card + 2 * (additiveQuadruples J).card := by
  refine le_trans (sum_le_sum fun d _ => ?_) (sum_choose_two_differenceStarts_le_progressions_add J u)
  have := le_one_add_choose_two (differenceStarts J d).card
  omega

theorem differenceExcess_le (J : Finset ℕ) (u : ℕ) :
    differenceExcess J u ≤ J.card + 3 * (additiveQuadruples J).card := by
  have := differenceExcess_le_progressions_add J u
  have := card_progressions_le J
  omega

/-- Sum a nonnegative weight over an injective family of positive differences. -/
private lemma sum_shifts_le {S : Finset ℕ} {u : ℕ} (f g : ℕ → ℕ)
    (hmem : ∀ k ∈ S, g k ∈ Icc 1 u) (hinj : Set.InjOn g S) :
    ∑ k ∈ S, f (g k) ≤ ∑ d ∈ Icc 1 u, f d := by
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset (image_subset_iff.mpr hmem)

/-- The energy of `J` against the window offsets. An unequal pair of offsets contributes at
most one representation plus the excess at their distance. For each first offset, a positive
distance occurs at most once on each side. -/
private lemma addEnergy_range_le (J : Finset ℕ) (u : ℕ) :
    J.addEnergy (range u) ≤ u * (J.card + (u - 1) + 2 * differenceExcess J u) := by
  let R (i k : ℕ) := ((J ×ˢ J).filter fun p => p.1 + i = p.2 + k).card
  let extra (d : ℕ) := (differenceStarts J d).card - 1
  have hdiag (i : ℕ) : R i i = J.card := by
    have eq : (J ×ˢ J).filter (fun p => p.1 + i = p.2 + i) = J.diag := by
      ext ⟨a, b⟩
      simp [mem_diag, and_assoc]
      rintro ha rfl
      exact ha
    unfold R
    rw [eq, diag_card]
  have hle {i k : ℕ} (h : k ≤ i) : R i k ≤ (differenceStarts J (i - k)).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨a, b⟩ hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨ha, by simpa only [show a + (i - k) = b by omega] using hb⟩
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      have h₁ : a + i = b + k := (mem_filter.mp hp).2
      have h₂ : a' + i = b' + k := (mem_filter.mp hp').2
      change a = a' at he
      exact Prod.ext he (by omega)
  have hsymm (i k : ℕ) : R i k = R k i := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [mem_product, and_comm, eq_comm]
  have hpair (i k : ℕ) : R i k ≤ (if i = k then J.card else 1) +
      (if k < i then extra (i - k) else 0) + (if i < k then extra (k - i) else 0) := by
    rcases lt_trichotomy i k with h | rfl | h
    · simp only [h.ne, h, not_lt.mpr h.le, if_false, if_true, add_zero, extra]
      rw [hsymm]
      have := hle h.le
      omega
    · simp [hdiag]
    · simp only [h.ne', h, not_lt.mpr h.le, if_false, if_true, add_zero, extra]
      have := hle h.le
      omega
  have hrow {i : ℕ} (hi : i ∈ range u) :
      ∑ k ∈ range u, R i k ≤ J.card + (u - 1) + 2 * differenceExcess J u := by
    have hbase : (∑ k ∈ range u, if i = k then J.card else 1) = J.card + (u - 1) := by
      rw [← sum_erase_add _ _ hi]
      simp only [ite_true, eq_self]
      rw [sum_const_nat (m := 1) (fun k hk => if_neg (ne_of_mem_erase hk).symm),
        card_erase_of_mem hi, card_range, mul_one, Nat.add_comm]
    have hleft : (∑ k ∈ range u, if k < i then extra (i - k) else 0) ≤ differenceExcess J u := by
      rw [← sum_filter]
      apply sum_shifts_le
      · intro k hk
        have hki := (mem_filter.mp hk).2
        have hiu := mem_range.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb he
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        omega
    have hright : (∑ k ∈ range u, if i < k then extra (k - i) else 0) ≤ differenceExcess J u := by
      rw [← sum_filter]
      apply sum_shifts_le
      · intro k hk
        obtain ⟨hku, hik⟩ := mem_filter.mp hk
        have := mem_range.mp hku
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb he
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        change a - i = b - i at he
        omega
    have h := sum_le_sum (s := range u) fun k _ => hpair i k
    rw [sum_add_distrib, sum_add_distrib, hbase] at h
    omega
  calc
    J.addEnergy (range u) = ∑ i ∈ range u, ∑ k ∈ range u, R i k := by
      unfold addEnergy R
      rw [card_filter, sum_product, sum_comm]
      simp only [sum_product, card_filter]
    _ ≤ ∑ _i ∈ range u, (J.card + (u - 1) + 2 * differenceExcess J u) :=
      sum_le_sum fun _ hi => hrow hi
    _ = _ := by simp

/-- Discrete Erdős–Turán window inequality for an arbitrary set. Repeated positive
differences contribute at most twice their total excess to the second factor. -/
theorem window_bound_with_differenceExcess {J : Finset ℕ} {M u : ℕ}
    (hJ : J ⊆ Icc 1 M) (hu : 1 ≤ u) :
    J.card ^ 2 * u ≤ (M + u - 1) * (J.card + (u - 1) + 2 * differenceExcess J u) := by
  have hcs := card_sq_le_card_mul_addEnergy J (range u) (Icc 1 (M + u - 1))
  have hall : ((J ×ˢ range u).filter fun p => p.1 + p.2 ∈ Icc 1 (M + u - 1)) = J ×ˢ range u := by
    apply filter_eq_self.mpr
    rintro ⟨a, i⟩ hp
    obtain ⟨ha, hi⟩ := mem_product.mp hp
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp (hJ ha)
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  rw [hall, card_product, card_range, Nat.card_Icc, Nat.add_sub_cancel, mul_pow] at hcs
  have h := hcs.trans (Nat.mul_le_mul_left _ (addEnergy_range_le J u))
  apply Nat.le_of_mul_le_mul_right (b := (M + u - 1) * _) _ hu
  calc
    J.card ^ 2 * u * u = J.card ^ 2 * u ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Optimizing the integer window width gives an additive square-root error when every
width has excess at most `B`. -/
theorem card_le_sqrt_add_sqrt_of_differenceExcess {J : Finset ℕ} {M B : ℕ}
    (hM : 1 ≤ M) (hJ : J ⊆ Icc 1 M) (hB : ∀ u, differenceExcess J u ≤ B) :
    (J.card : ℝ) ≤ Real.sqrt M + Real.sqrt ((J.card : ℝ) + 2 * B) := by
  rcases J.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_add]
    positivity
  let m := Real.sqrt M
  let s := Real.sqrt ((J.card : ℝ) + 2 * B)
  have hm : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  have hj : (0 : ℝ) < J.card := by exact_mod_cast hne.card_pos
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hm₂ : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs₂ : s ^ 2 = (J.card : ℝ) + 2 * B := Real.sq_sqrt (by positivity)
  let u := ⌈m * s⌉₊
  have hu : 1 ≤ u := Nat.ceil_pos.mpr (mul_pos hm hs)
  have hu₁ : m * s ≤ u := Nat.le_ceil _
  have hu₂ : (u : ℝ) < m * s + 1 := Nat.ceil_lt_add_one (mul_nonneg hm.le hs.le)
  have hu₀ : (0 : ℝ) < u := by exact_mod_cast hu
  have w := Nat.cast_le (α := ℝ).mpr (window_bound_with_differenceExcess hJ hu)
  push_cast [Nat.cast_sub (show 1 ≤ M + u by omega), Nat.cast_sub hu] at w
  -- Since u - 1 ≤ m*s, the two factors are bounded by m*(m+s) and s*(m+s).
  have hleft : (M : ℝ) + u - 1 ≤ m * (m + s) := by nlinarith only [hm₂, hu₂]
  have hex : (differenceExcess J u : ℝ) ≤ B := by exact_mod_cast hB u
  have hright : (J.card : ℝ) + ((u : ℝ) - 1) + 2 * differenceExcess J u ≤ s * (m + s) := by
    nlinarith only [hs₂, hex, hu₂]
  have hnn : 0 ≤ (J.card : ℝ) + ((u : ℝ) - 1) + 2 * differenceExcess J u := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    exact add_nonneg (add_nonneg hj.le (sub_nonneg.mpr this)) (by positivity)
  have hsq : (J.card : ℝ) ^ 2 * u ≤ (m + s) ^ 2 * u := calc
    _ ≤ _ := w
    _ ≤ (m * (m + s)) * (s * (m + s)) := mul_le_mul hleft hright hnn (by positivity)
    _ = (m + s) ^ 2 * (m * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu₁ (sq_nonneg _)
  exact (sq_le_sq₀ hj.le (add_pos hm hs).le).mp (le_of_mul_le_mul_right hsq hu₀)

/-- With `m = √M` and `j + 3e ≤ 50m^(7/4)`, the optimized window gives
`j ≤ m + 11m^(7/8)` for every positive interval length. -/
theorem card_le_sqrt_add_of_few_additiveQuadruples {J : Finset ℕ} {M : ℕ}
    (hM : 1 ≤ M) (hJ : J ⊆ Icc 1 M)
    (hfew : (J.card : ℝ) + 3 * (additiveQuadruples J).card ≤ 50 * (Real.sqrt M) ^ (7 / 4 : ℝ)) :
    (J.card : ℝ) ≤ Real.sqrt M + 11 * (Real.sqrt M) ^ (7 / 8 : ℝ) := by
  set m := Real.sqrt M
  set y := m ^ (7 / 8 : ℝ) with hy
  have hm : 1 ≤ m := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hy₁ : 1 ≤ y := Real.one_le_rpow hm (by norm_num)
  have hy₂ : y ^ 2 = m ^ (7 / 4 : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ m)]
    norm_num
  have hmy : m ≤ y ^ 2 := hy₂ ▸ Real.self_le_rpow_of_one_le hm (by norm_num)
  let B := J.card + 3 * (additiveQuadruples J).card
  have hB : (B : ℝ) ≤ 50 * y ^ 2 := by
    simpa only [B, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hy₂] using hfew
  have hopt : (J.card : ℝ) ≤ m + Real.sqrt ((J.card : ℝ) + 2 * B) :=
    card_le_sqrt_add_sqrt_of_differenceExcess hM hJ (differenceExcess_le J)
  by_contra! hlt
  have hz : 0 ≤ (J.card : ℝ) - m := by linarith
  have hz₂ : ((J.card : ℝ) - m) ^ 2 ≤ (J.card : ℝ) + 2 * B := by
    rw [← Real.sq_sqrt (show 0 ≤ (J.card : ℝ) + 2 * B by positivity)]
    exact (sq_le_sq₀ hz (Real.sqrt_nonneg _)).mpr (by linarith only [hopt])
  -- For z = j - m > 11y, z² - z exceeds (11y)² - 11y, while z² - z ≤ m + 2B.
  have hprod := mul_pos (show 0 < (J.card : ℝ) - m - 11 * y by linarith only [hlt])
    (show 0 < (J.card : ℝ) - m + 11 * y - 1 by linarith only [hlt, hy₁])
  nlinarith only [hz₂, hprod, hmy, hB, hy₁, mul_nonneg (sub_nonneg.mpr hy₁) (by linarith : 0 ≤ y)]

private lemma neg_eighth_mul {m : ℝ} (hm : 0 < m) :
    m ^ (-(1 / 8 : ℝ)) * m = m ^ (7 / 8 : ℝ) := by
  calc
    _ = m ^ (-(1 / 8 : ℝ)) * m ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hm]; norm_num

/-- At the paper's width `w = m^(15/8)`, the normalized square is at most
`1 + 102m^(-1/8)`. This also follows from the optimized integer-window estimate. -/
theorem card_sq_div_window_le_of_few_additiveQuadruples {J : Finset ℕ} {M : ℕ}
    (hM : 1 ≤ M) (hJ : J ⊆ Icc 1 M)
    (hfew : (J.card : ℝ) + 3 * (additiveQuadruples J).card ≤ 50 * (Real.sqrt M) ^ (7 / 4 : ℝ)) :
    (J.card : ℝ) ^ 2 / ((M : ℝ) + (Real.sqrt M) ^ (15 / 8 : ℝ)) ≤
      1 + 102 * (Real.sqrt M) ^ (-(1 / 8 : ℝ)) := by
  set m := Real.sqrt M
  set r := m ^ (-(1 / 8 : ℝ)) with hr
  have hm₁ : 1 ≤ m := Real.one_le_sqrt.mpr (by exact_mod_cast hM)
  have hm : 0 < m := by linarith
  have hr₀ : 0 ≤ r := Real.rpow_nonneg hm.le _
  have hr₁ : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by norm_num)
  have hcard : (J.card : ℝ) ≤ (1 + 11 * r) * m := by
    rw [add_mul, one_mul, mul_assoc, hr, neg_eighth_mul hm]
    exact card_le_sqrt_add_of_few_additiveQuadruples hM hJ hfew
  have hw : (M : ℝ) + m ^ (15 / 8 : ℝ) = (1 + r) * m ^ 2 := by
    have hp : m ^ 2 * r = m ^ (15 / 8 : ℝ) := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_add hm]
      norm_num
    have hm₂ : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
    rw [← hm₂, ← hp]
    ring
  rw [hw, div_le_iff₀ (by positivity)]
  calc
    (J.card : ℝ) ^ 2 ≤ ((1 + 11 * r) * m) ^ 2 :=
      (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mpr hcard
    _ = (1 + 11 * r) ^ 2 * m ^ 2 := mul_pow _ _ _
    _ ≤ ((1 + 102 * r) * (1 + r)) * m ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg m)
      nlinarith only [hr₀, mul_nonneg hr₀ (sub_nonneg.mpr hr₁)]
    _ = _ := by ring

/-- The interval lemma of §2 of the canonical deletion argument for Erdős #530.
Here `m = √M` and each strictly ordered additive quadruple is counted once. -/
theorem card_le_of_few_additiveQuadruples {J : Finset ℕ} {M : ℕ} (hJ : J ⊆ Icc 1 M)
    (hfew : (J.card : ℝ) + 3 * (additiveQuadruples J).card ≤ 50 * (Real.sqrt M) ^ (7 / 4 : ℝ)) :
    (J.card : ℝ) ≤ (1 + 52 * (Real.sqrt M) ^ (-(1 / 8 : ℝ))) * Real.sqrt M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h : J = ∅ := subset_empty.mp (by simpa using hJ)
    simp [h]
  have h := card_le_sqrt_add_of_few_additiveQuadruples hM hJ hfew
  set m := Real.sqrt M
  have hm : 0 < m := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  change (J.card : ℝ) ≤ m + 11 * m ^ (7 / 8 : ℝ) at h
  rw [add_mul, one_mul, mul_assoc, neg_eighth_mul hm]
  linarith only [h, Real.rpow_nonneg hm.le (7 / 8 : ℝ)]

end ErdosSwarm.Erdos530Gap
