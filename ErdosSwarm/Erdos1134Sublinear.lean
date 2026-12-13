import FormalConjectures.ErdosProblems.«1134»

/-!
# Erdős Problem 1134: the Klarner set for `2x + 1`, `3x + 1`, `6x + 1` is sublinear

`Erdos1134.A` is the smallest set of naturals that contains `1` and is closed under
`f x = 2x + 1`, `g x = 3x + 1` and `h x = 6x + 1`. Since `1/2 + 1/3 + 1/6 = 1`, Erdős's
`X^{σ + o(1)}` bound for such sets gives nothing here. Crampin and Hilton (reported in
[Kl82], proof in [La16]) used the identity `h (f x) = f (f (g x))`, i.e. `12x + 7` both ways, to
show that `A` is sublinear. We prove `variants.sublinear` (`|A ∩ [0, X]| ≤ C X^{19/20}`) and the
main question `erdos_1134` (`A` does not have positive lower density) as a corollary.

1. `InB`: the closure of `1` under `h` and the blocks `g ∘ f^k` (`x ↦ 3·2^k(x + 1) - 2`,
   multiplier `3·2^k`). `subset_T`: every element of `A` is `f^j b = 2^j (b + 1) - 1` with
   `InB b`, because that set contains `1` and is closed under `f`, `g` and `h`. The only
   non-obvious case is `h (f^(j+1) b) = f^2 (g (f^j b))`.
2. `cntB_le`: the number `cntB X` of `InB` elements `≤ X` satisfies
   `cntB X ≤ 1 + cntB (X / 6) + ∑_{k ≤ X} cntB (X / (3·2^k))`.
3. `cntB_le_rpow`: by strong induction, `cntB X ≤ 20 X^{19/20}`. With `σ = 19/20`,
   `2^σ ≥ 19/10` and `3^σ ≥ 14/5` (`le_rpow_of_pow_le`), the block sum
   `6^{-σ} + 3^{-σ}/(1 - 2^{-σ})` is at most `19/20` (`blockSum_le`).
4. `ncard_T_inter_Iic_le`: summing over `j`, `|T ∩ [0, X]| ≤ 20 · (19/9) X^{19/20}`.
-/

namespace ErdosSwarm.Erdos1134

open Set Filter Topology

/-- The closure of `1` under `x ↦ 6x + 1` and the blocks `x ↦ 3·2^k(x + 1) - 2`
(`g ∘ f^k`). -/
inductive InB : ℕ → Prop
  | one : InB 1
  | six (x : ℕ) : InB x → InB (6 * x + 1)
  | block (k x : ℕ) : InB x → InB (3 * (2 ^ k * (x + 1)) - 2)

theorem InB.one_le {x : ℕ} (hx : InB x) : 1 ≤ x := by
  induction hx with
  | one => exact le_rfl
  | six x _ _ => omega
  | block k x _ _ =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k ≤ 2 ^ k * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- The numbers `f^j b = 2^j (b + 1) - 1` with `InB b`. -/
def T : Set ℕ := {y | ∃ j x, InB x ∧ y = 2 ^ j * (x + 1) - 1}

/-- Crampin–Hilton's normal form: every element of `A` lies in `T`. -/
theorem subset_T : Erdos1134.A ⊆ T := by
  apply Set.sInter_subset_of_mem
  refine ⟨⟨0, 1, InB.one, by norm_num⟩, ?_⟩
  rintro y ⟨j, x, hx, rfl⟩
  have hx1 := hx.one_le
  refine ⟨⟨j + 1, x, hx, ?_⟩, ⟨0, 3 * (2 ^ j * (x + 1)) - 2, InB.block j x hx, ?_⟩, ?_⟩
  · have e : 2 ^ (j + 1) * (x + 1) = 2 * (2 ^ j * (x + 1)) := by ring
    have hP : 1 ≤ 2 ^ j * (x + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]
    omega
  · have hP : 1 ≤ 2 ^ j * (x + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [pow_zero, one_mul]
    omega
  · rcases j with _ | j
    · exact ⟨0, 6 * x + 1, InB.six x hx, by simp⟩
    · refine ⟨2, 3 * (2 ^ j * (x + 1)) - 2, InB.block j x hx, ?_⟩
      have e : 2 ^ (j + 1) * (x + 1) = 2 * (2 ^ j * (x + 1)) := by ring
      have hP : 1 ≤ 2 ^ j * (x + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      rw [e]
      omega

open Classical in
/-- The number of `InB` elements `≤ X`. -/
noncomputable def cntB (X : ℕ) : ℕ := ((Finset.range (X + 1)).filter InB).card

theorem cntB_zero : cntB 0 = 0 := by
  classical
  unfold cntB
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx hB
  have := hB.one_le
  simp at hx
  omega

/-- The block recursion for `cntB`. -/
theorem cntB_le (X : ℕ) :
    cntB X ≤ 1 + cntB (X / 6) + ∑ k ∈ Finset.range (X + 1), cntB (X / (3 * 2 ^ k)) := by
  classical
  unfold cntB
  have hsub : (Finset.range (X + 1)).filter InB ⊆
      ({1} ∪ ((Finset.range (X / 6 + 1)).filter InB).image (fun x => 6 * x + 1)) ∪
        (Finset.range (X + 1)).biUnion (fun k =>
          ((Finset.range (X / (3 * 2 ^ k) + 1)).filter InB).image
            (fun x => 3 * (2 ^ k * (x + 1)) - 2)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hyX, hy⟩ := hy
    cases hy with
    | one => simp
    | six x hx =>
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      exact ⟨x, ⟨by omega, hx⟩, rfl⟩
    | block k x hx =>
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      have hk : k < 2 ^ k := Nat.lt_two_pow_self
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have h2 : 2 ^ k ≤ 2 ^ k * (x + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have e : 3 * (2 ^ k * (x + 1)) = x * (3 * 2 ^ k) + 3 * 2 ^ k := by ring
      refine ⟨k, by omega, x, ⟨?_, hx⟩, rfl⟩
      have : x ≤ X / (3 * 2 ^ k) := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
      omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Finset.card_singleton _).le Finset.card_image_le)
      (Finset.sum_le_sum fun _ _ => Finset.card_image_le)

/-- `b ≤ a^{19/20}` from `b^20 ≤ a^19`. -/
theorem le_rpow_of_pow_le {a b : ℝ} (ha : 0 ≤ a) (h : b ^ 20 ≤ a ^ 19) :
    b ≤ a ^ (19 / 20 : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hpow : (a ^ (19 / 20 : ℝ)) ^ 20 < b ^ 20 :=
    pow_lt_pow_left₀ hlt (Real.rpow_nonneg ha _) (by norm_num)
  have e : (a ^ (19 / 20 : ℝ)) ^ 20 = a ^ 19 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  linarith

theorem two_rpow_ge : (19 / 10 : ℝ) ≤ (2 : ℝ) ^ (19 / 20 : ℝ) :=
  le_rpow_of_pow_le (by norm_num) (by norm_num)

theorem three_rpow_ge : (14 / 5 : ℝ) ≤ (3 : ℝ) ^ (19 / 20 : ℝ) :=
  le_rpow_of_pow_le (by norm_num) (by norm_num)

/-- The geometric factor `1 / (1 - 2^{-σ}) ≤ 19/9`. -/
theorem geom_factor_le : 1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹) ≤ 19 / 9 := by
  have ha := two_rpow_ge
  have hia : ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ ≤ 10 / 19 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The Crampin–Hilton block sum at `σ = 19/20`: `6^{-σ} + 3^{-σ} / (1 - 2^{-σ}) ≤ 19/20`. -/
theorem blockSum_le :
    ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ +
      ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * (1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹)) ≤ 19 / 20 := by
  have ha := two_rpow_ge
  have hb := three_rpow_ge
  have hia : ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ ≤ 10 / 19 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hib : ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ ≤ 5 / 14 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hia0 : 0 ≤ ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
  have hib0 : 0 ≤ ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
  have hg := geom_factor_le
  have hg0 : 0 ≤ 1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹) := by
    apply div_nonneg zero_le_one
    linarith
  have t1 : ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ ≤ 10 / 19 * (5 / 14) :=
    mul_le_mul hia hib hib0 (by norm_num)
  have t2 : ((3 : ℝ) ^ (19 / 20 : ℝ))⁻¹ * (1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹)) ≤ 5 / 14 * (19 / 9) :=
    mul_le_mul hib hg hg0 (by norm_num)
  linarith

/-- `(X / m)^σ ≤ X^σ · (m^σ)⁻¹` for the natural quotient `X / m`. -/
theorem natDiv_rpow_le (X m : ℕ) (hm : 0 < m) :
    (((X / m : ℕ) : ℝ)) ^ (19 / 20 : ℝ) ≤ (X : ℝ) ^ (19 / 20 : ℝ) * ((m : ℝ) ^ (19 / 20 : ℝ))⁻¹ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (((X / m : ℕ) : ℝ)) ^ (19 / 20 : ℝ) ≤ ((X : ℝ) / m) ^ (19 / 20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by norm_num)
    _ = _ := by
        rw [Real.div_rpow (by positivity) hm'.le, div_eq_mul_inv]

/-- `(2^k)^σ = (2^σ)^k`. -/
theorem two_pow_rpow (k : ℕ) :
    ((2 : ℝ) ^ k) ^ (19 / 20 : ℝ) = ((2 : ℝ) ^ (19 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), mul_comm]

/-- The geometric sum of `2^{-σ k}`. -/
theorem geom_sum_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹) ^ k ≤ 1 / (1 - ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹) := by
  have ha := two_rpow_ge
  have hia : ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hia0 : 0 ≤ ((2 : ℝ) ^ (19 / 20 : ℝ))⁻¹ := inv_nonneg.2 (by linarith)
  rw [Finset.range_eq_Ico]
  simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hia0 hia

/-- **Crampin–Hilton count.** `cntB X ≤ 20 X^{19/20}`. -/
theorem cntB_le_rpow (X : ℕ) : (cntB X : ℝ) ≤ 20 * (X : ℝ) ^ (19 / 20 : ℝ) := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · rw [cntB_zero, Nat.cast_zero]
    positivity
  have ha := two_rpow_ge
  have hb := three_rpow_ge
  set u := (X : ℝ) ^ (19 / 20 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
  set ia := ((2 : ℝ) ^ (19 / 20 : ℝ) : ℝ)⁻¹ with hia
  set ib := ((3 : ℝ) ^ (19 / 20 : ℝ) : ℝ)⁻¹ with hib
  have hia0 : 0 ≤ ia := inv_nonneg.2 (by linarith)
  have hib0 : 0 ≤ ib := inv_nonneg.2 (by linarith)
  -- the `h` term
  have h6 : (cntB (X / 6) : ℝ) ≤ 20 * (u * (ia * ib)) := by
    calc (cntB (X / 6) : ℝ) ≤ 20 * (((X / 6 : ℕ) : ℝ)) ^ (19 / 20 : ℝ) :=
          ih _ (Nat.div_lt_self hX (by norm_num))
      _ ≤ 20 * (u * (((6 : ℕ) : ℝ) ^ (19 / 20 : ℝ))⁻¹) := by
          gcongr
          exact natDiv_rpow_le X 6 (by norm_num)
      _ = 20 * (u * (ia * ib)) := by
          rw [hia, hib, ← mul_inv, ← Real.mul_rpow (by norm_num) (by norm_num)]
          norm_num
  -- the block terms
  have hk : ∀ k ∈ Finset.range (X + 1),
      (cntB (X / (3 * 2 ^ k)) : ℝ) ≤ 20 * (u * ib) * ia ^ k := by
    intro k _
    have hpos : 0 < 3 * 2 ^ k := by positivity
    calc (cntB (X / (3 * 2 ^ k)) : ℝ) ≤ 20 * (((X / (3 * 2 ^ k) : ℕ) : ℝ)) ^ (19 / 20 : ℝ) :=
          ih _ (Nat.div_lt_self hX (by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega))
      _ ≤ 20 * (u * (((3 * 2 ^ k : ℕ) : ℝ) ^ (19 / 20 : ℝ))⁻¹) := by
          gcongr
          exact natDiv_rpow_le X _ hpos
      _ = 20 * (u * ib) * ia ^ k := by
          rw [hia, hib]
          push_cast
          rw [Real.mul_rpow (by norm_num) (by positivity), two_pow_rpow, mul_inv, inv_pow]
          ring
  have hsum : (∑ k ∈ Finset.range (X + 1), (cntB (X / (3 * 2 ^ k)) : ℝ)) ≤
      20 * (u * ib) * (1 / (1 - ia)) := by
    calc _ ≤ ∑ k ∈ Finset.range (X + 1), 20 * (u * ib) * ia ^ k := Finset.sum_le_sum hk
      _ = 20 * (u * ib) * ∑ k ∈ Finset.range (X + 1), ia ^ k := by rw [Finset.mul_sum]
      _ ≤ 20 * (u * ib) * (1 / (1 - ia)) := by
          gcongr
          exact geom_sum_le _
  have hrec : (cntB X : ℝ) ≤ 1 + cntB (X / 6) +
      ∑ k ∈ Finset.range (X + 1), (cntB (X / (3 * 2 ^ k)) : ℝ) := by
    exact_mod_cast cntB_le X
  have hB := blockSum_le
  rw [← hia, ← hib] at hB
  have hfin : 20 * (u * (ia * ib)) + 20 * (u * ib) * (1 / (1 - ia)) ≤ 19 * u := by
    have : 20 * (u * (ia * ib)) + 20 * (u * ib) * (1 / (1 - ia)) =
        20 * u * (ia * ib + ib * (1 / (1 - ia))) := by ring
    rw [this]
    nlinarith
  linarith

/-- The elements of `T` up to `X`: `|T ∩ [0, X]| ≤ 20 · (19/9) · X^{19/20}`. -/
theorem ncard_T_inter_Iic_le (X : ℕ) :
    ((T ∩ Set.Iic X).ncard : ℝ) ≤ 20 * (19 / 9) * (X : ℝ) ^ (19 / 20 : ℝ) := by
  classical
  have hsub : T ∩ Set.Iic X ⊆ ↑((Finset.range (X + 1)).biUnion (fun j =>
      ((Finset.range (X / 2 ^ j + 1)).filter InB).image (fun x => 2 ^ j * (x + 1) - 1))) := by
    rintro y ⟨⟨j, x, hx, rfl⟩, hyX⟩
    simp only [Set.mem_Iic] at hyX
    simp only [Finset.coe_biUnion, Finset.coe_range, Finset.coe_image, Finset.coe_filter,
      Set.mem_iUnion, Set.mem_Iio, Set.mem_image, Set.mem_ofPred_eq, Finset.mem_range]
    have hx1 := hx.one_le
    have hj : j < 2 ^ j := Nat.lt_two_pow_self
    have e : 2 ^ j * (x + 1) = x * 2 ^ j + 2 ^ j := by ring
    have h2 : 2 ^ j ≤ x * 2 ^ j := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨j, by omega, x, ⟨?_, hx⟩, rfl⟩
    have : x ≤ X / 2 ^ j := (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    omega
  have hcard : ((T ∩ Set.Iic X).ncard : ℝ) ≤
      ∑ j ∈ Finset.range (X + 1), (cntB (X / 2 ^ j) : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := (Finset.card_biUnion_le (s := Finset.range (X + 1)) (t := fun j =>
      ((Finset.range (X / 2 ^ j + 1)).filter InB).image (fun x => 2 ^ j * (x + 1) - 1)))
    have h3 : ∑ j ∈ Finset.range (X + 1),
        (((Finset.range (X / 2 ^ j + 1)).filter InB).image (fun x => 2 ^ j * (x + 1) - 1)).card ≤
        ∑ j ∈ Finset.range (X + 1), cntB (X / 2 ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      unfold cntB
      convert Finset.card_image_le
    exact_mod_cast h1.trans (h2.trans h3)
  have ha := two_rpow_ge
  set u := (X : ℝ) ^ (19 / 20 : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  set ia := ((2 : ℝ) ^ (19 / 20 : ℝ) : ℝ)⁻¹ with hia
  have hj : ∀ j ∈ Finset.range (X + 1), (cntB (X / 2 ^ j) : ℝ) ≤ 20 * u * ia ^ j := by
    intro j _
    calc (cntB (X / 2 ^ j) : ℝ) ≤ 20 * (((X / 2 ^ j : ℕ) : ℝ)) ^ (19 / 20 : ℝ) :=
          cntB_le_rpow _
      _ ≤ 20 * (u * (((2 ^ j : ℕ) : ℝ) ^ (19 / 20 : ℝ))⁻¹) := by
          gcongr
          exact natDiv_rpow_le X _ (by positivity)
      _ = 20 * u * ia ^ j := by
          rw [hia]
          push_cast
          rw [two_pow_rpow, inv_pow]
          ring
  calc ((T ∩ Set.Iic X).ncard : ℝ) ≤ ∑ j ∈ Finset.range (X + 1), (cntB (X / 2 ^ j) : ℝ) := hcard
    _ ≤ ∑ j ∈ Finset.range (X + 1), 20 * u * ia ^ j := Finset.sum_le_sum hj
    _ = 20 * u * ∑ j ∈ Finset.range (X + 1), ia ^ j := by rw [Finset.mul_sum]
    _ ≤ 20 * u * (1 / (1 - ia)) := by
        gcongr
        exact geom_sum_le _
    _ ≤ 20 * u * (19 / 9) := mul_le_mul_of_nonneg_left geom_factor_le (by positivity)
    _ = 20 * (19 / 9) * u := by ring

/-- The explicit form: `|A ∩ [0, X]| ≤ 20 · (19/9) · X^{19/20}`. -/
theorem ncard_A_inter_Iic_le (X : ℕ) :
    ((Erdos1134.A ∩ Set.Iic X).ncard : ℝ) ≤ 20 * (19 / 9) * (X : ℝ) ^ (19 / 20 : ℝ) :=
  calc ((Erdos1134.A ∩ Set.Iic X).ncard : ℝ) ≤ (T ∩ Set.Iic X).ncard := by
        exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ subset_T)
          ((Set.finite_Iic X).inter_of_right _)
    _ ≤ _ := ncard_T_inter_Iic_le X

/-- **Erdős #1134, `variants.sublinear`** (Crampin–Hilton): `|A ∩ [0, X]| ≤ C X^{19/20}`. -/
theorem sublinear : type_of% @Erdos1134.erdos_1134.variants.sublinear :=
  ⟨20 * (19 / 9), by norm_num, ncard_A_inter_Iic_le⟩

/-- **Erdős #1134** (answered negatively by Crampin and Hilton): `A` does not have positive lower
density. The partial densities are at most `C b^{19/20} / b = C b^{-1/20} → 0`. -/
theorem erdos_1134 : type_of% @Erdos1134.erdos_1134 := by
  obtain ⟨C, _, hC⟩ := sublinear
  intro hpos
  have hlim : Tendsto (fun b : ℕ => C * ((b : ℝ) ^ (19 / 20 : ℝ) / b)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun b : ℕ => C * ((b : ℝ) ^ (-(1 / 20 : ℝ)))) atTop (𝓝 (C * 0)) :=
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
        tendsto_natCast_atTop_atTop).const_mul C
    rw [mul_zero] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    congr 1
    rw [← Real.rpow_sub_one hb'.ne']
    norm_num
  have hle : Erdos1134.A.lowerDensity ≤ 0 := by
    refine le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
    apply liminf_le_of_frequently_le _ (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
    refine (((hlim.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).mono ?_).frequently
    rintro b ⟨hbε, hb⟩
    refine le_trans ?_ hbε.le
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio]
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have h1 : ((Erdos1134.A ∩ Set.Iio b).ncard : ℝ) ≤ (Erdos1134.A ∩ Set.Iic b).ncard := by
      exact_mod_cast Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self)
        ((Set.finite_Iic b).inter_of_right _)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hb']
    exact h1.trans (hC b)
  linarith

end ErdosSwarm.Erdos1134
