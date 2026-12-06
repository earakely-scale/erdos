import ErdosSwarm.Erdos955TotalRadius

/-!
# Thickened ternary Cantor layers for Erdős problem 955

At scale `9^j`, thicken each of the `2^j` ternary strings on digits 0 and 2
to a block of `3^j` consecutive integers. Grouping by a fixed number of
leading digits gives short total length. At those same scales the left
endpoints of distinct prefix cylinders obstruct any fixed number of centers.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical

/-- The values of length-`j` ternary strings with digits 0 and 2.
The empty string and leading zeros are allowed. -/
def ternaryCantorDigits : ℕ → Finset ℕ
  | 0 => {0}
  | j + 1 => (ternaryCantorDigits j).image (fun p => 3 * p) ∪
      (ternaryCantorDigits j).image (fun p => 3 * p + 2)

private theorem mem_digits_succ {j z : ℕ} : z ∈ ternaryCantorDigits (j + 1) ↔
    ∃ p ∈ ternaryCantorDigits j, z = 3 * p ∨ z = 3 * p + 2 := by
  simp only [ternaryCantorDigits, mem_union, mem_image]
  grind

theorem card_ternaryCantorDigits (j : ℕ) : (ternaryCantorDigits j).card = 2 ^ j := by
  induction j with
  | zero => simp [ternaryCantorDigits]
  | succ j ih =>
    have hd : Disjoint ((ternaryCantorDigits j).image (fun p => 3 * p))
        ((ternaryCantorDigits j).image (fun p => 3 * p + 2)) := by
      rw [disjoint_left]
      rintro _ ha hb
      obtain ⟨p, _, rfl⟩ := mem_image.mp ha
      obtain ⟨q, _, heq⟩ := mem_image.mp hb
      omega
    rw [ternaryCantorDigits, card_union_of_disjoint hd,
      card_image_of_injective _ (by intro x y h; dsimp at h; omega),
      card_image_of_injective _ (by intro x y h; dsimp at h; omega), ih, pow_succ]
    omega

private theorem zero_mem_digits (j : ℕ) : 0 ∈ ternaryCantorDigits j := by
  induction j with
  | zero => simp [ternaryCantorDigits]
  | succ j ih => exact mem_digits_succ.mpr ⟨0, ih, Or.inl rfl⟩

private theorem even_digits {j z : ℕ} (hz : z ∈ ternaryCantorDigits j) : 2 ∣ z := by
  induction j generalizing z with
  | zero =>
    have : z = 0 := by simpa [ternaryCantorDigits] using hz
    simp [this]
  | succ j ih =>
    obtain ⟨p, hp, heq⟩ := mem_digits_succ.mp hz
    have := ih hp
    omega

/-- A length-`m+k` string lies in the cylinder of its first `m` digits. -/
private theorem digits_prefix (m k : ℕ) {z : ℕ} (hz : z ∈ ternaryCantorDigits (m + k)) :
    ∃ p ∈ ternaryCantorDigits m, 3 ^ k * p ≤ z ∧ z < 3 ^ k * (p + 1) := by
  induction k generalizing z with
  | zero => exact ⟨z, hz, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq, heq⟩ := mem_digits_succ.mp hz
    obtain ⟨p, hp, hlo, hhi⟩ := ih hq
    refine ⟨p, hp, ?_⟩
    rw [pow_succ', mul_assoc, mul_assoc]
    omega

private theorem lt_pow_of_mem_digits {j z : ℕ} (hz : z ∈ ternaryCantorDigits j) : z < 3 ^ j := by
  obtain ⟨p, hp, _, h⟩ := digits_prefix 0 j (by simpa using hz)
  have hp0 : p = 0 := by simpa [ternaryCantorDigits] using hp
  simpa [hp0] using h

/-- Append `k` zeros to a prefix. -/
private theorem digits_append_zeros {m p : ℕ} (hp : p ∈ ternaryCantorDigits m) (k : ℕ) :
    3 ^ k * p ∈ ternaryCantorDigits (m + k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    exact mem_digits_succ.mpr ⟨_, ih, Or.inl (by rw [pow_succ', mul_assoc])⟩

/-- Layer `j` is the union of the half-open blocks of length `3^j` starting
at `9^j + 3^j*z` for the allowed digit strings `z`. -/
def ternaryCantorLayer (j : ℕ) : Finset ℕ :=
  (ternaryCantorDigits j).biUnion fun z =>
    Ico (9 ^ j + 3 ^ j * z) (9 ^ j + 3 ^ j * z + 3 ^ j)

/-- Take the layers of positive index. -/
def ternaryCantorLayers : Set ℕ := {a | ∃ j : ℕ, 0 < j ∧ a ∈ ternaryCantorLayer j}

theorem mem_ternaryCantorLayer {j a : ℕ} : a ∈ ternaryCantorLayer j ↔
    ∃ z ∈ ternaryCantorDigits j, 9 ^ j + 3 ^ j * z ≤ a ∧ a < 9 ^ j + 3 ^ j * z + 3 ^ j := by
  simp [ternaryCantorLayer]

private theorem layer_bounds {j a : ℕ} (ha : a ∈ ternaryCantorLayer j) :
    9 ^ j ≤ a ∧ a < 2 * 9 ^ j := by
  obtain ⟨z, hz, hlo, hhi⟩ := mem_ternaryCantorLayer.mp ha
  have htop := Nat.mul_le_mul_left (3 ^ j) (Nat.succ_le_of_lt (lt_pow_of_mem_digits hz))
  rw [Nat.mul_succ, ← mul_pow, show 3 * 3 = 9 by rfl] at htop
  omega

/-- Within the scale from `9^j` up to the next power, only layer `j` can contribute. -/
theorem mem_ternaryCantorLayers_iff {j a : ℕ} (hj : 0 < j) (hl : 9 ^ j ≤ a)
    (hr : a < 9 ^ (j + 1)) : a ∈ ternaryCantorLayers ↔ a ∈ ternaryCantorLayer j := by
  refine ⟨?_, fun h => ⟨j, hj, h⟩⟩
  rintro ⟨k, _, hk⟩
  obtain ⟨hkl, hkr⟩ := layer_bounds hk
  rcases lt_trichotomy k j with h | rfl | h
  · have bound := Nat.pow_le_pow_right (by decide : 0 < 9) (Nat.succ_le_of_lt h)
    rw [pow_succ] at bound
    omega
  · exact hk
  · exact (hr.not_ge ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)).trans hkl)).elim

/-- Each of the `2^j` disjoint blocks contributes exactly `3^j` integers. -/
theorem card_ternaryCantorLayer (j : ℕ) : (ternaryCantorLayer j).card = 6 ^ j := by
  let block (p : ℕ) := Ico (9 ^ j + 3 ^ j * p) (9 ^ j + 3 ^ j * p + 3 ^ j)
  have hdisj {p q : ℕ} (hlt : p < q) : Disjoint (block p) (block q) := by
    rw [disjoint_left]
    intro a ha hb
    have h := Nat.mul_le_mul_left (3 ^ j) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at h
    have hupper := (mem_Ico.mp ha).2
    have hlower := (mem_Ico.mp hb).1
    omega
  have hd : (↑(ternaryCantorDigits j) : Set ℕ).PairwiseDisjoint block := by
    intro p _ q _ hpq
    rcases lt_or_gt_of_ne hpq with h | h
    · exact hdisj h
    · exact (hdisj h).symm
  change ((ternaryCantorDigits j).biUnion block).card = _
  rw [card_biUnion hd]
  simp [block, Nat.card_Ico, card_ternaryCantorDigits, ← mul_pow]

/-- Through the last possible point of layer `j`, at least `6^j` positive
integers belong to the union. -/
theorem le_card_ternaryCantorLayers_at_endpoint {j : ℕ} (hj : 0 < j) :
    6 ^ j ≤ ((Ioc 0 (2 * 9 ^ j - 1)).filter (· ∈ ternaryCantorLayers)).card := by
  rw [← card_ternaryCantorLayer]
  apply card_le_card
  intro a ha
  obtain ⟨hl, hr⟩ := layer_bounds ha
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(pow_pos (by decide : 0 < 9) j).trans_le hl, by omega⟩,
    j, hj, ha⟩

/-- The all-zero string alone gives consecutive intervals of arbitrary length. -/
theorem exists_Ico_subset_ternaryCantorLayers (L : ℕ) :
    ∃ u : ℕ, Set.Ico u (u + L) ⊆ ternaryCantorLayers := by
  let j := L + 1
  have hlen : L ≤ 3 ^ j := (Nat.le_succ L).trans (Nat.lt_pow_self (by decide)).le
  refine ⟨9 ^ j, fun a ha => ⟨j, Nat.succ_pos L, mem_ternaryCantorLayer.mpr
    ⟨0, zero_mem_digits j, ?_, ?_⟩⟩⟩
  · simpa using ha.1
  · simpa using ha.2.trans_le (Nat.add_le_add_left hlen (9 ^ j))

theorem upperBuckDensity_ternaryCantorLayers : upperBuckDensity ternaryCantorLayers = 1 :=
  upperBuckDensity_eq_one_of_long_intervals exists_Ico_subset_ternaryCantorLayers

/-- The closed interval for prefix `p` in layer `j`, as a center-radius pair.
For `m ≤ j` it is the closure of the half-open prefix cylinder. -/
noncomputable def ternaryCantorPrefixInterval (j m p : ℕ) : ℝ × ℝ :=
  let w : ℝ := 9 ^ j / 3 ^ m
  (9 ^ j + w * p + w / 2, w / 2)

private theorem prefix_width (m k : ℕ) :
    (9 : ℝ) ^ (m + k) / 3 ^ m = ((3 ^ (m + k) * 3 ^ k : ℕ) : ℝ) := by
  have h : 3 ^ (m + k) * 3 ^ k * 3 ^ m = 9 ^ (m + k) := calc
    _ = 3 ^ (m + k) * (3 ^ m * 3 ^ k) := by ring
    _ = _ := by rw [← pow_add, ← mul_pow]; rfl
  apply (div_eq_iff (by positivity : (3 : ℝ) ^ m ≠ 0)).mpr
  exact_mod_cast h.symm

/-- The `2^m` prefix cylinders in layer `j` each have length `9^j/3^m`. -/
theorem exists_ternaryCantorLayer_prefix_interval {j m a : ℕ} (hmj : m ≤ j)
    (ha : a ∈ ternaryCantorLayer j) : ∃ p ∈ ternaryCantorDigits m,
      |(a : ℝ) - (ternaryCantorPrefixInterval j m p).1| ≤ (ternaryCantorPrefixInterval j m p).2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmj
  obtain ⟨z, hz, hlo, hhi⟩ := mem_ternaryCantorLayer.mp ha
  obtain ⟨p, hp, hpl, hpr⟩ := digits_prefix m k hz
  let b := 9 ^ (m + k)
  let u := 3 ^ (m + k) * 3 ^ k
  have hl : b + u * p ≤ a := by
    dsimp [b, u]
    rw [mul_assoc]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpl) _).trans hlo
  have hr : a < b + u * p + u := calc
    a < b + 3 ^ (m + k) * (z + 1) := by simpa [b, Nat.mul_succ, Nat.add_assoc] using hhi
    _ ≤ b + 3 ^ (m + k) * (3 ^ k * (p + 1)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hpr.succ_le) _
    _ = b + u * p + u := by dsimp [u]; ring
  have hl' : (b : ℝ) + (u : ℝ) * p ≤ a := by exact_mod_cast hl
  have hr' : (a : ℝ) < (b : ℝ) + (u : ℝ) * p + u := by exact_mod_cast hr
  refine ⟨p, hp, ?_⟩
  dsimp only [ternaryCantorPrefixInterval]
  rw [prefix_width]
  change |(a : ℝ) - ((9 : ℝ) ^ (m + k) + (u : ℝ) * p + u / 2)| ≤ u / 2
  have hb : (b : ℝ) = 9 ^ (m + k) := by simp [b]
  rw [← hb]
  exact abs_le.mpr ⟨by linarith only [hl'], by linarith only [hr']⟩

/-- If a layer meets `(X/D, D*X]`, its exponent is among the last
`1 + floor(log₉(2D²))` exponents through `floor(log₉(DX))`. -/
private theorem layer_exponent_offset {X D j : ℕ} (hD : 0 < D) (hX : 0 < X)
    (htop : 9 ^ j ≤ D * X) (hnear : X < 2 * D * 9 ^ j) :
    ∃ i < Nat.log 9 (2 * D ^ 2) + 1, Nat.log 9 (D * X) - i = j := by
  let L := Nat.log 9 (D * X)
  have hj : j ≤ L := Nat.le_log_of_pow_le (by decide) htop
  have hratio : 9 ^ (L - j) < 2 * D ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 9 ^ j)
    calc
      9 ^ j * 9 ^ (L - j) = 9 ^ L := by rw [← pow_add, Nat.add_sub_of_le hj]
      _ ≤ D * X := Nat.pow_log_le_self 9 (Nat.mul_ne_zero hD.ne' hX.ne')
      _ < D * (2 * D * 9 ^ j) := Nat.mul_lt_mul_of_pos_left hnear hD
      _ = 9 ^ j * (2 * D ^ 2) := by ring
  exact ⟨L - j, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hratio.le),
    show L - (L - j) = j by omega⟩

/-- After fixing `D` and the total-radius budget, choose the prefix depth.
The number of relevant layers is bounded independently of `X`, and their
indices are eventually at least this depth. -/
theorem hasSmallTotalRadiusCover_ternaryCantorLayers : HasSmallTotalRadiusCover ternaryCantorLayers := by
  intro D hD δ hδ
  let B := Nat.log 9 (2 * D ^ 2) + 1
  have hBD : 0 < (B : ℝ) * D := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_pos.mpr hD)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hδ hBD) (by norm_num : (2 / 3 : ℝ) < 1)
  refine ⟨B * 2 ^ m, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * D * 9 ^ m), eventually_gt_atTop (0 : ℕ)] with X hlarge hX
  let L := Nat.log 9 (D * X)
  let index := (range B) ×ˢ ternaryCantorDigits m
  let I (ip : ℕ × ℕ) := ternaryCantorPrefixInterval (L - ip.1) m ip.2
  let C := index.image I
  have hc : C.card ≤ B * 2 ^ m := calc
    C.card ≤ index.card := card_image_le
    _ = _ := by simp [index, card_ternaryCantorDigits]
  have hw (ip : ℕ × ℕ) : 0 ≤ (I ip).2 := by dsimp [I, ternaryCantorPrefixInterval]; positivity
  let W := (D : ℝ) * X / 3 ^ m
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hwidth (i : ℕ) : (9 : ℝ) ^ (L - i) / 3 ^ m ≤ W := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.sub_le L i)).trans
      (Nat.pow_log_le_self 9 (Nat.mul_ne_zero hD.ne' hX.ne'))
  refine ⟨C, hc, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨ip, _, rfl⟩ := mem_image.mp hv
    exact hw ip
  · calc
      (∑ v ∈ C, v.2) ≤ ∑ _v ∈ C, W := by
        apply sum_le_sum
        intro v hv
        obtain ⟨ip, _, rfl⟩ := mem_image.mp hv
        dsimp only [I, ternaryCantorPrefixInterval]
        linarith only [hwidth ip.1, hW]
      _ = C.card * W := by simp
      _ ≤ ((B : ℝ) * 2 ^ m) * W :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hW
      _ = ((2 / 3 : ℝ) ^ m * ((B : ℝ) * D)) * X := by dsimp [W]; rw [div_pow]; ring
      _ ≤ δ * X := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hBD).mp hm).le (Nat.cast_nonneg X)
  · rintro a ⟨j, _, ha⟩ hlo hhi
    obtain ⟨hlj, hrj⟩ := layer_bounds ha
    have htop := hlj.trans hhi
    have hnear : X < 2 * D * 9 ^ j := calc
      X < D * a := hlo
      _ ≤ D * (2 * 9 ^ j) := Nat.mul_le_mul_left D hrj.le
      _ = _ := by ring
    have hmj : m ≤ j := by
      by_contra! h
      exact hnear.not_ge ((Nat.mul_le_mul_left (2 * D) (Nat.pow_le_pow_right (by decide) h.le)).trans hlarge)
    obtain ⟨i, hi, hij⟩ := layer_exponent_offset hD hX htop hnear
    obtain ⟨p, hp, hhit⟩ := exists_ternaryCantorLayer_prefix_interval hmj ha
    refine ⟨I (i, p), mem_image_of_mem _ (mem_product.mpr ⟨mem_range.mpr hi, hp⟩), ?_⟩
    simpa only [I, L, hij] using hhit

theorem hasDensity_zero_ternaryCantorLayers : ternaryCantorLayers.HasDensity 0 :=
  hasSmallTotalRadiusCover_ternaryCantorLayers.hasDensity_zero

theorem hasDensity_zero_preimage_ternaryCantorLayers : (s ⁻¹' ternaryCantorLayers).HasDensity 0 :=
  hasSmallTotalRadiusCover_ternaryCantorLayers.preimage_s

/-- At `X = 9^j`, fewer than `2^m` centers miss a prefix representative
even with closed intervals of radius `X/(2*3^m)`. -/
theorem exists_far_ternaryCantorLayers_at_pow {j m : ℕ} (hj : 0 < j) (hmj : m ≤ j)
    (T : Finset ℝ) (hT : T.card < 2 ^ m) :
    ∃ a ∈ ternaryCantorLayers, 9 ^ j < 2 * a ∧ a ≤ 2 * 9 ^ j ∧
      ∀ t ∈ T, (9 : ℝ) ^ j / 3 ^ m / 2 < |(a : ℝ) - t| := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmj
  let u := 3 ^ (m + k) * 3 ^ k
  let P (p : ℕ) := 9 ^ (m + k) + u * p
  have hP {p : ℕ} (hp : p ∈ ternaryCantorDigits m) : P p ∈ ternaryCantorLayer (m + k) := by
    refine mem_ternaryCantorLayer.mpr ⟨3 ^ k * p, digits_append_zeros hp k, ?_, ?_⟩
    · simp [P, u, mul_assoc]
    · simp [P, u, mul_assoc]
  rw [prefix_width m k]
  by_contra! hcover
  have hh (p : ℕ) (hp : p ∈ ternaryCantorDigits m) : ∃ t ∈ T, |(P p : ℝ) - t| ≤ (u : ℝ) / 2 := by
    obtain ⟨hl, hr⟩ := layer_bounds (hP hp)
    have hpos : 0 < 9 ^ (m + k) := pow_pos (by decide) _
    exact hcover (P p) ⟨m + k, hj, hP hp⟩ (by omega) hr.le
  choose! center hmem hdist using hh
  have hinj : Set.InjOn center (↑(ternaryCantorDigits m) : Set ℕ) := by
    intro p hp q hq heq
    have h₁ := abs_le.mp (hdist p hp)
    have h₂ := abs_le.mp (hdist q hq)
    have hPr (n : ℕ) : (P n : ℝ) = (9 : ℝ) ^ (m + k) + (u : ℝ) * n := by simp [P]
    rw [hPr, heq] at h₁
    rw [hPr] at h₂
    have hu : 0 < (u : ℝ) := by dsimp [u]; positivity
    have hpq : (p : ℝ) ≤ q + 1 := by
      apply le_of_mul_le_mul_left (a := (u : ℝ)) _ hu
      rw [mul_add, mul_one]
      linarith only [h₁.2, h₂.1]
    have hqp : (q : ℝ) ≤ p + 1 := by
      apply le_of_mul_le_mul_left (a := (u : ℝ)) _ hu
      rw [mul_add, mul_one]
      linarith only [h₂.2, h₁.1]
    have hpn : p ≤ q + 1 := by exact_mod_cast hpq
    have hqn : q ≤ p + 1 := by exact_mod_cast hqp
    have ep := even_digits hp
    have eq := even_digits hq
    omega
  have hcard := card_le_card_of_injOn center hmem hinj
  rw [card_ternaryCantorDigits] at hcard
  exact hT.not_ge hcard

/-- For each proposed number of centers, one positive relative radius fails
on arbitrarily large scales at `D = 2`, simultaneously for every placement
of the centers. -/
theorem frequently_ternaryCantorLayers_misses_short_cover (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∃ᶠ X : ℕ in atTop, ∀ T : Finset ℝ, T.card ≤ K →
      ∃ a ∈ ternaryCantorLayers, X < 2 * a ∧ a ≤ 2 * X ∧
        ∀ t ∈ T, η * X < |(a : ℝ) - t| := by
  refine ⟨1 / (2 * 3 ^ K), by positivity, frequently_atTop.mpr ?_⟩
  intro N
  let j := max (K + 1) N
  have hj : K < j := (Nat.lt_succ_self K).trans_le (le_max_left ..)
  refine ⟨9 ^ j, (le_max_right (K + 1) N).trans (Nat.lt_pow_self (by decide)).le, ?_⟩
  intro T hT
  obtain ⟨a, ha, hl, hr, hfar⟩ := exists_far_ternaryCantorLayers_at_pow
    (by omega : 0 < j) hj.le T (hT.trans_lt K.lt_two_pow_self)
  refine ⟨a, ha, hl, hr, fun t ht => ?_⟩
  have hw : (1 / (2 * 3 ^ K) : ℝ) * ((9 ^ j : ℕ) : ℝ) = 9 ^ j / 3 ^ K / 2 := by
    push_cast
    ring
  exact hw ▸ hfar t ht

theorem not_hasShortIntervalCover_ternaryCantorLayers : ¬ HasShortIntervalCover ternaryCantorLayers := by
  intro h
  obtain ⟨K, hK⟩ := h 2 (by decide)
  obtain ⟨η, hη, hmiss⟩ := frequently_ternaryCantorLayers_misses_short_cover K
  obtain ⟨X, hfar, T, hT, hcover⟩ := (hmiss.and_eventually (hK η hη)).exists
  obtain ⟨a, ha, hl, hr, hgap⟩ := hfar T hT
  obtain ⟨t, ht, hh⟩ := hcover a ha hl hr
  exact (hgap t ht).not_ge hh

end ErdosSwarm.Erdos955
