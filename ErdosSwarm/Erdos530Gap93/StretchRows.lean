import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap94.StretchRows

/-!
# G3′: stretching the base rows of the 93/100 plan (Erdős #530)

Brief G3′ of `Erdos530Gap93/PLAN.md`: `stretch_rows : BaseRows → AllRows`.

A row is extended by zero to `ℤ` (Gap94's `Stretch.ext`), so `Tc = broad * c` becomes a
convolution with the 383-point window of `broad`, whose sum is `737/1024`. Inserting `h` unit
charges after a node `p` whose radius-191 window is all ones (Gap94's `Stretch.ins`) keeps
every old `Tc`. An inserted node lies at distance at least `384 > 191` from the center, so
its local row is `0`. Its cost is then `737/1024 + (1024/287)·(287/1024)² = 1`. So `rowCost`
rises by exactly `h`, and so does `n - 240β`.

The local row reads the image only through its range test and its depth clipped at `135`,
and only within radius `191` of the center. So for every image center `s′ ≤ n + h` there
is an `s ≤ n` with the same local rows (`img_choice`): `s = s′` near the left end,
`s = s′ - h` near the right end, and `s = 327` when both images are deep.

`stretch_rows` clips the arms `(i, n - i)` at `768`. A long right arm is stretched at the
right shoulder `i + 384`. When both arms are long, the `(768, 768)` base is first stretched
at `1152`, then at the left shoulder `384`, which moves the center.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset
open ErdosSwarm.Erdos530Gap94.Stretch (ext ins stretch ext_of ext_eq ext_out ext_ne_zero ins_le
  ins_mid ins_gt ext_stretch)

namespace Stretch

/-! ## The kernel window -/

theorem broad_far {r : ℕ} (hr : 192 ≤ r) : broad r = 0 := by
  have h1 : 42 - r = 0 := by omega
  have h2 : 108 - r = 0 := by omega
  have h3 : 132 - r = 0 := by omega
  have h4 : 156 - r = 0 := by omega
  have h5 : 192 - r = 0 := by omega
  simp [broad, tents, h1, h2, h3, h4, h5]

theorem K_far {r : ℕ} (hr : 192 ≤ r) : K r = 0 := by
  have h0 : r ≠ 0 := by omega
  simp [K, h0, broad_far hr]

theorem pay_far {r : ℕ} (hr : 192 ≤ r) (t : ℕ) : pay r t = 0 := by
  simp [pay, payNum, hr]

/-- The transfer table reads the depth only through `min t 135`. -/
theorem pay_clip (r t : ℕ) : pay r t = pay r (min t 135) := by
  have e : min (min t 135) 135 = min t 135 := min_eq_left (min_le_right _ _)
  simp only [pay, payNum, e]

/-- One tent of `broad`. -/
noncomputable def tent (k w r : ℕ) : ℝ := ((w * (k - r) : ℕ) : ℝ) / (1024 * (k : ℝ) ^ 2)

theorem broad_eq (r : ℕ) :
    broad r = tent 42 54 r + tent 108 99 r + tent 132 89 r + tent 156 332 r + tent 192 163 r := by
  simp only [broad, tents, tent, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem tent_window {k w : ℕ} (hk : 0 < k)
    (h : ∑ t ∈ range 383, w * (k - Nat.dist 191 t) = w * k ^ 2) :
    ∑ t ∈ range 383, tent k w (Nat.dist 191 t) = w / 1024 := by
  unfold tent
  rw [← sum_div, ← Nat.cast_sum, h]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast
  field_simp

theorem broad_window : ∑ t ∈ range 383, broad (Nat.dist 191 t) = 737 / 1024 := by
  simp only [broad_eq, sum_add_distrib]
  rw [tent_window (by norm_num) (by decide +kernel), tent_window (by norm_num) (by decide +kernel),
    tent_window (by norm_num) (by decide +kernel), tent_window (by norm_num) (by decide +kernel),
    tent_window (by norm_num) (by decide +kernel)]
  norm_num

/-- The `broad` potential of a function on `ℤ`. -/
noncomputable def conv (f : ℤ → ℝ) (u : ℤ) : ℝ :=
  ∑ t ∈ range 383, broad (Nat.dist 191 t) * f (u + t - 191)

theorem tc_eq_conv {n : ℕ} (c : Nodes n → ℝ) (j : Nodes n) :
    ∑ k, broad (Nat.dist j.val k.val) * c k = conv (ext c) j := by
  unfold conv
  symm
  refine Finset.sum_bij_ne_zero
    (fun t _ h => (⟨((j : ℤ) + t - 191).toNat, by
      have := ext_ne_zero (right_ne_zero_of_mul h); omega⟩ : Nodes n))
    (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro t1 _ h1 t2 _ h2 he
    have a1 := ext_ne_zero (right_ne_zero_of_mul h1)
    have a2 := ext_ne_zero (right_ne_zero_of_mul h2)
    simp only [Fin.mk.injEq] at he
    omega
  · intro k _ hk
    have hd : Nat.dist j.val k.val ≤ 191 := by
      by_contra hd
      exact hk (by rw [broad_far (by omega), zero_mul])
    refine ⟨k.val + 191 - j.val, by simp [Nat.dist] at hd ⊢; omega, ?_, ?_⟩
    · have : ((j : ℤ) + ((k.val + 191 - j.val : ℕ) : ℤ) - 191) = (k.val : ℤ) := by
        simp [Nat.dist] at hd; omega
      rw [this, ext_of c k]
      have : Nat.dist 191 (k.val + 191 - j.val) = Nat.dist j.val k.val := by
        simp [Nat.dist]; omega
      rwa [this]
    · ext
      simp [Nat.dist] at hd
      simp only
      omega
  · intro t ht h
    have a := ext_ne_zero (right_ne_zero_of_mul h)
    simp only [mem_range] at ht
    refine congrArg₂ (· * ·) ?_ (ext_eq c a)
    have : Nat.dist 191 t = Nat.dist j.val ((j : ℤ) + t - 191).toNat := by
      unfold Nat.dist; omega
    exact congrArg broad this

/-! ## Inserting unit charges -/

/-- `f` is one within distance 191 of `p`. -/
def UnitNear (f : ℤ → ℝ) (p : ℕ) : Prop :=
  ∀ v : ℤ, (p : ℤ) - 191 ≤ v → v ≤ p + 191 → f v = 1

theorem conv_ins_le {p h : ℕ} {f : ℤ → ℝ} (hf : UnitNear f p) {u : ℤ} (hu : u ≤ p) :
    conv (ins p h f) u = conv f u := by
  unfold conv
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  congr 1
  unfold ins
  split_ifs with h1 h2
  · rfl
  · rw [hf _ (by omega) (by omega)]
  · rw [hf _ (by omega) (by omega), hf _ (by omega) (by omega)]

theorem conv_ins_gt {p h : ℕ} {f : ℤ → ℝ} (hf : UnitNear f p) {u : ℤ} (hu : (p : ℤ) + h < u) :
    conv (ins p h f) u = conv f (u - h) := by
  unfold conv
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  have e : u - h + t - 191 = u + t - 191 - h := by ring
  rw [e]
  congr 1
  unfold ins
  split_ifs with h1 h2
  · rw [hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
  · rw [hf _ (by omega) (by omega)]
  · rfl

theorem conv_ins_mid {p h : ℕ} {f : ℤ → ℝ} (hf : UnitNear f p) {u : ℤ} (h1 : (p : ℤ) < u)
    (h2 : u ≤ p + h) : conv (ins p h f) u = 737 / 1024 := by
  rw [← broad_window]
  unfold conv
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  have e : ins p h f (u + t - 191) = 1 := by
    unfold ins
    split_ifs with h3 h4
    · exact hf _ (by omega) (by omega)
    · rfl
    · exact hf _ (by omega) (by omega)
  rw [e, mul_one]

theorem unitNear_ins {p q h : ℕ} {f : ℤ → ℝ} (hf : UnitNear f q) (hq : q + 191 ≤ p) :
    UnitNear (ins p h f) q := by
  intro v h1 h2
  rw [ins_le (by omega)]
  exact hf v h1 h2

theorem unitNear_of_shoulder {n i p : ℕ} {c : Nodes n → ℝ} (hs : Shoulder i p c)
    (h1 : 191 ≤ p) (h2 : p + 191 ≤ n) : UnitNear (ext c) p := by
  intro v hv1 hv2
  rw [ext_eq c (by omega)]
  exact hs.2 _ (by simp [Nat.dist]; omega)

/-! ## The local row on `ℤ` -/

/-- `localRow` at an integer node. -/
noncomputable def lrow (n i s : ℕ) (u : ℤ) : ℝ :=
  let r := Nat.dist u.toNat i
  let img : ℤ := (s : ℤ) + u - i
  if 0 ≤ img ∧ img ≤ n then 240 * K r + pay r (min i (n - i)) - pay r (depthAt n img)
  else 2 * 240 * K r

theorem localRow_eq {n i s : ℕ} (j : Nodes n) : localRow n i s j = lrow n i s (j.val : ℤ) := by
  simp only [localRow, lrow, Int.toNat_natCast]

theorem lrow_far {n i s : ℕ} {u : ℤ} (hu : 192 ≤ Nat.dist u.toNat i) : lrow n i s u = 0 := by
  simp only [lrow, K_far hu, pay_far hu]
  split_ifs <;> simp

/-- The image test and the clipped image depth agree for every offset of radius below 192. -/
def ImgOK (n s n' s' : ℕ) : Prop :=
  ∀ d : ℤ, -192 < d → d < 192 →
    ((0 ≤ (s : ℤ) + d ∧ (s : ℤ) + d ≤ n) ↔ (0 ≤ (s' : ℤ) + d ∧ (s' : ℤ) + d ≤ n')) ∧
    (0 ≤ (s : ℤ) + d → (s : ℤ) + d ≤ n →
      min (depthAt n ((s : ℤ) + d)) 135 = min (depthAt n' ((s' : ℤ) + d)) 135)

theorem lrow_congr {n i s n' i' s' : ℕ} {u u' : ℤ} (hu : 0 ≤ u) (hu' : 0 ≤ u')
    (hd : u - i = u' - i') (himg : ImgOK n s n' s')
    (hc : min (min i (n - i)) 135 = min (min i' (n' - i')) 135) :
    lrow n i s u = lrow n' i' s' u' := by
  have hr : Nat.dist u.toNat i = Nat.dist u'.toNat i' := by unfold Nat.dist; omega
  by_cases hfar : 192 ≤ Nat.dist u.toNat i
  · rw [lrow_far hfar, lrow_far (hr ▸ hfar)]
  · have hd1 : -192 < u - i := by unfold Nat.dist at hfar; omega
    have hd2 : u - i < 192 := by unfold Nat.dist at hfar; omega
    obtain ⟨hiff, hdep⟩ := himg (u - i) hd1 hd2
    have e1 : (s : ℤ) + u - i = (s : ℤ) + (u - i) := by ring
    have e2 : (s' : ℤ) + u' - i' = (s' : ℤ) + (u - i) := by rw [hd]; ring
    simp only [lrow, e1, e2, hr]
    split_ifs with h1 h2 h2
    · rw [pay_clip _ (min i (n - i)), pay_clip _ (min i' (n' - i')), hc,
        pay_clip _ (depthAt n _), pay_clip _ (depthAt n' _), hdep h1.1 h1.2]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl

/-- For every image center of the stretched row there is one of the base row with the same
image tests and clipped depths. -/
theorem img_choice {n h s' : ℕ} (hn : 653 ≤ n) (hs : s' ≤ n + h) :
    ∃ s ≤ n, ImgOK n s (n + h) s' := by
  by_cases hA : s' + 326 ≤ n
  · refine ⟨s', by omega, fun d h1 h2 => ⟨?_, fun _ _ => ?_⟩⟩
    · omega
    · simp only [depthAt]; omega
  by_cases hB : h + 326 ≤ s'
  · refine ⟨s' - h, by omega, fun d h1 h2 => ⟨?_, fun _ _ => ?_⟩⟩
    · push_cast [show h ≤ s' by omega]; omega
    · simp only [depthAt]; push_cast [show h ≤ s' by omega]; omega
  · refine ⟨327, by omega, fun d h1 h2 => ⟨?_, fun _ _ => ?_⟩⟩
    · push_cast; omega
    · simp only [depthAt]; push_cast; omega

/-! ## The cost of a stretched row -/

/-- The cost of one node: energy and squared shortfall. -/
noncomputable def G (x t l : ℝ) : ℝ := x * t + 1024 / 287 * (max 0 (1 - l / 2 - t)) ^ 2

theorem rowCost_range {n i s : ℕ} (c : Nodes n → ℝ) :
    rowCost n i s c =
      ∑ k ∈ range (n + 1), G (ext c k) (conv (ext c) k) (lrow n i s k) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => G (ext c k) (conv (ext c) k) (lrow n i s k))]
  simp only [rowCost, G, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [ext_of, tc_eq_conv]
  · rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [tc_eq_conv, localRow_eq]

theorem G_unit : G 1 (737 / 1024) 0 = 1 := by
  norm_num [G]

theorem sum_stretch {n p h : ℕ} (hp : p ≤ n) {f : ℤ → ℝ} (hf : UnitNear f p) {L L' : ℤ → ℝ}
    (h1 : ∀ k : ℕ, k ≤ p → L' k = L k) (h2 : ∀ k : ℕ, p < k → k ≤ p + h → L' k = 0)
    (h3 : ∀ k : ℕ, p + h < k → L' k = L ((k : ℤ) - h)) :
    ∑ k ∈ range (n + h + 1), G (ins p h f k) (conv (ins p h f) k) (L' k) =
      (∑ k ∈ range (n + 1), G (f k) (conv f k) (L k)) + h := by
  rw [show n + h + 1 = (p + 1 + h) + (n - p) by omega, show n + 1 = (p + 1) + (n - p) by omega,
    Finset.sum_range_add _ (p + 1 + h) (n - p), Finset.sum_range_add _ (p + 1) h,
    Finset.sum_range_add _ (p + 1) (n - p)]
  have A : ∑ x ∈ range (p + 1), G (ins p h f x) (conv (ins p h f) x) (L' x) =
      ∑ x ∈ range (p + 1), G (f x) (conv f x) (L x) := by
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_range] at hx
    rw [ins_le (by omega), conv_ins_le hf (by omega), h1 x (by omega)]
  have B : ∑ x ∈ range h, G (ins p h f ((p + 1 + x : ℕ) : ℤ))
      (conv (ins p h f) ((p + 1 + x : ℕ) : ℤ)) (L' ((p + 1 + x : ℕ) : ℤ)) = h := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => ?_]
    · simp
    · simp only [mem_range] at hx
      rw [ins_mid (by push_cast; omega) (by push_cast; omega),
        conv_ins_mid hf (by push_cast; omega) (by push_cast; omega), h2 _ (by omega) (by omega),
        G_unit]
  have C : ∑ x ∈ range (n - p), G (ins p h f ((p + 1 + h + x : ℕ) : ℤ))
      (conv (ins p h f) ((p + 1 + h + x : ℕ) : ℤ)) (L' ((p + 1 + h + x : ℕ) : ℤ)) =
      ∑ x ∈ range (n - p), G (f ((p + 1 + x : ℕ) : ℤ)) (conv f ((p + 1 + x : ℕ) : ℤ))
        (L ((p + 1 + x : ℕ) : ℤ)) := by
    refine sum_congr rfl fun x hx => ?_
    have e : ((p + 1 + h + x : ℕ) : ℤ) - h = ((p + 1 + x : ℕ) : ℤ) := by push_cast; ring
    rw [ins_gt (by push_cast; omega), conv_ins_gt hf (by push_cast; omega),
      h3 _ (by omega), e]
  rw [A, B, C]
  ring

/-- Stretching the arm right of the center. -/
theorem cost_stretch_right {n i p h s s' : ℕ} (c : Nodes n → ℝ) (hip : i + 384 ≤ p)
    (hpn : p ≤ n) (hf : UnitNear (ext c) p) (himg : ImgOK n s (n + h) s') :
    rowCost (n + h) i s' (stretch p h c) = rowCost n i s c + h := by
  rw [rowCost_range, rowCost_range, ext_stretch c hpn]
  refine sum_stretch hpn hf (fun k hk => ?_) (fun k hk1 hk2 => ?_) (fun k hk => ?_)
  · exact lrow_congr (by omega) (by omega) rfl (fun d h1 h2 => ⟨(himg d h1 h2).1.symm,
      fun a b => ((himg d h1 h2).2 ((himg d h1 h2).1.mpr ⟨a, b⟩).1
        ((himg d h1 h2).1.mpr ⟨a, b⟩).2).symm⟩) (by omega)
  · exact lrow_far (by simp only [Int.toNat_natCast]; unfold Nat.dist; omega)
  · rw [lrow_far (by simp only [Int.toNat_natCast]; unfold Nat.dist; omega),
      lrow_far (by unfold Nat.dist; omega)]

/-- Stretching the arm left of the center moves the center by `h`. -/
theorem cost_stretch_left {n i p h s s' : ℕ} (c : Nodes n → ℝ) (hip : p + 384 ≤ i)
    (hin : i + 135 ≤ n) (hpn : p ≤ n) (hf : UnitNear (ext c) p) (himg : ImgOK n s (n + h) s') :
    rowCost (n + h) (i + h) s' (stretch p h c) = rowCost n i s c + h := by
  rw [rowCost_range, rowCost_range, ext_stretch c hpn]
  refine sum_stretch hpn hf (fun k hk => ?_) (fun k hk1 hk2 => ?_) (fun k hk => ?_)
  · rw [lrow_far (by simp only [Int.toNat_natCast]; unfold Nat.dist; omega),
      lrow_far (by simp only [Int.toNat_natCast]; unfold Nat.dist; omega)]
  · exact lrow_far (by simp only [Int.toNat_natCast]; unfold Nat.dist; omega)
  · exact lrow_congr (by omega) (by omega) (by push_cast; ring) (fun d h1 h2 =>
      ⟨(himg d h1 h2).1.symm, fun a b => ((himg d h1 h2).2 ((himg d h1 h2).1.mpr ⟨a, b⟩).1
        ((himg d h1 h2).1.mpr ⟨a, b⟩).2).symm⟩) (by omega)

theorem rowOK_of_cost {n n' i i' s s' : ℕ} {c : Nodes n → ℝ} {c' : Nodes n' → ℝ} {h : ℕ}
    (hn : n' = n + h) (hcost : rowCost n' i' s' c' = rowCost n i s c + h) (hc : RowOK n i s c) :
    RowOK n' i' s' c' := by
  unfold RowOK at hc ⊢
  rw [hcost, hn]
  push_cast
  linarith

theorem rowOK_cast {n₁ n₂ i₁ i₂ s : ℕ} (hn : n₁ = n₂) (hi : i₁ = i₂) {c : Nodes n₁ → ℝ}
    (h : RowOK n₁ i₁ s c) : ∃ c' : Nodes n₂ → ℝ, RowOK n₂ i₂ s c' := by
  subst hn hi
  exact ⟨c, h⟩

end Stretch

open Stretch in
/-- G3′. Stretch the base rows to every row. -/
theorem stretch_rows (_hb : BaseRows) : AllRows := by
  intro n i s hn h8 hi hs
  by_cases h1 : n - i ≤ 768
  · obtain ⟨c, hc, -, -⟩ := _hb i (n - i) (by omega) h1 (by omega)
      (Or.inl (by rwa [show i + (n - i) = n by omega])) s (by omega)
    exact rowOK_cast (by omega) rfl hc
  by_cases h2 : i ≤ 768
  · -- stretch the right arm of the `(i, 768)` base at its shoulder `i + 384`
    obtain ⟨s₀, hs₀, himg⟩ := img_choice (n := i + 768) (h := n - i - 768) (by omega)
      (show s ≤ i + 768 + (n - i - 768) by omega)
    obtain ⟨c, hc, hsh, -⟩ := _hb i 768 h2 le_rfl (by omega) (Or.inr rfl) s₀ hs₀
    have hf := unitNear_of_shoulder (hsh rfl) (by omega) (by omega)
    exact rowOK_cast (by omega) rfl (rowOK_of_cost rfl
      (cost_stretch_right c (by omega) (by omega) hf himg) hc)
  · -- stretch the `(768, 768)` base at `1152`, then at the left shoulder `384`
    obtain ⟨s₁, hs₁, himg₁⟩ := img_choice (n := 1536 + (n - i - 768)) (h := i - 768) (by omega)
      (show s ≤ 1536 + (n - i - 768) + (i - 768) by omega)
    obtain ⟨s₀, hs₀, himg₀⟩ := img_choice (n := 1536) (h := n - i - 768) (by omega) hs₁
    obtain ⟨c, hc, hR, hL⟩ := _hb 768 768 le_rfl le_rfl (by omega) (Or.inr rfl) s₀ hs₀
    have hfR : UnitNear (ext c) 1152 := unitNear_of_shoulder (hR rfl) (by omega) (by omega)
    have hfL : UnitNear (ext c) 384 := unitNear_of_shoulder (hL rfl) (by omega) (by omega)
    have hc₁ := rowOK_of_cost rfl (cost_stretch_right c (by omega) (by omega) hfR himg₀) hc
    have hfL₁ : UnitNear (ext (stretch 1152 (n - i - 768) c)) 384 := by
      rw [ext_stretch c (by omega)]
      exact unitNear_ins hfL (by omega)
    have hc₂ := rowOK_of_cost rfl
      (cost_stretch_left (stretch 1152 (n - i - 768) c) (by omega) (by omega) (by omega) hfL₁
        himg₁) hc₁
    exact rowOK_cast (by omega) (by omega) hc₂

end ErdosSwarm.Erdos530Gap93
