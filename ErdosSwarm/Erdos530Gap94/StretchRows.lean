import ErdosSwarm.Erdos530Gap94.GridRows

/-!
# Stretching the base rows for Erdős #530 (brief G3)

Brief G3 of `Erdos530Gap94/PLAN.md`. A row is extended by zero to `ℤ`, so the
kernel potential becomes a convolution with the 371-point window. Inserting `h`
unit charges after a node `p` whose radius-185 window is all ones keeps every old
potential, makes every inserted potential one (the window sums to one) and adds `h`
to the energy. The shift weight vanishes at distance at least 186 from the center,
so its support stays on one side of the cut. Once the row has at least 536 nodes, at
most one endpoint pulse meets that support at any translation, and the new price at
`l` is at most the old price at `l` or `l - h`.

`stretch_rows` clips the arms `(i, n - i)` at 1860. A long right arm is stretched at
the right shoulder `i + 930`. When both arms are long, the `(1860, 1860)` base is
first stretched at `2790`, then at the left shoulder `930`, which moves the center.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset

namespace Stretch

/-- Zero extension of a row to `ℤ`. -/
noncomputable def ext {n : ℕ} (c : Nodes n → ℝ) (u : ℤ) : ℝ :=
  if h : 0 ≤ u ∧ u ≤ n then c ⟨u.toNat, by omega⟩ else 0

/-- The kernel potential of a function on `ℤ`. -/
noncomputable def conv (f : ℤ → ℝ) (u : ℤ) : ℝ :=
  ∑ t ∈ range 371, kg (Nat.dist 185 t) * f (u + t - 185)

theorem kn_eq_zero {r : ℕ} (hr : 186 ≤ r) : kn r = 0 := by
  have h1 : 1 - r = 0 := by omega
  have h2 : 186 - r = 0 := by omega
  simp [kn, h1, h2]

theorem bn_eq_zero {r : ℕ} (hr : 186 ≤ r) : bn r = 0 := by
  have h2 : 186 - r = 0 := by omega
  simp [bn, h2]

theorem kg_eq_zero {r : ℕ} (hr : 186 ≤ r) : kg r = 0 := by
  simp [kg, kn_eq_zero hr]

theorem bg_eq_zero {r : ℕ} (hr : 186 ≤ r) : bg r = 0 := by
  simp [bg, bn_eq_zero hr]

theorem kg_nonneg (r : ℕ) : 0 ≤ kg r := by unfold kg; positivity
theorem bg_nonneg (r : ℕ) : 0 ≤ bg r := by unfold bg; positivity

theorem ext_ne_zero {n : ℕ} {c : Nodes n → ℝ} {u : ℤ} (h : ext c u ≠ 0) :
    0 ≤ u ∧ u ≤ n := by
  unfold ext at h
  split_ifs at h with hu
  · exact hu
  · exact absurd rfl h

theorem ext_of {n : ℕ} (c : Nodes n → ℝ) (j : Nodes n) : ext c j = c j := by
  unfold ext
  rw [dif_pos (by omega)]
  congr 1

theorem ext_eq {n : ℕ} (c : Nodes n → ℝ) {u : ℤ} (hu : 0 ≤ u ∧ u ≤ n) :
    ext c u = c ⟨u.toNat, by omega⟩ := by
  unfold ext
  rw [dif_pos hu]

theorem pot_eq_conv {n : ℕ} (c : Nodes n → ℝ) (j : Nodes n) :
    pot c j = conv (ext c) j := by
  unfold pot conv
  symm
  refine Finset.sum_bij_ne_zero
    (fun t _ h => (⟨((j : ℤ) + t - 185).toNat, by
      have := ext_ne_zero (right_ne_zero_of_mul h); omega⟩ : Nodes n))
    (fun _ _ _ => mem_univ _) ?_ ?_ ?_
  · intro t1 _ h1 t2 _ h2 he
    have a1 := ext_ne_zero (right_ne_zero_of_mul h1)
    have a2 := ext_ne_zero (right_ne_zero_of_mul h2)
    simp only [Fin.mk.injEq] at he
    omega
  · intro k _ hk
    have hd : Nat.dist j.val k.val ≤ 185 := by
      by_contra hd
      exact hk (by rw [kg_eq_zero (by omega), zero_mul])
    refine ⟨k.val + 185 - j.val, by simp [Nat.dist] at hd ⊢; omega, ?_, ?_⟩
    · have : ((j : ℤ) + ((k.val + 185 - j.val : ℕ) : ℤ) - 185) = (k.val : ℤ) := by
        simp [Nat.dist] at hd; omega
      rw [this, ext_of c k]
      have : Nat.dist 185 (k.val + 185 - j.val) = Nat.dist j.val k.val := by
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
    have : Nat.dist 185 t = Nat.dist j.val ((j : ℤ) + t - 185).toNat := by
      unfold Nat.dist; omega
    exact congrArg kg this

theorem kg_window_sum : ∑ t ∈ range 371, kg (Nat.dist 185 t) = 1 := by
  have h : ∑ t ∈ range 371, kn (Nat.dist 185 t) = kernelDen := by decide +kernel
  have hk : (kernelDen : ℝ) ≠ 0 := by norm_num [kernelDen]
  simp only [kg, ← sum_div]
  rw [← Nat.cast_sum, h, div_self hk]

/-- Insert `h` unit charges after position `p`. -/
noncomputable def ins (p h : ℕ) (f : ℤ → ℝ) (u : ℤ) : ℝ :=
  if u ≤ p then f u else if u ≤ p + h then 1 else f (u - h)

/-- `f` is one within distance 185 of `p`. -/
def UnitNear (f : ℤ → ℝ) (p : ℕ) : Prop :=
  ∀ v : ℤ, (p : ℤ) - 185 ≤ v → v ≤ p + 185 → f v = 1

theorem ins_le {p h : ℕ} {f : ℤ → ℝ} {u : ℤ} (hu : u ≤ p) : ins p h f u = f u := by
  unfold ins; rw [if_pos hu]

theorem ins_mid {p h : ℕ} {f : ℤ → ℝ} {u : ℤ} (h1 : (p : ℤ) < u) (h2 : u ≤ p + h) :
    ins p h f u = 1 := by
  unfold ins; rw [if_neg (by omega), if_pos h2]

theorem ins_gt {p h : ℕ} {f : ℤ → ℝ} {u : ℤ} (hu : (p : ℤ) + h < u) :
    ins p h f u = f (u - h) := by
  unfold ins; rw [if_neg (by omega), if_neg (by omega)]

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
  have e : u - h + t - 185 = u + t - 185 - h := by ring
  rw [e]
  congr 1
  unfold ins
  split_ifs with h1 h2
  · rw [hf _ (by omega) (by omega), hf _ (by omega) (by omega)]
  · rw [hf _ (by omega) (by omega)]
  · rfl

theorem conv_ins_mid {p h : ℕ} {f : ℤ → ℝ} (hf : UnitNear f p) {u : ℤ} (h1 : (p : ℤ) < u)
    (h2 : u ≤ p + h) : conv (ins p h f) u = 1 := by
  rw [← kg_window_sum]
  unfold conv
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_range] at ht
  have e : ins p h f (u + t - 185) = 1 := by
    unfold ins
    split_ifs with h3 h4
    · exact hf _ (by omega) (by omega)
    · rfl
    · exact hf _ (by omega) (by omega)
  rw [e, mul_one]

/-- The stretched row. -/
noncomputable def stretch {n : ℕ} (p h : ℕ) (c : Nodes n → ℝ) : Nodes (n + h) → ℝ :=
  fun j => ins p h (ext c) j

theorem ext_out {n : ℕ} (c : Nodes n → ℝ) {u : ℤ} (hu : ¬ (0 ≤ u ∧ u ≤ n)) : ext c u = 0 := by
  unfold ext; rw [dif_neg hu]

theorem ext_stretch {n p h : ℕ} (c : Nodes n → ℝ) (hp : p ≤ n) :
    ext (stretch p h c) = ins p h (ext c) := by
  funext u
  by_cases hu : 0 ≤ u ∧ u ≤ ((n + h : ℕ) : ℤ)
  · rw [ext_eq _ hu]
    unfold stretch
    have : (((⟨u.toNat, by omega⟩ : Nodes (n + h)) : ℕ) : ℤ) = u := by simp; omega
    rw [this]
  · rw [ext_out _ hu]
    push_cast at hu
    by_cases h0 : u < 0
    · rw [ins_le (by omega), ext_out _ (by omega)]
    · rw [ins_gt (by omega), ext_out _ (by omega)]

theorem energy_range {n : ℕ} (c : Nodes n → ℝ) :
    ∑ j, c j * pot c j = ∑ k ∈ range (n + 1), ext c k * conv (ext c) k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ext c k * conv (ext c) k)]
  refine sum_congr rfl fun j _ => ?_
  rw [pot_eq_conv, ext_of]

theorem energy_stretch {n p h : ℕ} (c : Nodes n → ℝ) (hp : p ≤ n) (hf : UnitNear (ext c) p) :
    ∑ j, stretch p h c j * pot (stretch p h c) j = (∑ j, c j * pot c j) + h := by
  rw [energy_range, energy_range, ext_stretch c hp]
  rw [show n + h + 1 = (p + 1 + h) + (n - p) by omega, show n + 1 = (p + 1) + (n - p) by omega,
    Finset.sum_range_add _ (p + 1 + h) (n - p), Finset.sum_range_add _ (p + 1) h,
    Finset.sum_range_add _ (p + 1) (n - p)]
  have A : ∑ x ∈ range (p + 1), ins p h (ext c) x * conv (ins p h (ext c)) x =
      ∑ x ∈ range (p + 1), ext c x * conv (ext c) x := by
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_range] at hx
    rw [ins_le (by omega), conv_ins_le hf (by omega)]
  have B : ∑ x ∈ range h, ins p h (ext c) ((p + 1 + x : ℕ) : ℤ) *
      conv (ins p h (ext c)) ((p + 1 + x : ℕ) : ℤ) = h := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun x hx => ?_]
    · simp
    · simp only [mem_range] at hx
      rw [ins_mid (by push_cast; omega) (by push_cast; omega),
        conv_ins_mid hf (by push_cast; omega) (by push_cast; omega), mul_one]
  have C : ∑ x ∈ range (n - p), ins p h (ext c) ((p + 1 + h + x : ℕ) : ℤ) *
      conv (ins p h (ext c)) ((p + 1 + h + x : ℕ) : ℤ) =
      ∑ x ∈ range (n - p), ext c ((p + 1 + x : ℕ) : ℤ) * conv (ext c) ((p + 1 + x : ℕ) : ℤ) := by
    refine sum_congr rfl fun x hx => ?_
    have e : ((p + 1 + h + x : ℕ) : ℤ) - h = ((p + 1 + x : ℕ) : ℤ) := by push_cast; ring
    rw [ins_gt (by push_cast; omega), conv_ins_gt hf (by push_cast; omega), e]
  rw [A, B, C]
  ring

theorem pulse_ne_zero {u : ℤ} (h : pulse u ≠ 0) : -2 ≤ u ∧ u < 82 := by
  unfold pulse at h
  split_ifs at h with hu
  · exact hu
  · exact absurd rfl h

/-- The two endpoint pulses never meet the support of `bg` about one center
once the row has at least 536 nodes. -/
theorem shift_choice {n h i : ℕ} (hn : 536 ≤ n + h) (L : ℤ) :
    (∀ k : ℕ, Nat.dist k i ≤ 185 → pulse ((n : ℤ) - (k + (L - h)) - 2) = 0) ∨
      (∀ k : ℕ, Nat.dist k i ≤ 185 → pulse ((k : ℤ) + L) = 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨k1, h1, p1⟩, ⟨k2, h2, p2⟩⟩ := hc
  have q1 := pulse_ne_zero p1
  have q2 := pulse_ne_zero p2
  unfold Nat.dist at h1 h2
  omega

/-- One summand of the shift price. -/
noncomputable def term (w x : ℝ) : ℝ := w * x + 256 * w ^ 2

theorem term_mono {w w' x : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w') (h : w' ≤ w) :
    term w' x ≤ term w x := by
  unfold term
  have := mul_le_mul_of_nonneg_right h hx
  nlinarith

theorem term_zero (x : ℝ) : term 0 x = 0 := by simp [term]

theorem price_range {n : ℕ} (i : ℕ) (c : Nodes n → ℝ) (l : ℤ) :
    ∑ j, (shiftWeight i j l * c j + 256 * shiftWeight i j l ^ 2) =
      ∑ k ∈ range (n + 1),
        term (bg (Nat.dist k i) * envelope n ((k : ℤ) + l) / 82 ^ 2) (ext c k) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun k : ℕ => term (bg (Nat.dist k i) * envelope n ((k : ℤ) + l) / 82 ^ 2) (ext c k))]
  refine sum_congr rfl fun j _ => ?_
  rw [ext_of, term, shiftWeight]

theorem ext_nonneg {n : ℕ} {c : Nodes n → ℝ} (hc : ∀ j, 0 ≤ c j) (u : ℤ) : 0 ≤ ext c u := by
  unfold ext; split_ifs
  · exact hc _
  · exact le_refl _

theorem ins_nonneg {p h : ℕ} {f : ℤ → ℝ} (hf : ∀ u, 0 ≤ f u) (u : ℤ) : 0 ≤ ins p h f u := by
  unfold ins; split_ifs
  · exact hf _
  · exact zero_le_one
  · exact hf _

theorem centerWeight_eq_zero {i : ℕ} (hi : 81 ≤ i) : centerWeight i = 0 := by
  have : 81 - i = 0 := by omega
  simp [centerWeight, this]

theorem unitNear_of_shoulder {n i p : ℕ} {c : Nodes n → ℝ} (hs : Shoulder i p c)
    (h1 : 185 ≤ p) (h2 : p + 185 ≤ n) : UnitNear (ext c) p := by
  intro v hv1 hv2
  rw [ext_eq c (by omega)]
  exact (hs ⟨v.toNat, by omega⟩ (by simp only; unfold Nat.dist; omega)).1

theorem envelope_right {n h : ℕ} {i : ℕ} {l : ℤ}
    (hA : ∀ k : ℕ, Nat.dist k i ≤ 185 → pulse ((n : ℤ) - (k + (l - h)) - 2) = 0)
    {k : ℕ} (hk : Nat.dist k i ≤ 185) :
    (envelope (n + h) ((k : ℤ) + l) : ℝ) ≤ envelope n ((k : ℤ) + l) := by
  have e : ((n + h : ℕ) : ℤ) - ((k : ℤ) + l) - 2 = (n : ℤ) - (k + (l - h)) - 2 := by
    push_cast; ring
  unfold envelope
  rw [e, hA k hk]
  exact_mod_cast Nat.le_add_right _ _

theorem envelope_left {n h : ℕ} {i : ℕ} {l : ℤ}
    (hB : ∀ k : ℕ, Nat.dist k i ≤ 185 → pulse ((k : ℤ) + l) = 0)
    {k : ℕ} (hk : Nat.dist k i ≤ 185) :
    (envelope (n + h) ((k : ℤ) + l) : ℝ) ≤ envelope n ((k : ℤ) + (l - h)) := by
  have e : ((n + h : ℕ) : ℤ) - ((k : ℤ) + l) - 2 = (n : ℤ) - (k + (l - h)) - 2 := by
    push_cast; ring
  unfold envelope
  rw [e, hB k hk, zero_add]
  exact_mod_cast Nat.le_add_left _ _

theorem weight_mono {i k : ℕ} {e e' : ℝ}
    (h : Nat.dist k i ≤ 185 → e' ≤ e) :
    bg (Nat.dist k i) * e' / 82 ^ 2 ≤ bg (Nat.dist k i) * e / 82 ^ 2 := by
  by_cases hk : Nat.dist k i ≤ 185
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h hk) (bg_nonneg _))
      (by positivity)
  · rw [bg_eq_zero (by omega)]; simp

/-- Inserting unit charges right of the center does not raise the shift price
above the old price at the shift `L`. -/
theorem price_stretch_right {n i p h : ℕ} {c : Nodes n → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hp1 : i + 186 ≤ p) (hp2 : p ≤ n) (l L : ℤ)
    (he : ∀ k : ℕ, Nat.dist k i ≤ 185 →
      (envelope (n + h) ((k : ℤ) + l) : ℝ) ≤ envelope n ((k : ℤ) + L)) :
    ∑ j, (shiftWeight i j l * stretch p h c j + 256 * shiftWeight i j l ^ 2) ≤
      ∑ j, (shiftWeight i j L * c j + 256 * shiftWeight i j L ^ 2) := by
  rw [price_range, price_range, ext_stretch c hp2,
    show n + h + 1 = (p + 1) + (n + h - p) by omega, Finset.sum_range_add _ (p + 1) (n + h - p),
    show n + 1 = (p + 1) + (n - p) by omega, Finset.sum_range_add _ (p + 1) (n - p)]
  have t1 : ∑ x ∈ range (n + h - p), term (bg (Nat.dist (p + 1 + x) i) *
      envelope (n + h) (((p + 1 + x : ℕ) : ℤ) + l) / 82 ^ 2)
        (ins p h (ext c) ((p + 1 + x : ℕ) : ℤ)) = 0 :=
    sum_eq_zero fun x _ => by
      rw [bg_eq_zero (by unfold Nat.dist; omega), zero_mul, zero_div, term_zero]
  have t2 : ∑ x ∈ range (n - p), term (bg (Nat.dist (p + 1 + x) i) *
      envelope n (((p + 1 + x : ℕ) : ℤ) + L) / 82 ^ 2) (ext c ((p + 1 + x : ℕ) : ℤ)) = 0 :=
    sum_eq_zero fun x _ => by
      rw [bg_eq_zero (by unfold Nat.dist; omega), zero_mul, zero_div, term_zero]
  rw [t1, t2, add_zero, add_zero]
  refine sum_le_sum fun k hk => ?_
  simp only [mem_range] at hk
  rw [ins_le (by omega)]
  exact term_mono (ext_nonneg hc _) (by have := bg_nonneg (Nat.dist k i); positivity)
    (weight_mono (he k))

theorem rowOK_stretch_right {n i p h : ℕ} {c : Nodes n → ℝ} (hrow : RowOK n i c)
    (hs : Shoulder i p c) (hp1 : i + 186 ≤ p) (hp2 : p + 186 ≤ n) (hn : 536 ≤ n + h) :
    RowOK (n + h) i (stretch p h c) := by
  have hu : UnitNear (ext c) p := unitNear_of_shoulder hs (by omega) (by omega)
  have hpn : p ≤ n := by omega
  obtain ⟨hc0, hpot, hpr⟩ := hrow
  refine ⟨fun j => ins_nonneg (ext_nonneg hc0) _, fun j => ?_, fun l => ?_⟩
  · rw [pot_eq_conv, ext_stretch c hpn]
    have hnn : 0 ≤ 160 * (kg (Nat.dist j.val i) + centerWeight i * bg (Nat.dist j.val i)) := by
      have := kg_nonneg (Nat.dist j.val i)
      have := bg_nonneg (Nat.dist j.val i)
      have : 0 ≤ centerWeight i := by unfold centerWeight; positivity
      positivity
    rcases lt_or_ge p j.val with hj | hj
    · rcases lt_or_ge (p + h) j.val with hj' | hj'
      · rw [conv_ins_gt hu (by omega)]
        have hk := hpot ⟨j.val - h, by omega⟩
        have e : conv (ext c) ((j.val : ℤ) - h) = pot c ⟨j.val - h, by omega⟩ := by
          rw [pot_eq_conv]; congr 1; simp only; omega
        rw [e]
        simp only at hk
        rw [kg_eq_zero (r := Nat.dist (j.val - h) i) (by unfold Nat.dist; omega),
          bg_eq_zero (r := Nat.dist (j.val - h) i) (by unfold Nat.dist; omega)] at hk
        rw [kg_eq_zero (by unfold Nat.dist; omega), bg_eq_zero (by unfold Nat.dist; omega)]
        simpa using hk
      · rw [conv_ins_mid hu (by omega) (by omega)]
        linarith
    · rw [conv_ins_le hu (by omega)]
      have hk := hpot ⟨j.val, by omega⟩
      have e := pot_eq_conv c ⟨j.val, by omega⟩
      simp only at e
      rw [← e]
      exact hk
  · rw [energy_stretch c hpn hu]
    have key : ∃ L : ℤ, ∀ k : ℕ, Nat.dist k i ≤ 185 →
        (envelope (n + h) ((k : ℤ) + l) : ℝ) ≤ envelope n ((k : ℤ) + L) := by
      rcases shift_choice (n := n) (h := h) (i := i) hn l with hA | hB
      · exact ⟨l, fun k hk => envelope_right hA hk⟩
      · exact ⟨l - h, fun k hk => envelope_left hB hk⟩
    obtain ⟨L, hL⟩ := key
    have h1 := price_stretch_right (h := h) hc0 hp1 hpn l L hL
    have h2 := hpr L
    push_cast
    rw [add_div]
    linarith

/-- Inserting unit charges left of the center moves the center by `h`. -/
theorem price_stretch_left {n i p h : ℕ} {c : Nodes n → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hp1 : p + 186 ≤ i) (hp2 : p ≤ n) (l L : ℤ)
    (he : ∀ k : ℕ, Nat.dist k i ≤ 185 →
      (envelope (n + h) ((k : ℤ) + (l + h)) : ℝ) ≤ envelope n ((k : ℤ) + L)) :
    ∑ j, (shiftWeight (i + h) j l * stretch p h c j + 256 * shiftWeight (i + h) j l ^ 2) ≤
      ∑ j, (shiftWeight i j L * c j + 256 * shiftWeight i j L ^ 2) := by
  rw [price_range, price_range, ext_stretch c hp2,
    show n + h + 1 = (p + 1 + h) + (n - p) by omega, Finset.sum_range_add _ (p + 1 + h) (n - p),
    show n + 1 = (p + 1) + (n - p) by omega, Finset.sum_range_add _ (p + 1) (n - p)]
  have t1 : ∑ x ∈ range (p + 1 + h), term (bg (Nat.dist x (i + h)) *
      envelope (n + h) ((x : ℤ) + l) / 82 ^ 2) (ins p h (ext c) x) = 0 :=
    sum_eq_zero fun x hx => by
      simp only [mem_range] at hx
      rw [bg_eq_zero (by unfold Nat.dist; omega), zero_mul, zero_div, term_zero]
  have t2 : ∑ x ∈ range (p + 1), term (bg (Nat.dist x i) *
      envelope n ((x : ℤ) + L) / 82 ^ 2) (ext c x) = 0 :=
    sum_eq_zero fun x hx => by
      simp only [mem_range] at hx
      rw [bg_eq_zero (by unfold Nat.dist; omega), zero_mul, zero_div, term_zero]
  rw [t1, t2, zero_add, zero_add]
  refine sum_le_sum fun x hx => ?_
  have e1 : Nat.dist (p + 1 + h + x) (i + h) = Nat.dist (p + 1 + x) i := by
    unfold Nat.dist; omega
  have e2 : ((p + 1 + h + x : ℕ) : ℤ) + l = ((p + 1 + x : ℕ) : ℤ) + (l + h) := by
    push_cast; ring
  have e3 : ((p + 1 + h + x : ℕ) : ℤ) - h = ((p + 1 + x : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, ins_gt (by push_cast; omega), e3]
  exact term_mono (ext_nonneg hc _) (by have := bg_nonneg (Nat.dist (p + 1 + x) i); positivity)
    (weight_mono (he _))

theorem rowOK_stretch_left {n i p h : ℕ} {c : Nodes n → ℝ} (hrow : RowOK n i c)
    (hs : Shoulder i p c) (hp0 : 185 ≤ p) (hp1 : p + 186 ≤ i) (hi : i ≤ n)
    (hn : 536 ≤ n + h) :
    RowOK (n + h) (i + h) (stretch p h c) := by
  have hu : UnitNear (ext c) p := unitNear_of_shoulder hs hp0 (by omega)
  have hpn : p ≤ n := by omega
  have hw : centerWeight (i + h) = centerWeight i := by
    rw [centerWeight_eq_zero (by omega), centerWeight_eq_zero (by omega)]
  obtain ⟨hc0, hpot, hpr⟩ := hrow
  refine ⟨fun j => ins_nonneg (ext_nonneg hc0) _, fun j => ?_, fun l => ?_⟩
  · rw [pot_eq_conv, ext_stretch c hpn]
    have hnn : 0 ≤ 160 * (kg (Nat.dist j.val (i + h)) +
        centerWeight (i + h) * bg (Nat.dist j.val (i + h))) := by
      have := kg_nonneg (Nat.dist j.val (i + h))
      have := bg_nonneg (Nat.dist j.val (i + h))
      have : 0 ≤ centerWeight (i + h) := by unfold centerWeight; positivity
      positivity
    rcases lt_or_ge p j.val with hj | hj
    · rcases lt_or_ge (p + h) j.val with hj' | hj'
      · rw [conv_ins_gt hu (by omega)]
        have hk := hpot ⟨j.val - h, by omega⟩
        have e : conv (ext c) ((j.val : ℤ) - h) = pot c ⟨j.val - h, by omega⟩ := by
          rw [pot_eq_conv]; congr 1; simp only; omega
        rw [e, hw]
        simp only at hk
        have ed : Nat.dist j.val (i + h) = Nat.dist (j.val - h) i := by unfold Nat.dist; omega
        rw [ed]
        exact hk
      · rw [conv_ins_mid hu (by omega) (by omega)]
        linarith
    · rw [conv_ins_le hu (by omega)]
      have hk := hpot ⟨j.val, by omega⟩
      have e := pot_eq_conv c ⟨j.val, by omega⟩
      simp only at e
      rw [← e]
      simp only at hk
      rw [kg_eq_zero (r := Nat.dist j.val i) (by unfold Nat.dist; omega),
        bg_eq_zero (r := Nat.dist j.val i) (by unfold Nat.dist; omega)] at hk
      rw [kg_eq_zero (by unfold Nat.dist; omega), bg_eq_zero (by unfold Nat.dist; omega)]
      simpa using hk
  · rw [energy_stretch c hpn hu]
    have key : ∃ L : ℤ, ∀ k : ℕ, Nat.dist k i ≤ 185 →
        (envelope (n + h) ((k : ℤ) + (l + h)) : ℝ) ≤ envelope n ((k : ℤ) + L) := by
      rcases shift_choice (n := n) (h := h) (i := i) hn (l + h) with hA | hB
      · exact ⟨l + h, fun k hk => envelope_right hA hk⟩
      · exact ⟨l + h - h, fun k hk => envelope_left hB hk⟩
    obtain ⟨L, hL⟩ := key
    have h1 := price_stretch_left (h := h) hc0 hp1 hpn l L hL
    have h2 := hpr L
    push_cast
    rw [add_div]
    linarith

theorem shoulder_stretch {n i q p h : ℕ} {c : Nodes n → ℝ} (hs : Shoulder i q c)
    (hq : q + 186 ≤ p) (hp : p ≤ n) : Shoulder i q (stretch p h c) := by
  intro j hj
  have hjn : j.val ≤ p := by unfold Nat.dist at hj; omega
  obtain ⟨h1, h2⟩ := hs ⟨j.val, by omega⟩ hj
  refine ⟨?_, h2⟩
  unfold stretch
  rw [ins_le (by omega)]
  have e := ext_of c ⟨j.val, by omega⟩
  simp only at e
  rw [e]
  exact h1

theorem rowOK_cast {n₁ n₂ i₁ i₂ : ℕ} (hn : n₁ = n₂) (hi : i₁ = i₂)
    (h : ∃ c : Nodes n₁ → ℝ, RowOK n₁ i₁ c) : ∃ c : Nodes n₂ → ℝ, RowOK n₂ i₂ c := by
  subst hn hi
  exact h

end Stretch

open Stretch in
/-- G3. Stretch the base rows to every row. -/
theorem stretch_rows (_hb : BaseRows) (_hd : type_of% @row_of_integer) : AllRows := by
  intro n i hn h4 hi
  by_cases h1 : n - i ≤ 1860
  · have e : i + (n - i) = n := by omega
    obtain ⟨D, c, hD, hr, -, -⟩ := _hb i (n - i) (by omega) h1 (by omega) (Or.inl (by omega))
    exact rowOK_cast e rfl ⟨_, _hd (by omega) hD hr⟩
  · by_cases h2 : i < 1860
    · obtain ⟨D, c, hD, hr, hsh, -⟩ := _hb i 1860 (by omega) le_rfl (by omega) (Or.inr rfl)
      have hrow := _hd (by omega) hD hr
      have r := rowOK_stretch_right (h := n - i - 1860) hrow (hsh rfl) (by omega) (by omega)
        (by omega)
      exact rowOK_cast (by omega) rfl ⟨_, r⟩
    · obtain ⟨D, c, hD, hr, hsR, hsL⟩ := _hb 1860 1860 le_rfl le_rfl (by norm_num) (Or.inr rfl)
      have hrow := _hd (by norm_num) hD hr
      have r1 := rowOK_stretch_right (h := n - i - 1860) hrow (hsR rfl) (by norm_num)
        (by norm_num) (by omega)
      have s1 := shoulder_stretch (p := 1860 + 930) (h := n - i - 1860) (hsL rfl) (by norm_num) (by norm_num)
      have r2 := rowOK_stretch_left (h := i - 1860) r1 s1 (by norm_num) (by norm_num) (by omega)
        (by omega)
      exact rowOK_cast (by omega) (by omega) ⟨_, r2⟩

end ErdosSwarm.Erdos530Gap94
