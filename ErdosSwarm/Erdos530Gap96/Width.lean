import ErdosSwarm.Erdos530Gap96.Energy
import ErdosSwarm.Erdos530Gap96.RepBounds
import ErdosSwarm.Erdos530Gap96.Refined
import ErdosSwarm.Erdos530Gap96.WidthError
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# The terminal width of the 24/25 plan (brief W7), from W3 and W5

`Erdos530Gap96/PLAN.md`, W7, and `upper-deletion-sharper/NOTES.md` §4 (Corollary, terminal
width) at the finite parameters of §5. For `λ ∈ [1/1000, 2/25]` with
`α(G[U]) ≥ (1 − λ − f)·√M`, suppose `|U| ≥ α + (25/2)λ√M`. Put `R = ⌈12/λ⌉/12`, let `S` be
a maximum independent set and `B` a set of `⌈(25/2)√M/R⌉` outsiders. W1, W3 (with
`H = packScale √M`), W4 and W6 bound the left side of (8) by `R + 4/10⁴`; the average of W5
over `B` bounds it below by `R + 1/50 − 2(σ/12 + 1000f)`. This is a contradiction.

W3 (`distance_packing`) and W5 (`two_tent`) enter as the hypotheses `DistancePacking96` and
`TwoTent96`: the statements of `Plan.lean` with their binders made explicit. Lean-checked;
conditional on those two.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap78 (exists_indep_card_eq)

noncomputable section

set_option exponentiation.threshold 1024

open scoped Classical in
/-- The statement of W3 (`distance_packing` in `Plan.lean`), as a hypothesis. -/
def DistancePacking96 : Prop :=
  ∀ {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ} {H : ℝ}
    (_hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (_hU : U ⊆ host M)
    (_hn : (U.card : ℝ) ≤ width * Real.sqrt M) (_hS : S ⊆ U) (_hind : G.IsIndepSet (S : Set ℕ))
    (_hB : B ⊆ U \ S) (_hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (_hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    (_hH : 1 ≤ H) (_hBJ : 2 * (B.card : ℝ) * multBound (Real.sqrt M) ≤ H ^ 2),
    ∃ Good ⊆ B ×ˢ S,
      (((B ×ˢ S) \ Good).card : ℝ) ≤
          8 * (B.card : ℝ) ^ 2 * multBound (Real.sqrt M) * S.card / H ^ 2 +
          B.card * level96 * (1 + 300 * multBound (Real.sqrt M) + 8 * H) +
          48 * progBound (Real.sqrt M) + 100 * quadBound (Real.sqrt M) ∧
      ∀ d, 0 < d →
        (Good.filter fun p => Nat.dist p.1 p.2 = d).card ≤ if 0 < diffCount S d then 0 else 2

/-- The statement of W5 (`two_tent` in `Plan.lean`), as a hypothesis. -/
def TwoTent96 : Prop :=
  ∀ (n : ℕ) (_hn : 150 ≤ n) (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (_hw : 0 ≤ w)
    (_hy : ∀ a ∈ S, y a ∈ Set.Icc (0 : ℝ) (n / 12)) {z : ℝ}
    (_hz : z ∈ Set.Icc (0 : ℝ) (n / 12)),
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) + 25 / 2 * w * ∑ a ∈ S, W96 (z - y a)

/-- `R = ⌈12/λ⌉/12` for `λ ∈ [1/1000, 2/25]`: `150 ≤ 12R`, `R ≤ 1000` and
`1 ≤ Rλ ≤ 1 + λ/12`. -/
theorem grid_scale_bounds {lam : ℝ} (hlam0 : 1 / 1000 ≤ lam) (hlam1 : lam ≤ sigma) :
    150 ≤ ⌈12 / lam⌉₊ ∧ ((⌈12 / lam⌉₊ : ℕ) : ℝ) / 12 ≤ 1000 ∧
      1 ≤ ((⌈12 / lam⌉₊ : ℕ) : ℝ) / 12 * lam ∧
      ((⌈12 / lam⌉₊ : ℕ) : ℝ) / 12 * lam ≤ 1 + lam / 12 := by
  have hl0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam0
  have hσ : lam ≤ 2 / 25 := by simpa [sigma] using hlam1
  have hc1 : 12 / lam ≤ (⌈12 / lam⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈12 / lam⌉₊ : ℝ) < 12 / lam + 1 := Nat.ceil_lt_add_one (by positivity)
  have h150 : (150 : ℝ) ≤ 12 / lam := by
    rw [le_div_iff₀ hl0]; linarith
  have h12000 : 12 / lam ≤ 12000 := by
    rw [div_le_iff₀ hl0]; linarith
  have hmul1 : 12 / lam * lam = 12 := div_mul_cancel₀ 12 hl0.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (150 : ℝ) ≤ (⌈12 / lam⌉₊ : ℝ) by linarith)
  · have : (⌈12 / lam⌉₊ : ℝ) ≤ 12000 := by
      have h := Nat.ceil_le_ceil h12000
      have h' : ⌈(12000 : ℝ)⌉₊ = 12000 := by norm_num
      rw [h'] at h
      exact_mod_cast h
    linarith
  · have := mul_le_mul_of_nonneg_right hc1 hl0.le
    rw [hmul1] at this
    linarith
  · have := mul_le_mul_of_nonneg_right hc2.le hl0.le
    rw [add_mul, hmul1, one_mul] at this
    linarith

/-- The upper error of (8) at the parameters of W7 is at most the expression of W6 (12). -/
theorem energy_error_le {m R B S J H L P Q V W0 A : ℝ} (hm : 0 < m) (hR : 0 < R)
    (hB0 : 0 ≤ B) (hBR : B * R ≤ 14 * m) (hS0 : 0 ≤ S) (hS2 : S ≤ 2 * m) (hSA : S ≤ A * m)
    (hJ : 0 ≤ J) (hH : 0 < H) (hL : 0 ≤ L) (hW0 : 0 ≤ W0) (_hX : 0 ≤ 1 + 300 * J + 8 * H) :
    R ^ 2 * W0 / m ^ 2 * (8 * B ^ 2 * J * S / H ^ 2 + B * L * (1 + 300 * J + 8 * H) +
        48 * P + 100 * Q + 2 * V + S) ≤
      W0 * (3136 * m * J / H ^ 2 + 14 * R * L / m * (1 + 300 * J + 8 * H) +
        R ^ 2 / m ^ 2 * (48 * P + 100 * Q + 2 * V + A * m)) := by
  have t1 : R ^ 2 / m ^ 2 * (8 * B ^ 2 * J * S / H ^ 2) ≤ 3136 * m * J / H ^ 2 := by
    have e : R ^ 2 / m ^ 2 * (8 * B ^ 2 * J * S / H ^ 2) =
        8 * (B * R) ^ 2 * (J * S) / (m ^ 2 * H ^ 2) := by
      field_simp
    have e2 : 3136 * m * J / H ^ 2 = 8 * (14 * m) ^ 2 * (J * (2 * m)) / (m ^ 2 * H ^ 2) := by
      field_simp
      ring
    rw [e, e2]
    have hBR0 : 0 ≤ B * R := mul_nonneg hB0 hR.le
    gcongr
  have t2 : R ^ 2 / m ^ 2 * (B * L * (1 + 300 * J + 8 * H)) ≤
      14 * R * L / m * (1 + 300 * J + 8 * H) := by
    have e : R ^ 2 / m ^ 2 * (B * L * (1 + 300 * J + 8 * H)) =
        (B * R) * (R * L * (1 + 300 * J + 8 * H)) / m ^ 2 := by
      field_simp
    have e2 : 14 * R * L / m * (1 + 300 * J + 8 * H) =
        (14 * m) * (R * L * (1 + 300 * J + 8 * H)) / m ^ 2 := by
      field_simp
    rw [e, e2]
    gcongr
  have t3 : R ^ 2 / m ^ 2 * (48 * P + 100 * Q + 2 * V + S) ≤
      R ^ 2 / m ^ 2 * (48 * P + 100 * Q + 2 * V + A * m) := by
    gcongr
  have e : R ^ 2 * W0 / m ^ 2 * (8 * B ^ 2 * J * S / H ^ 2 + B * L * (1 + 300 * J + 8 * H) +
        48 * P + 100 * Q + 2 * V + S) =
      W0 * (R ^ 2 / m ^ 2 * (8 * B ^ 2 * J * S / H ^ 2) +
        R ^ 2 / m ^ 2 * (B * L * (1 + 300 * J + 8 * H)) +
        R ^ 2 / m ^ 2 * (48 * P + 100 * Q + 2 * V + S)) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hW0
  linarith

open scoped Classical in
/-- **W7**, conditional on W3 and W5: the terminal width `|U| < α + (25/2)λ√M`. -/
theorem graph_width_96_of_parts (hW3 : DistancePacking96) (hW5 : TwoTent96)
    {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {lam : ℝ} (hlam0 : 1 / 1000 ≤ lam) (hlam1 : lam ≤ sigma)
    (hα : (1 - lam - recFrac) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (G.induce (U : Set ℕ)).indepNum + 25 / 2 * lam * Real.sqrt M := by
  by_contra hcon
  have hcon := not_lt.mp hcon
  set m := Real.sqrt M with hmdef
  set α := (G.induce (U : Set ℕ)).indepNum with hαdef
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hm1 : (2 : ℝ) ^ 20 ≤ m := le_trans (by norm_num) hm
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · simp [hmdef, h] at hm0
    · exact h
  obtain ⟨hn150, hR1000, hRl1, hRl2⟩ := grid_scale_bounds hlam0 hlam1
  set n := ⌈12 / lam⌉₊ with hndef
  set R : ℝ := (n : ℝ) / 12 with hRdef
  have hR0 : 25 / 2 ≤ R := by
    have : (150 : ℝ) ≤ n := by exact_mod_cast hn150
    rw [hRdef]; linarith
  have hRpos : 0 < R := by linarith
  have hl0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam0
  -- a maximum independent set
  obtain ⟨S, hSU, hind, hScard⟩ := exists_indep_card_eq G U
  -- `⌈(25/2)m/R⌉` outsiders
  have hSα' : S.card = α := hScard.trans hαdef.symm
  have hsd : ((U \ S).card : ℝ) + α = U.card := by
    rw [← hSα']; exact_mod_cast card_sdiff_add_card_eq_card hSU
  set k := ⌈25 / 2 * m / R⌉₊ with hkdef
  have hk1 : 25 / 2 * m / R ≤ (k : ℝ) := Nat.le_ceil _
  have hk2 : (k : ℝ) < 25 / 2 * m / R + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkle : k ≤ (U \ S).card := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hRpos]
    have h1 : 25 / 2 * lam * m ≤ ((U \ S).card : ℝ) := by linarith
    have h2 : 25 / 2 * m * 1 ≤ 25 / 2 * m * (R * lam) :=
      mul_le_mul_of_nonneg_left hRl1 (by positivity)
    have h3 : 25 / 2 * lam * m * R ≤ ((U \ S).card : ℝ) * R :=
      mul_le_mul_of_nonneg_right h1 hRpos.le
    linarith
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hkle
  have hBk : (B.card : ℝ) = k := by rw [hBcard]
  have hBR : (B.card : ℝ) * R ≤ 14 * m := by
    rw [hBk]
    have h := mul_le_mul_of_nonneg_right hk2.le hRpos.le
    rw [add_mul, div_mul_cancel₀ _ hRpos.ne', one_mul] at h
    linarith
  have hBw : 25 / 2 ≤ (B.card : ℝ) * (R / m) := by
    rw [hBk]
    have h := mul_le_mul_of_nonneg_right hk1 (div_nonneg hRpos.le hm0.le)
    have e : 25 / 2 * m / R * (R / m) = 25 / 2 := by field_simp
    linarith
  have hB0 : (0 : ℝ) < B.card := by
    by_contra h
    have : (B.card : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    rw [this, zero_mul] at hBw
    norm_num at hBw
  -- W1 and W6
  obtain ⟨hV, hJ, -⟩ := rep_bounds hm hU hn hSU hind hquads
  obtain ⟨herr, hpack14, hH1⟩ := width_error_96 hm hR0 hR1000
  have hJ0 : 0 ≤ multBound m := by unfold multBound; positivity
  have hH0 : 0 < packScale m := lt_of_lt_of_le one_pos hH1
  have hB14 : (B.card : ℝ) ≤ 14 * m := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ R by linarith) (Nat.cast_nonneg B.card)
    linarith
  have hBJ : 2 * (B.card : ℝ) * multBound m ≤ packScale m ^ 2 := by
    refine le_trans ?_ hpack14
    have := mul_le_mul_of_nonneg_right hB14 hJ0
    linarith
  -- W3
  obtain ⟨Good, hGood, hbad, hpack⟩ := hW3 hm hU hn hSU hind hBsub hdeg hquads hH1 hBJ
  -- W4
  have hShost : S ⊆ host M := hSU.trans hU
  have hBhost : B ⊆ host M := hBsub.trans (sdiff_subset.trans hU)
  have hdisj : Disjoint B S := disjoint_of_subset_left hBsub sdiff_disjoint
  let y : ℕ → ℝ := fun v => R * ((v : ℝ) - 1 / 2) / M
  set D := 8 * (B.card : ℝ) ^ 2 * multBound m * S.card / packScale m ^ 2 +
          B.card * level96 * (1 + 300 * multBound m + 8 * packScale m) +
          48 * progBound m + 100 * quadBound m with hDdef
  have h8 : (R / m) ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) +
      (R / m) ^ 2 * ∑ x ∈ B, ∑ a ∈ S, W96 (y x - y a) ≤
      R + R ^ 2 * W96 0 / m ^ 2 * (D + 2 * repBound m + S.card) :=
    energy_inequality hMpos hRpos hShost hBhost hdisj hGood hbad hpack hV
  -- W5 at every outsider
  have hM' : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hy : ∀ a ∈ host M, y a ∈ Set.Icc (0 : ℝ) (n / 12) := by
    intro a ha
    obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
    have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have ha2' : (a : ℝ) ≤ M := by exact_mod_cast ha2
    refine ⟨div_nonneg (mul_nonneg hRpos.le (by linarith)) hM'.le, ?_⟩
    show R * ((a : ℝ) - 1 / 2) / M ≤ R
    rw [div_le_iff₀ hM']
    exact mul_le_mul_of_nonneg_left (by linarith) hRpos.le
  set T := ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) with hTdef
  set X := ∑ x ∈ B, ∑ a ∈ S, W96 (y x - y a) with hXdef
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => W96_nonneg _
  have hw : 0 ≤ R / m := div_nonneg hRpos.le hm0.le
  have h9 : ∀ x ∈ B, 2 * (S.card * (R / m)) - n / 12 + 2 + 1 / 50 ≤
      (R / m) ^ 2 * T + 25 / 2 * (R / m) * ∑ a ∈ S, W96 (y x - y a) := fun x hx =>
    hW5 n hn150 S y hw (fun a ha => hy a (hShost ha)) (hy x (hBhost hx))
  have hsum := sum_le_sum h9
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← hXdef] at hsum
  clear_value T X
  have hXw : 25 / 2 * (R / m) * X ≤ B.card * ((R / m) ^ 2 * X) := by
    have := mul_le_mul_of_nonneg_right hBw (mul_nonneg hw hX0)
    calc 25 / 2 * (R / m) * X = 25 / 2 * ((R / m) * X) := by ring
      _ ≤ B.card * (R / m) * ((R / m) * X) := this
      _ = B.card * ((R / m) ^ 2 * X) := by ring
  have hlow : 2 * (S.card * (R / m)) - n / 12 + 2 + 1 / 50 ≤ (R / m) ^ 2 * T + (R / m) ^ 2 * X := by
    apply le_of_mul_le_mul_left _ hB0
    rw [mul_add]
    linarith
  -- the upper error
  have hS2 : (S.card : ℝ) ≤ 2 * m := by
    have h4 := indepNum_le_96 hm hU hn hquads
    rw [← hαdef, ← hSα'] at h4
    have hroot : m ^ (-(1 / 8 : ℝ)) ≤ 1 / 52 := by
      have h64 : (2 : ℝ) ^ (64 : ℝ) ≤ m ^ (1 / 8 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hm (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this ⊢
        exact this
      rw [Real.rpow_neg hm0.le, inv_le_comm₀ (by positivity) (by norm_num)]
      refine le_trans ?_ h64
      norm_num
    have := mul_le_mul_of_nonneg_right hroot hm0.le
    linarith
  have hSA : (S.card : ℝ) ≤ width * m := by
    have : S.card ≤ U.card := card_le_card hSU
    have : (S.card : ℝ) ≤ U.card := by exact_mod_cast this
    linarith
  have hL0 : (0 : ℝ) ≤ level96 := Nat.cast_nonneg _
  have hE := energy_error_le (P := progBound m) (Q := quadBound m) (V := repBound m)
    hm0 hRpos (Nat.cast_nonneg B.card) hBR (Nat.cast_nonneg S.card) hS2 hSA hJ0 hH0 hL0
    (W96_nonneg 0) (by positivity)
  have herr' : R ^ 2 * W96 0 / m ^ 2 * (D + 2 * repBound m + S.card) < 4 / 10000 := by
    refine lt_of_le_of_lt (Eq.trans_le ?_ hE) herr
    rw [hDdef]
  -- the contradiction
  have hSα : (1 - lam - recFrac) * R ≤ S.card * (R / m) := by
    rw [hSα']
    have := mul_le_mul_of_nonneg_right hα hw
    have e : (1 - lam - recFrac) * m * (R / m) = (1 - lam - recFrac) * R := by field_simp
    linarith
  have hf : recFrac ≤ 1 / 10 ^ 9 := by norm_num [recFrac, width]
  have hf0 : 0 ≤ recFrac := by norm_num [recFrac, width]
  have hfR : recFrac * R ≤ recFrac * 1000 := mul_le_mul_of_nonneg_left hR1000 hf0
  have hσ : lam ≤ 2 / 25 := by simpa [sigma] using hlam1
  have hRn : (n : ℝ) / 12 = R := rfl
  rw [hRn] at hlow
  have e : (1 - lam - recFrac) * R = R - R * lam - recFrac * R := by ring
  linarith

end

end ErdosSwarm.Erdos530Gap96
