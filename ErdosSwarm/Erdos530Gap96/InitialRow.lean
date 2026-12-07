import ErdosSwarm.Erdos530Gap96.InitialCertificate
import ErdosSwarm.Erdos530Gap96.Data
import ErdosSwarm.Erdos530Gap.Assembly

/-!
# The exceptional set at deficit 2/25

Let `m = √M`, let `E` be the seed energy, and let `Q` be the weight of its
missing positive differences. The four-tent budget gives
`E + 2Q ≤ 238496 m² + |S| W(0)`. At a left-half exceptional point `x`, the
interpolated row gives `313000 m² < E + 2 · 192m · F(x)` for the directional
score `F`. Subtracting the energy bounds gives fewer than
`192m` exceptional points in that half. Reflection bounds the full set.

The finite inputs are in `experiments/erdos530/plan-96/initial-row/`.
The window and exceptional-set counts come from Phal and Gemini, §§3–4.
[Paper](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103.Initial (hat)

noncomputable section

namespace Initial

private def shiftWeight (M : ℕ) (d : ℤ) : ℝ :=
  weight (decide (0 < d)) (128 * (d : ℝ) / M)

private def score (M : ℕ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ a ∈ S, Row.envelope (shiftWeight M ((a : ℤ) - x))

private theorem collision {M : ℕ} {S B : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M sigma S) :
    ∑ x ∈ B, (score M S x - 4200 * (sigma * Real.sqrt M / 10000)) ≤
      (B.card : ℝ) * (B.card - 1) + missing M S := by
  have h := weighted_signed_collision_le (shiftWeight M) (fun _ => weight_nonneg _ _)
    (fun _ => envelope_peak _ _) (by norm_num) hS hsid hB
  refine h.trans_eq (congrArg (_ + ·) (sum_congr rfl ?_))
  intro d hd
  have hp : (0 : ℤ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  simp only [shiftWeight, decide_eq_true hp, decide_eq_false (not_lt.mpr (neg_nonpos.mpr hp.le)),
    Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, weight_neg, weight_add]

private theorem point_bounds {M a : ℕ} (ha : a ∈ host M) : 0 < point M a ∧ point M a < 128 := by
  obtain ⟨ha₀, haM⟩ := mem_Icc.mp ha
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have ha' : (a : ℝ) ≤ M := by exact_mod_cast haM
  have hM : 0 < (M : ℝ) := by linarith
  unfold point Row.position
  have h₀ : 0 < ((a : ℝ) - 1 / 2) / M := div_pos (by linarith) hM
  have h₁ : ((a : ℝ) - 1 / 2) / M < 1 := (div_lt_one hM).mpr (by linarith)
  constructor <;> linarith

/-- Translate the seed by less than one grid spacing, putting the centre at its
ceiling. The quadratic energy and every signed displacement are preserved. -/
private theorem local_quadratic {M x : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hk : S.card = seedSize M sigma) (hx : x ∈ exceptional M sigma S) (hleft : 2 * x ≤ M + 1) :
    (313000 : ℝ) * (Real.sqrt M) ^ 2 <
      (∑ a ∈ S, ∑ z ∈ S, W (point M a - point M z)) +
        2 * (192 : ℝ) * Real.sqrt M * score M S x := by
  let m := Real.sqrt M
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm : 0 < m := Real.sqrt_pos.mpr hMR
  obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  let i := ⌈point M x⌉₊
  let y (a : ℕ) := point M a + (i - point M x)
  have hx₀ := (point_bounds hxH).1
  have hh : 2 * (x : ℝ) ≤ M + 1 := by exact_mod_cast hleft
  have hx₁ : point M x ≤ 64 := by
    have h : ((x : ℝ) - 1 / 2) / M ≤ 1 / 2 := (div_le_iff₀ hMR).mpr (by linarith only [hh])
    unfold point Row.position
    linarith only [h]
  have hi : i ≤ 64 := Nat.ceil_le.mpr (by exact_mod_cast hx₁)
  have hi₀ : point M x ≤ i := Nat.le_ceil _
  have hi₁ : (i : ℝ) < point M x + 1 := Nat.ceil_lt_add_one hx₀.le
  have dist (a : ℕ) : y a - i = 128 * (((a : ℤ) - x : ℤ) : ℝ) / M := by
    push_cast
    dsimp only [y]
    rw [show point M a + ((i : ℝ) - point M x) - i = point M a - point M x by ring, point_sub]
  have hy (a : ℕ) (ha : a ∈ S) : y a ∈ Set.Ico (0 : ℝ) 129 ∧ y a ≠ i := by
    obtain ⟨ha₀, ha₁⟩ := point_bounds (hS ha)
    refine ⟨⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩, ?_⟩
    intro he
    have hz := dist a
    rw [he, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero] at hz
    have hax : (a : ℤ) - x = 0 := by
      rcases hz with (h | h) | h
      · norm_num at h
      · exact_mod_cast h
      · exact (hMR.ne' h).elim
    have hax' : a = x := by omega
    exact hxS (hax' ▸ ha)
  have hmass : 23 / 25 ≤ (S.card : ℝ) * (1 / m) := by
    have h : (1 - sigma) * m ≤ S.card := hk ▸ Nat.le_ceil _
    rw [mul_one_div]
    apply (le_div_iff₀ hm).mpr
    norm_num [sigma] at h ⊢
    linarith only [h]
  have hl := seed_estimate S y (one_div_nonneg.mpr hm.le) hmass hi hy
  have hyz (a z : ℕ) : y a - y z = point M a - point M z := by dsimp only [y]; ring
  have hs (a : ℕ) : weight (decide ((i : ℝ) < y a)) (y a - i) = shiftWeight M ((a : ℤ) - x) := by
    have iff : (i : ℝ) < y a ↔ (0 : ℤ) < (a : ℤ) - x := by
      rw [← sub_pos, dist, div_pos_iff_of_pos_right hMR, mul_pos_iff_of_pos_left (by norm_num)]
      exact_mod_cast Iff.rfl
    simp only [shiftWeight, iff, dist]
  simp_rw [hyz, hs] at hl
  change (313000 : ℝ) < (1 / m) ^ 2 * _ + 2 * 192 * (1 / m) * score M S x at hl
  have h := mul_lt_mul_of_pos_right hl (sq_pos_of_pos hm)
  field_simp [hm.ne'] at h
  change (313000 : ℝ) * m ^ 2 < _ + 2 * (192 : ℝ) * m * score M S x
  linarith only [h]

theorem left_bound {M : ℕ} {S : Finset ℕ} (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    (((exceptional M sigma S).filter (fun x => 2 * x ≤ M + 1)).card : ℝ) <
      192 * Real.sqrt M := by
  let m := Real.sqrt M
  have hlarge : (10 ^ 16 : ℝ) ≤ m :=
    (by norm_num [sigma] : (10 ^ 16 : ℝ) ≤ 10 ^ 14 / sigma ^ 2).trans hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hlarge
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  have hm_sq : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (S.card : ℝ) ≤ m := by
    have h : (S.card : ℝ) < (1 - sigma) * m + 1 :=
      hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by norm_num [sigma]) hm₀.le)
    norm_num [sigma] at h
    linarith only [h, hlarge]
  -- The diagonal height is 8645120, so its normalized cost is at most one billionth.
  have diag : (S.card : ℝ) * W 0 ≤ m ^ 2 / 10 ^ 9 := by
    norm_num [W, hat]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hm₀.le, hc, hm₀.le]
  have cap := energy_budget hM hS hsid
  rw [← hm_sq] at cap
  let b := (192 : ℝ) * m
  have hb : 0 < b := mul_pos (by norm_num) hm₀
  refine card_lt_of_collision (F := fun x => score M S x - 4200 * (sigma * m / 10000))
    (Q := missing M S) hb (missing_nonneg M S) ?_ ?_
  · intro x hx
    obtain ⟨hx, hleft⟩ := mem_filter.mp hx
    have hl := local_quadratic hM hS hk hx hleft
    change (313000 : ℝ) * m ^ 2 < _ + 2 * (192 : ℝ) * m * score M S x at hl
    have h : missing M S < (score M S x - 4200 * (sigma * m / 10000) - b) * b := by
      dsimp only [b, sigma]
      linarith only [hl, cap, diag, sq_nonneg m]
    change b + missing M S / b < _
    linarith only [(div_lt_iff₀ hb).mpr h]
  · intro B hB
    exact collision hS hsid (hB.trans (filter_subset _ _))

end Initial

/-- At deficit `2/25`, fewer than `4800 σ √M` points of the host are exceptional. -/
theorem exceptional_card_96 {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / sigma ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M sigma) :
    ((exceptional M sigma S).card : ℝ) < 4800 * sigma * Real.sqrt M := by
  calc
    _ < 2 * ((192 : ℝ) * Real.sqrt M) :=
      exceptional_card_lt_of_left (Initial.left_bound hm) hS hsid hk
    _ = _ := by unfold sigma; ring

end

end ErdosSwarm.Erdos530Gap96
