import ErdosSwarm.Erdos530Gap103.Rounding
import ErdosSwarm.Erdos530Gap428.WindowDuality
import ErdosSwarm.Erdos530Gap.WindowEnergy
import Batteries.Tactic.OpenPrivate

/-!
# The window weights for the initial cover at deficit 1/32

In units of one eightieth of the host, the three tents have half-widths 70, 18 and 1.
The first two have different weights on the two orientations. The narrow tent also
contributes to the seed's quadratic energy. We use the signed collision count of
§1 of `experiments/erdos530/upper-large-deficit/NOTES.md` and the tent duality of
`experiments/erdos530/upper-smaller-k/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap103.Initial

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

def hat (h : ℕ) (u : ℝ) : ℝ := max 0 ((h : ℝ) - |u|)

def weight (forward : Bool) (u : ℝ) : ℝ :=
  ((if forward then 7 else 1) * hat 70 u + (if forward then 72 else 12) * hat 18 u +
    19200 * hat 1 u) / 20

def W (u : ℝ) : ℝ := (8 * hat 70 u + 84 * hat 18 u + 38400 * hat 1 u) / 20

theorem weight_add (u : ℝ) : weight true u + weight false u = W u := by
  unfold weight W
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

theorem weight_nonneg (side : Bool) (u : ℝ) : 0 ≤ weight side u := by
  cases side <;> unfold weight hat <;> simp only [if_true, Bool.false_eq_true, if_false] <;> positivity

theorem weight_neg (side : Bool) (u : ℝ) : weight side (-u) = weight side u := by
  simp only [weight, hat, abs_neg]

theorem W_even (u : ℝ) : W (-u) = W u := by simp only [W, hat, abs_neg]

theorem envelope_peak (side : Bool) (u : ℝ) : Row.envelope (weight side u) ≤ 100 := by
  have cap (h : ℕ) : hat h u ≤ h :=
    max_le (Nat.cast_nonneg _) (sub_le_self _ (abs_nonneg _))
  have h₁ := cap 70
  have h₂ := cap 18
  have h₃ := cap 1
  norm_num1 at h₁ h₂ h₃
  have hb : weight side u ≤ 1100 := by
    cases side <;> simp only [weight, if_true, Bool.false_eq_true, if_false] <;>
      linarith only [h₁, h₂, h₃]
  have h := ciInf_le (f := fun j : ℕ => (j : ℝ) + weight side u / (j + 1))
    (show BddBelow (Set.range fun j : ℕ => (j : ℝ) + weight side u / (j + 1)) from
      ⟨0, by rintro _ ⟨j, rfl⟩; have := weight_nonneg side u; positivity⟩) 31
  change Row.envelope (weight side u) ≤ _ at h
  norm_num at h
  linarith

theorem hat_norm (h : ℕ) (hh : 0 < h) (u : ℝ) :
    hat h u = (h : ℝ) * max 0 (1 - |u| / h) := by
  have hp : 0 < (h : ℝ) := by exact_mod_cast hh
  rw [hat, mul_max_of_nonneg _ _ hp.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']

theorem hat_cell (h : ℕ) (hh : 0 < h) (n : ℤ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    hat h (n + l) = (1-l) * hat h n + l * hat h (n + 1) := by
  simp only [hat_norm h hh]
  have e := tent_cell (c := (h : ℤ)) (by exact_mod_cast hh) n l hl hl'
  push_cast at e
  rw [e]
  ring

theorem W_cell (n : ℤ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    W (n + l) = (1-l) * W n + l * W (n + 1) := by
  simp only [W, hat_cell _ (by decide : 0 < 70) n hl hl',
    hat_cell _ (by decide : 0 < 18) n hl hl', hat_cell _ (by decide : 0 < 1) n hl hl']
  ring

theorem weight_cell (side : Bool) (n : ℤ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    weight side (n + l) = (1-l) * weight side n + l * weight side (n + 1) := by
  simp only [weight, hat_cell _ (by decide : 0 < 70) n hl hl',
    hat_cell _ (by decide : 0 < 18) n hl hl', hat_cell _ (by decide : 0 < 1) n hl hl']
  ring

theorem W_psd {ι : Type*} (s : Finset ι) (c y : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * W (y i - y j) := by
  let E (h : ℕ) := ∑ i ∈ s, ∑ j ∈ s, c i * c j * hat h (y i - y j)
  have hn (h : ℕ) (hh : 0 < h) : 0 ≤ E h := by
    have hp : 0 < (h : ℝ) := by exact_mod_cast hh
    have psd := Erdos530Gap428.tent_posSemidef s c y hp
    have e : E h = (h : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        c i * c j * max (1 - |y i - y j| / h) 0 := by
      simp only [E, mul_sum, hat_norm h hh]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [max_comm 0]; ring
    rw [e]
    exact mul_nonneg hp.le psd
  have e : ∀ i j, c i * c j * W (y i - y j) =
      (8 * (c i * c j * hat 70 (y i - y j)) + 84 * (c i * c j * hat 18 (y i - y j)) +
        38400 * (c i * c j * hat 1 (y i - y j))) / 20 := by intros; unfold W; ring
  simp only [e, ← sum_div, sum_add_distrib, ← mul_sum]
  change 0 ≤ (8 * E 70 + 84 * E 18 + 38400 * E 1) / 20
  linarith only [hn 70 (by decide), hn 18 (by decide), hn 1 (by decide)]

def point (M a : ℕ) : ℝ := 80 * Row.position M a

theorem point_sub (M a b : ℕ) : point M a - point M b = 80 * ((a : ℝ) - b) / M := by
  unfold point Row.position
  ring

def missing (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), W (80 * (d : ℝ) / M)

theorem missing_nonneg (M : ℕ) (S : Finset ℕ) : 0 ≤ missing M S :=
  sum_nonneg fun d _ => by rw [← weight_add]; exact add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

open private grid_tent_le triangular_sum from ErdosSwarm.Erdos530Gap.WindowEnergy in
/-- Both orders of the represented differences and two copies of the missing distances
exhaust the full positive-distance tent sums, apart from the seed diagonal. -/
theorem energy_budget {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missing M S + (∑ a ∈ S, ∑ b ∈ S, W (point M a - point M b)) ≤
      (6551 / 100 : ℝ) * M + S.card * W 0 := by
  let f (d : ℕ) := W (80 * (d : ℝ) / M)
  let T (a b : ℕ) := if a < b then f (b - a) else 0
  have val (a b : ℕ) (hab : a ≤ b) : W (point M b - point M a) = f (b - a) := by
    simp only [f, point_sub, Nat.cast_sub hab]
  have pair (a b : ℕ) : W (point M a - point M b) =
      (if a = b then W 0 else 0) + T a b + T b a := by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [← neg_sub (point M b), W_even, val a b h.le]
      simp [T, h, h.ne, not_lt.mpr h.le]
    · simp [T]
    · simp [T, h, val b a h.le, h.ne', not_lt.mpr h.le]
  have diag (a : ℕ) (ha : a ∈ S) : (∑ b ∈ S, if a = b then W 0 else 0) = W 0 := by simp [ha]
  have eqsum := triangular_sum hS hsid f
  change (∑ a ∈ S, ∑ b ∈ S, T a b) = _ at eqsum
  have he : (∑ a ∈ S, ∑ b ∈ S, W (point M a - point M b)) =
      S.card * W 0 + 2 * ∑ d ∈ (host M).filter (fun d => differenceStarts S d ≠ ∅), f d := by
    simp only [pair, sum_add_distrib, sum_congr rfl diag, sum_const, nsmul_eq_mul]
    rw [sum_comm (f := fun a b => T b a), eqsum]
    ring
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have grid (h : ℕ) (hh : 0 < h) :
      2 * (∑ d ∈ host M, hat h (80 * (d : ℝ) / M)) ≤ M * (h : ℝ) ^ 2 / 80 := by
    have hp : 0 < (h : ℝ) := by exact_mod_cast hh
    have scale (d : ℕ) : hat h (80 * (d : ℝ) / M) =
        (h : ℝ) * WindowAnalysis.tent (M * h / 80) d := by
      rw [hat_norm h hh, WindowAnalysis.tent, abs_of_nonneg (by positivity), max_comm]
      congr 3
      field_simp
    have hg := grid_tent_le M (W := (M : ℝ) * h / 80) (by positivity)
    simp_rw [scale, ← mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hg hp.le]
  have full : 2 * ∑ d ∈ host M, f d ≤ (6551 / 100 : ℝ) * M := by
    simp only [f, W, ← sum_div, sum_add_distrib, ← mul_sum]
    linarith only [grid 70 (by decide), grid 18 (by decide), grid 1 (by decide)]
  have partition := sum_filter_add_sum_filter_not (host M) (fun d => differenceStarts S d = ∅) f
  unfold missing
  change 2 * (∑ d ∈ (host M).filter _, f d) + _ ≤ _
  rw [he]
  linarith only [full, partition]

end

end ErdosSwarm.Erdos530Gap103.Initial
