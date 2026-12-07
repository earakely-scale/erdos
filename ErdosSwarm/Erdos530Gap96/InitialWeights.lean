import ErdosSwarm.Erdos530Gap103.InitialWeights
import ErdosSwarm.Erdos530Gap.SignedCount

/-!
# Directional tent weights of the outer cover at deficit 2/25

In units of one 128th of the host, the certificate uses four tent widths. The
two directional weights match the integer weights of the accepted initial row.
Their sum is positive semidefinite, and its positive-distance sum costs at most
238496 times the host size after counting both orientations.
-/

namespace ErdosSwarm.Erdos530Gap96.Initial

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103.Initial (hat hat_norm hat_cell)

noncomputable section

def weight (forward : Bool) (u : ℝ) : ℝ :=
  (if forward then 1024 * hat 128 u + 4096 * hat 16 u else 832 * hat 72 u) +
    4194304 * hat 1 u

def W (u : ℝ) : ℝ :=
  1024 * hat 128 u + 832 * hat 72 u + 4096 * hat 16 u + 8388608 * hat 1 u

theorem weight_add (u : ℝ) : weight true u + weight false u = W u := by
  simp only [weight, W, if_true, Bool.false_eq_true, if_false]
  ring

theorem weight_nonneg (side : Bool) (u : ℝ) : 0 ≤ weight side u := by
  cases side <;> simp only [weight, hat, if_true, Bool.false_eq_true, if_false] <;> positivity

theorem weight_neg (side : Bool) (u : ℝ) : weight side (-u) = weight side u := by
  simp only [weight, hat, abs_neg]

theorem W_even (u : ℝ) : W (-u) = W u := by simp only [W, hat, abs_neg]

open private envelope_le from ErdosSwarm.Erdos530Gap.SignedCount in
theorem envelope_peak (side : Bool) (u : ℝ) : Row.envelope (weight side u) ≤ 4200 := by
  have cap (h : ℕ) : hat h u ≤ h :=
    max_le (Nat.cast_nonneg _) (sub_le_self _ (abs_nonneg _))
  have ha := cap 128
  have hb := cap 72
  have hc := cap 16
  have hd := cap 1
  norm_num1 at ha hb hc hd
  have bound : weight side u ≤ 4390912 := by
    cases side <;> simp only [weight, if_true, Bool.false_eq_true, if_false] <;>
      linarith only [ha, hb, hc, hd]
  have h := envelope_le (weight_nonneg side u) 2047
  norm_num at h
  linarith only [h, bound]

theorem weight_cell (side : Bool) (n : ℤ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    weight side (n + l) = (1 - l) * weight side n + l * weight side (n + 1) := by
  cases side <;> simp only [weight, if_true, Bool.false_eq_true, if_false,
    hat_cell _ (by decide : 0 < 128) n hl hl', hat_cell _ (by decide : 0 < 72) n hl hl',
    hat_cell _ (by decide : 0 < 16) n hl hl', hat_cell _ (by decide : 0 < 1) n hl hl'] <;> ring

theorem W_cell (n : ℤ) {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1) :
    W (n + l) = (1 - l) * W n + l * W (n + 1) := by
  simp only [← weight_add, weight_cell _ n hl hl']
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
  have expand (i j : ι) : c i * c j * W (y i - y j) =
      1024 * (c i * c j * hat 128 (y i - y j)) + 832 * (c i * c j * hat 72 (y i - y j)) +
      4096 * (c i * c j * hat 16 (y i - y j)) + 8388608 * (c i * c j * hat 1 (y i - y j)) := by
    unfold W
    ring
  simp only [expand, sum_add_distrib, ← mul_sum]
  change 0 ≤ 1024 * E 128 + 832 * E 72 + 4096 * E 16 + 8388608 * E 1
  linarith only [hn 128 (by decide), hn 72 (by decide), hn 16 (by decide), hn 1 (by decide)]

def point (M a : ℕ) : ℝ := 128 * Row.position M a

theorem point_sub (M a b : ℕ) : point M a - point M b = 128 * ((a : ℝ) - b) / M := by
  unfold point Row.position
  ring

def missing (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), W (128 * (d : ℝ) / M)

theorem missing_nonneg (M : ℕ) (S : Finset ℕ) : 0 ≤ missing M S :=
  sum_nonneg fun d _ => by rw [← weight_add]; exact add_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

open private grid_tent_le triangular_sum from ErdosSwarm.Erdos530Gap.WindowEnergy in
/-- Both orders of the represented differences and two copies of the missing distances
exhaust the full positive-distance tent sums, apart from the seed diagonal. -/
theorem energy_budget {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missing M S + (∑ a ∈ S, ∑ b ∈ S, W (point M a - point M b)) ≤
      (238496 : ℝ) * M + S.card * W 0 := by
  let f (d : ℕ) := W (128 * (d : ℝ) / M)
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
      2 * (∑ d ∈ host M, hat h (128 * (d : ℝ) / M)) ≤ M * (h : ℝ) ^ 2 / 128 := by
    have hp : 0 < (h : ℝ) := by exact_mod_cast hh
    have scale (d : ℕ) : hat h (128 * (d : ℝ) / M) =
        (h : ℝ) * WindowAnalysis.tent (M * h / 128) d := by
      rw [hat_norm h hh, WindowAnalysis.tent, abs_of_nonneg (by positivity), max_comm]
      congr 3
      field_simp
    have hg := grid_tent_le M (W := (M : ℝ) * h / 128) (by positivity)
    simp_rw [scale, ← mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left hg hp.le]
  have full : 2 * ∑ d ∈ host M, f d ≤ (238496 : ℝ) * M := by
    simp only [f, W, sum_add_distrib, ← mul_sum]
    linarith only [grid 128 (by decide), grid 72 (by decide), grid 16 (by decide), grid 1 (by decide)]
  have partition := sum_filter_add_sum_filter_not (host M) (fun d => differenceStarts S d = ∅) f
  unfold missing
  change 2 * (∑ d ∈ (host M).filter _, f d) + _ ≤ _
  rw [he]
  linarith only [full, partition]

end

end ErdosSwarm.Erdos530Gap96.Initial
