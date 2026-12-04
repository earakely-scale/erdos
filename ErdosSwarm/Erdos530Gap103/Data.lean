import ErdosSwarm.Erdos530Gap.Queries

/-!
# Shared definitions for the 102/103 upper bound in Erdős #530

Definitions of `experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`, used by the
eight input lemmas of `ErdosSwarm/Erdos530Gap103/` and by their composition in
`Assembly.lean`, with the elementary bounds on `kernel`, `profile` and `psi`. The constants
used only by the composition (`K`, `eta`, `delta`, `eps`) are in `Assembly.lean`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset

noncomputable section

/-- The covering deficit `τ = 1/R`, `R = 32`. -/
def tau : ℝ := 1 / 32

/-- The margin `g` of §5, row `R = 32`, `N ≥ 2^720`. -/
def gap : ℝ := 13 / 10 ^ 6

/-- The tail parameter `z₀` of §5. -/
def tail : ℝ := 12 / 10 ^ 6

/-- The reserve in the entropy estimate of §5. -/
def reserve : ℝ := 1 / 10 ^ 14

/-- The refinement level `L = ⌈m^(1/8)⌉` of §1 (the accepted `level` is `⌈m^(1/4)⌉`). -/
def level8 (m : ℝ) : ℕ := ⌈m ^ (1 / 8 : ℝ)⌉₊

/-- The logarithmic bound on the number of recorded sets in one initial container
of size at most `5 m`, from §1. -/
def recordLog (m : ℝ) : ℝ :=
  160 * m ^ (7 / 8 : ℝ) * (1 + Real.log m / 8 - Real.log 32)

open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement in
/-- The terminal pairs of the accepted five-rule run at level `l` reached by the Sidon
subsets of `C`. -/
def leaves (C : Finset ℕ) (l : ℕ) : Finset Leaf :=
  open scoped Classical in
  (C.powerset.filter fun I : Finset ℕ => IsSidon (I : Set ℕ)).image
    fun I => (follow C l I).1.leaf

/-- The kernel `W` of §4 (`q = 24`, `H = 7`, `β = 8/25`): a tent of width `7` and area
`17/25` plus a tent of width `1/24` and area `8/25`. Even, nonnegative, decreasing on the
positive axis, supported in `[-7, 7]`, of integral one. -/
def kernel (y : ℝ) : ℝ :=
  17 / 25 / 7 * max 0 (1 - |y| / 7) + 8 / 25 * 24 * max 0 (1 - 24 * |y|)

/-- The coordinate `u_z = R (z − 1/2)/M`. -/
def coord (M : ℕ) (z : ℤ) : ℝ := 32 * ((z : ℝ) - 1 / 2) / M

/-- `Q` of §3: the kernel weight of the positive integers that are not differences of `S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

/-- The cap `c` of the second-occurrence charge. -/
def cCharge : ℝ := 13 / 1000

/-- `v(d) = min(W(d)/2, c)`. -/
def vCharge (y : ℝ) : ℝ := min (kernel y / 2) cCharge

/-- `z(d) = W(d)/2 + v(d) = min(W(d), W(d)/2 + c)`. -/
def zScore (y : ℝ) : ℝ := kernel y / 2 + vCharge y

/-- Heights (in thousandths) of the left endpoint profile at the coordinates `j/2`. -/
def profileHeights : List ℝ := [1000, 825, 665, 515, 390, 275, 175, 85, 5, 0]

/-- The left endpoint profile: linear interpolation of `profileHeights`, zero past `9/2`
(and, by convention, left of `0`). -/
def profile (y : ℝ) : ℝ :=
  if y < 0 ∨ 9 / 2 ≤ y then 0
  else
    (profileHeights.getD ⌊2 * y⌋₊ 0 * (1 - (2 * y - ⌊2 * y⌋₊)) +
      profileHeights.getD (⌊2 * y⌋₊ + 1) 0 * (2 * y - ⌊2 * y⌋₊)) / 1000

/-- The endpoint weight `ψ` on `[0, R]`, `R = 32`, extended by zero. -/
def psi (y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ 32 then profile y + profile (32 - y) else 0

/-- The integer isometry `z ↦ ±z + t` (`true` is the reflection). -/
def iso (g : Bool × ℤ) (z : ℤ) : ℤ := (if g.1 then -z else z) + g.2

/-- The inverse of the integer isometry `g` (a reflection is its own inverse). -/
def isoInv (g : Bool × ℤ) : Bool × ℤ := (g.1, if g.1 then g.2 else -g.2)

/-- The points of `B` that `g` sends into `S`. -/
def hits (S B : Finset ℕ) (g : Bool × ℤ) : Finset ℕ :=
  open scoped Classical in B.filter fun x => ∃ a ∈ S, iso g x = (a : ℤ)

/-- The kernel is nonnegative. -/
theorem kernel_nonneg (y : ℝ) : 0 ≤ kernel y :=
  add_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
    (mul_nonneg (by norm_num) (le_max_left _ _))

/-- The profile heights are nonnegative. -/
theorem profileHeights_nonneg (j : ℕ) : 0 ≤ profileHeights.getD j 0 := by
  unfold profileHeights
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp

/-- The endpoint profile is nonnegative. -/
theorem profile_nonneg (y : ℝ) : 0 ≤ profile y := by
  unfold profile
  split_ifs with h
  · exact le_rfl
  · rw [not_or, not_lt, not_le] at h
    have h0 : 0 ≤ 2 * y - ⌊2 * y⌋₊ := sub_nonneg.mpr (Nat.floor_le (by linarith only [h.1]))
    have h1 : 0 ≤ 1 - (2 * y - ⌊2 * y⌋₊) := by
      have := Nat.lt_floor_add_one (2 * y)
      linarith only [this]
    exact div_nonneg (add_nonneg (mul_nonneg (profileHeights_nonneg _) h1)
      (mul_nonneg (profileHeights_nonneg _) h0)) (by norm_num)

/-- The endpoint weight is nonnegative. -/
theorem psi_nonneg (y : ℝ) : 0 ≤ psi y := by
  unfold psi
  split_ifs
  · exact add_nonneg (profile_nonneg _) (profile_nonneg _)
  · exact le_rfl

/-- The profile heights are at most `1000`. -/
theorem profileHeights_le (j : ℕ) : profileHeights.getD j 0 ≤ 1000 := by
  unfold profileHeights
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp <;> norm_num

/-- The endpoint profile is at most one. -/
theorem profile_le_one (y : ℝ) : profile y ≤ 1 := by
  unfold profile
  split_ifs with h
  · exact zero_le_one
  · rw [not_or, not_lt, not_le] at h
    have h0 : 0 ≤ 2 * y - ⌊2 * y⌋₊ := sub_nonneg.mpr (Nat.floor_le (by linarith only [h.1]))
    have h1 : 0 ≤ 1 - (2 * y - ⌊2 * y⌋₊) := by
      have := Nat.lt_floor_add_one (2 * y)
      linarith only [this]
    rw [div_le_one (by norm_num)]
    have a1 := mul_le_mul_of_nonneg_right (profileHeights_le ⌊2 * y⌋₊) h1
    have a2 := mul_le_mul_of_nonneg_right (profileHeights_le (⌊2 * y⌋₊ + 1)) h0
    linarith only [a1, a2]

/-- The endpoint weight is at most one: the two profiles have disjoint supports. -/
theorem psi_le_one (y : ℝ) : psi y ≤ 1 := by
  unfold psi
  split_ifs with h
  · rcases le_or_gt (9 / 2 : ℝ) y with hy | hy
    · have : profile y = 0 := by
        unfold profile
        rw [if_pos (Or.inr hy)]
      rw [this, zero_add]
      exact profile_le_one _
    · have : profile (32 - y) = 0 := by
        unfold profile
        rw [if_pos (Or.inr (by linarith only [hy]))]
      rw [this, add_zero]
      exact profile_le_one _
  · exact zero_le_one

/-- The exceptional coefficient `s` of §4. -/
def sCoef : ℝ := 9749 / 1000

/-- The real isometry `y ↦ ±y + r`. -/
def isoR (neg : Bool) (r y : ℝ) : ℝ := (if neg then -y else y) + r

/-- The oriented grid envelope of the left endpoint profile on the mesh `1/24` of §4: at
offset `n ≥ 0` from the peak it is the profile at node `max 0 (n - 2)`, and zero for `n < 0`. -/
def envelope (n : ℤ) : ℝ := if n < 0 then 0 else profile (((max 0 (n - 2) : ℤ) : ℝ) / 24)

/-- The grid ordinate `V` of §4 at index difference `n`: `min(c, W(max(0, |n| − 1)/24)/2)`. -/
def vGrid (n : ℤ) : ℝ := min cCharge (kernel (((max 0 (|n| - 1) : ℤ) : ℝ) / 24) / 2)

open ErdosSwarm.Erdos530Gap

/-- Ordered adjacent pairs of `U` (twice the edge count `e` of §1). -/
def adjacentPairs (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  open scoped Classical in (U ×ˢ U).filter fun p => G.Adj p.1 p.2

/-- The additive quadruples of `U` containing no edge of `G` (`Q₄` of §1). -/
def edgeFreeQuadruples (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  open scoped Classical in
  (additiveQuadruples U).filter fun q =>
    G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ)

end

end ErdosSwarm.Erdos530Gap103
