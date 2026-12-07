import ErdosSwarm.Erdos530Gap96.BoxBridge
import ErdosSwarm.Erdos530Gap96.BoxReplay
import ErdosSwarm.Erdos530Gap96.Rounding
import ErdosSwarm.Erdos530Gap96.Stretch

/-!
# The two-tent inequality for the 24/25 bound

The five rows in §4 of `experiments/erdos530/grid-certificate-96/NOTES.md` cover
all pairs of arm lengths. The two long arms grow independently from (143, 143).
When only the right arm needs stretching, the merged profiles at left arms 0 and 1
start at right lengths 215 and 149. All other profiles start stretching at 143.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset

private abbrev Adequate (a b : ℕ) (H : ℤ → ℤ) : Prop :=
  boxLHS H ((a : ℤ) + b) a ≤ boxRHS ((a : ℤ) + b)

/-- The interval of checked right arms includes its stretching base even when
`a + boxHi a < 150`, as happens for left arms 2 through 6. -/
private theorem in_finite_rows {a b : ℕ} (ha : a ≤ 143) (hab : a ≤ b) (hb : b ≤ Box.boxHi a)
    (hn : 150 ≤ a + b ∨ b = Box.boxHi a) : Box.InCases a b := by
  simp only [Box.InCases, Box.boxHi, Box.boxT, Box.boxK_eq] at hb hn ⊢
  split_ifs at hb hn ⊢ <;> omega

/-- The finite replay and the stretching lemma write the same integer cost with
opposite argument orders for `max`. -/
private theorem checked_cost {a b : ℕ} (hc : Box.InCases a b) :
    Adequate a b (Box.witness (a + b) a) := by
  have scale : Box.boxC = boxC := by norm_num [Box.boxC, boxC]
  simpa only [Adequate, Box.boxLHS, boxLHS, Box.resid, boxR, Box.winSum, boxS,
    Box.kern, boxKern, Box.boxRHS, boxRHS, scale, Nat.cast_add, max_comm]
    using Box.box_replay hc

private theorem checked_right_cut {a : ℕ} (ha : a ≤ 143) :
    rightCut (Box.witness (a + Box.boxHi a) a) ((a : ℤ) + Box.boxHi a) a 72 := by
  rw [← Nat.cast_add, rightCut_iff_leftCut_reflectH]
  exact Box.box_right_cut ha

private theorem ordered_box_witness (a b : ℕ) (hab : a ≤ b) (hn : 150 ≤ a + b) :
    ∃ H, Adequate a b H := by
  by_cases ha : 143 ≤ a
  · -- Both cuts. Left insertion preserves the cut needed for the right insertions.
    have hcost := checked_cost (a := 143) (b := 143) (Or.inl ⟨rfl, rfl⟩)
    have h := boxLHS_le_boxRHS_stretch_both (n := 286) (i := 143) Box.box_left_cut
      (checked_right_cut (a := 143) le_rfl) (by decide) (by decide) hcost (a - 143) (b - 143)
    have hlen : (286 : ℤ) + ↑(a - 143) + ↑(b - 143) = (a : ℤ) + b := by omega
    have hcenter : (143 : ℤ) + ↑(a - 143) = a := by omega
    rw [hlen, hcenter] at h
    exact ⟨_, h⟩
  · have hacap : a ≤ Box.boxHi a := by unfold Box.boxHi; omega
    by_cases hb : Box.boxHi a ≤ b
    · -- The two right-cut rows, with K₀ = 72, K₁ = 6 and K₂ = ⋯ = K₇ = 0.
      have hcost := checked_cost (in_finite_rows (by omega) hacap le_rfl (Or.inr rfl))
      have h := boxLHS_le_boxRHS_stretchRight (checked_right_cut (a := a) (by omega))
        (by decide) (by positivity) hcost (b - Box.boxHi a)
      have hlen : (a : ℤ) + ↑(Box.boxHi a) + ↑(b - Box.boxHi a) = (a : ℤ) + b := by omega
      rw [hlen] at h
      exact ⟨_, h⟩
    · -- Direct rows, either merged (a < 8) or generic (8 ≤ a < 143).
      exact ⟨_, checked_cost (in_finite_rows (by omega) hab (by omega) (Or.inl hn))⟩

/-- An integer box witness of adequate cost at every grid centre. -/
theorem exists_box_witness (n : ℕ) (hn : 150 ≤ n) (i : ℤ) (hi : i ∈ Icc (0 : ℤ) n) :
    ∃ H : ℤ → ℤ, boxLHS H n i ≤ boxRHS n := by
  obtain ⟨hi₀, hin⟩ := mem_Icc.mp hi
  let a := i.toNat
  let b := n - a
  have ha : (a : ℤ) = i := Int.toNat_of_nonneg hi₀
  have hlen : a + b = n := by dsimp [a, b]; omega
  have hlen' : (a : ℤ) + b = n := by exact_mod_cast hlen
  rcases le_total a b with hab | hba
  · obtain ⟨H, hcost⟩ := ordered_box_witness a b hab (by omega)
    unfold Adequate at hcost
    rw [hlen', ha] at hcost
    exact ⟨H, hcost⟩
  · obtain ⟨H, hcost⟩ := ordered_box_witness b a hba (by omega)
    have hcost' : boxLHS H n b ≤ boxRHS n := by
      simpa only [Adequate, add_comm (b : ℤ) a, hlen'] using hcost
    have hcenter : (n : ℤ) - b = i := by omega
    exact ⟨reflectH H n, hcenter ▸ (boxLHS_reflect H n b).le.trans hcost'⟩

/-- Lemma 4 of the 24/25 plan, for uniform weights on atoms in the closed interval. -/
theorem two_tent (n : ℕ) (hn : 150 ≤ n) (S : Finset ℕ) (y : ℕ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Icc (0 : ℝ) (n / 12)) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (n / 12)) :
    2 * (S.card * w) - n / 12 + 2 + 1 / 50 ≤
      w ^ 2 * ∑ a ∈ S, ∑ b ∈ S, W96 (y a - y b) + 25 / 2 * w * ∑ a ∈ S, W96 (z - y a) := by
  apply two_tent_of_grid n hn S y hw hy hz
  intro i hi
  obtain ⟨H, hcost⟩ := exists_box_witness n hn i hi
  exact grid_inequality_of_box_cost n i H hcost

end ErdosSwarm.Erdos530Gap96
