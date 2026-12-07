import ErdosSwarm

/-! Check the sunflower growth law, its infinite case and the two- and three-petal bounds. -/

open Filter ErdosSwarm.Erdos20
open scoped ENNReal Topology
open _root_.Erdos20 (f)

example {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((f n k - 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop
      (𝓝 (⨆ d : ℕ+, ((f d k - 1 : ℕ) : ℝ≥0∞) ^ (1 / ((d : ℕ) : ℝ)))) :=
  tendsto_rankRoot hk

example (k : ℕ) :
    (⨆ d : ℕ+, ((f d k - 1 : ℕ) : ℝ≥0∞) ^ (1 / ((d : ℕ) : ℝ))) < ⊤ ↔
      ∃ C : ℕ, 1 ≤ C ∧ ∀ n ≥ 1, f n k - 1 ≤ C ^ n :=
  growthRate_lt_top_iff k

example {k C : ℕ} :
    growthRate k ≤ C ↔ ∀ n ≥ 1, f n k - 1 ≤ C ^ n :=
  growthRate_le_natCast_iff

example {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ C : ℕ, 1 ≤ C → ∃ n ≥ 1, C ^ n < f n k - 1) :
    Tendsto (fun n ↦ rankRoot n k) atTop (𝓝 ⊤) := by
  have htop : growthRate k = ⊤ := by
    by_contra hne
    obtain ⟨C, hC, hbound⟩ := (growthRate_lt_top_iff k).mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨n, hn, hlt⟩ := h C hC
    exact hlt.not_ge (hbound n hn)
  simpa only [htop] using tendsto_rankRoot hk

example : growthRate 2 = 1 := growthRate_two

example : Tendsto (fun n : ℕ ↦ ((f n 2 - 1 : ℕ) : ℝ≥0∞) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  simpa only [growthRate_two, rankRoot] using tendsto_rankRoot (k := 2) le_rfl

example : ENNReal.ofReal ((20 : ℝ) ^ (1 / 3 : ℝ)) ≤ growthRate 3 := by
  rw [← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 20)]
  simpa using cubeRoot_twenty_le_growthRate_three

#print axioms ErdosSwarm.Erdos20.tendsto_rankRoot
#print axioms ErdosSwarm.Erdos20.growthRate_le_natCast_iff
#print axioms ErdosSwarm.Erdos20.growthRate_lt_top_iff
#print axioms ErdosSwarm.Erdos20.growthRate_two
#print axioms ErdosSwarm.Erdos20.cubeRoot_twenty_le_growthRate_three
