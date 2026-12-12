import ErdosSwarm.Erdos530Gap9295.Data
import ErdosSwarm.Erdos530Gap93.StretchRows

/-!
# G3′ at the even lengths `n ≥ 300` (Erdős #530, 0.9295 row)

Brief G3′ of `Erdos530Gap9295/PLAN.md`: `stretch_rows : BaseRows → AllRows`, against
`Data.lean` (gain `β = 2721/10000`, `300 ≤ n`, `2 ∣ n`).

This is Gap93's `stretch_rows` (`Erdos530Gap93/StretchRows.lean`). Inserting `h` unit charges
raises both `rowCost` and the length by exactly `h`, so the gain `β` is untouched
(`rowOK_of_cost`), and the proof only passes the length hypotheses through to `BaseRows`.
The stretching lemmas `img_choice`, `cost_stretch_right`, `cost_stretch_left`,
`unitNear_of_shoulder` and `unitNear_ins` are Gap93's `Stretch`, used unchanged. Only the two
steps that mention `RowOK` (`rowOK_of_cost`, `rowOK_cast`) are restated for the Gap9295
`RowOK`.
-/

namespace ErdosSwarm.Erdos530Gap9295

open ErdosSwarm.Erdos530Gap93 (Nodes rowCost)
open ErdosSwarm.Erdos530Gap93.Stretch (UnitNear img_choice unitNear_of_shoulder unitNear_ins
  cost_stretch_right cost_stretch_left)
open ErdosSwarm.Erdos530Gap94.Stretch (ext stretch ext_stretch)

namespace Stretch

/-- Gap93's `Stretch.rowOK_of_cost` for the Gap9295 `RowOK`. -/
theorem rowOK_of_cost {n n' i i' s s' : ℕ} {c : Nodes n → ℝ} {c' : Nodes n' → ℝ} {h : ℕ}
    (hn : n' = n + h) (hcost : rowCost n' i' s' c' = rowCost n i s c + h) (hc : RowOK n i s c) :
    RowOK n' i' s' c' := by
  unfold RowOK at hc ⊢
  rw [hcost, hn]
  push_cast
  linarith

/-- Gap93's `Stretch.rowOK_cast` for the Gap9295 `RowOK`. -/
theorem rowOK_cast {n₁ n₂ i₁ i₂ s : ℕ} (hn : n₁ = n₂) (hi : i₁ = i₂) {c : Nodes n₁ → ℝ}
    (h : RowOK n₁ i₁ s c) : ∃ c' : Nodes n₂ → ℝ, RowOK n₂ i₂ s c' := by
  subst hn hi
  exact ⟨c, h⟩

end Stretch

open Stretch in
/-- G3′. Stretch the base rows (`300 ≤ n`, `2 ∣ n`, and the capped centers) to every row. -/
theorem stretch_rows (hb : BaseRows) : AllRows := by
  intro n i s hn h2 hi hs
  by_cases h1 : n - i ≤ 768
  · obtain ⟨c, hc, -, -⟩ := hb i (n - i) (by omega) h1 (by omega)
      (Or.inl (by rwa [show i + (n - i) = n by omega])) s (by omega)
    exact rowOK_cast (by omega) rfl hc
  by_cases h3 : i ≤ 768
  · -- stretch the right arm of the `(i, 768)` base at its shoulder `i + 384`
    obtain ⟨s₀, hs₀, himg⟩ := img_choice (n := i + 768) (h := n - i - 768) (by omega)
      (show s ≤ i + 768 + (n - i - 768) by omega)
    obtain ⟨c, hc, hsh, -⟩ := hb i 768 h3 le_rfl (by omega) (Or.inr rfl) s₀ hs₀
    have hf := unitNear_of_shoulder (hsh rfl) (by omega) (by omega)
    exact rowOK_cast (by omega) rfl (rowOK_of_cost rfl
      (cost_stretch_right c (by omega) (by omega) hf himg) hc)
  · -- stretch the `(768, 768)` base at `1152`, then at the left shoulder `384`
    obtain ⟨s₁, hs₁, himg₁⟩ := img_choice (n := 1536 + (n - i - 768)) (h := i - 768) (by omega)
      (show s ≤ 1536 + (n - i - 768) + (i - 768) by omega)
    obtain ⟨s₀, hs₀, himg₀⟩ := img_choice (n := 1536) (h := n - i - 768) (by omega) hs₁
    obtain ⟨c, hc, hR, hL⟩ := hb 768 768 le_rfl le_rfl (by omega) (Or.inr rfl) s₀ hs₀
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

end ErdosSwarm.Erdos530Gap9295
