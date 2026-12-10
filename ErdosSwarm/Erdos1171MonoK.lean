import FormalConjectures.ErdosProblems.«1171»

/-!
# Monotonicity in the number of colors for Erdős #1171

A coloring with `j` nonzero colors also uses at most `k` when `j ≤ k`.
A monochromatic triangle contains an edge, so its color occurs in the original coloring.
-/

open Cardinal

universe u

namespace ErdosSwarm.Erdos1171

/-- An ordinal Ramsey bound with `k` triangle colors holds with any `j ≤ k`. -/
theorem mono_k {α β : Ordinal.{u}} {j k : ℕ} (hjk : j ≤ k)
    (hk : OrdinalMultiColorRamsey α β 3 k) : OrdinalMultiColorRamsey α β 3 j := by
  intro col
  have hinj := Fin.castLE_injective (Nat.succ_le_succ hjk)
  obtain ⟨A, hmono, htype⟩ | ⟨i, A, hmono, hcard⟩ :=
    hk (Fin.castLE (Nat.succ_le_succ hjk) ∘ col)
  · refine Or.inl ⟨A, ?_, htype⟩
    exact fun x hx y hy hxy => hinj (hmono x hx y hy hxy)
  · have htwo : 2 ≤ #A := by rw [hcard]; norm_num
    obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.mp htwo
    have hedge : (col s(x.val, y.val)).val = i.val + 1 :=
      congrArg Fin.val (hmono x x.property y y.property (Subtype.coe_ne_coe.mpr hxy))
    have hlt := (col s(x.val, y.val)).isLt
    rw [hedge] at hlt
    refine Or.inr ⟨⟨i.val, Nat.lt_of_succ_lt_succ hlt⟩, A, ?_, hcard⟩
    exact fun a ha b hb hab => hinj (hmono a ha b hb hab)

end ErdosSwarm.Erdos1171
