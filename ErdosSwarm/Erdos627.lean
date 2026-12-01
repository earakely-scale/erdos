import Mathlib

/-!
# Erdős Problem 627: basic facts about chromatic number and independence number
-/

namespace ErdosSwarm.Erdos627

open SimpleGraph

/-- `n ≤ χ(G) · α(G)`: every colour class of an optimal colouring is independent, so has at most
`α(G)` vertices. -/
theorem card_le_chromaticNumber_mul_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  have hfib : ∀ c : Fin G.chromaticNumber.toNat,
      (Finset.univ.filter fun v => C v = c).card ≤ G.indepNum := by
    intro c
    apply IsIndepSet.card_le_indepNum
    have := C.isIndepSet_colorClass c
    simpa [Coloring.colorClass] using this
  calc Fintype.card V
      = ∑ c : Fin G.chromaticNumber.toNat, (Finset.univ.filter fun v => C v = c).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (C v))
    _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun c _ => hfib c
    _ = G.chromaticNumber.toNat * G.indepNum := by simp

end ErdosSwarm.Erdos627
