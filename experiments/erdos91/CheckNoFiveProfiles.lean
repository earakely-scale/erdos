import ErdosSwarm

/-! Root-import checks for the three-label refutations and their five-set coverage. -/

namespace ErdosSwarm.Erdos91.ThreeDistance
open Cert Replay

example {x y s : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hxy : x ≠ y) (hs : s = 1 ∨ (s = x ∧ x ≠ 4)) {S : Finset (Fin 27)}
    (hS : 5 ≤ S.card) (h : Equations x y s S) : False :=
  no_five_profiles hx0 hx1 hy0 hy1 hxy hs hS h

-- Both three-label cases in certificate.json, in the original order.
example : (refs0.length, (refs0.map (·.steps.length)).sum) = (269, 5204) := by decide +kernel
example : (refs1.length, (refs1.map (·.steps.length)).sum) = (308, 11771) := by decide +kernel

-- The last nonempty level includes the four-profile wheel and heptagon configurations.
example : (survivors (refs0.map Ref.P) 4).length = 8 := by decide +kernel
example : (survivors (refs1.map Ref.P) 4).length = 3 := by decide +kernel

#print axioms no_five_profiles

end ErdosSwarm.Erdos91.ThreeDistance
