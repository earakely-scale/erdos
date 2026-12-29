import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A Sidon set from the units of a ring (Erdős Problem 530)

In Ruzsa's construction (see Park, §2, Zenodo 10.5281/zenodo.24528338),
the two coordinates of a pair sum determine the product and sum of the units.
Using the units themselves as indices removes the need to choose a generator.
-/

namespace ErdosSwarm

theorem isSidon_range_units {R : Type*} [CommRing R] [NoZeroDivisors R] :
    IsSidon (Set.range fun u : Rˣ => (Additive.ofMul u, (u : R))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ h
  have hmul : (a : R) * c = (b : R) * d :=
    congrArg (fun p : Additive Rˣ × R => (p.1.toMul : R)) h
  have hadd : (a : R) + c = (b : R) + d := congrArg Prod.snd h
  have hzero : ((a : R) - b) * ((a : R) - d) = 0 := by
    linear_combination (a : R) * hadd - hmul
  rcases mul_eq_zero.mp hzero with hab | had
  · have : a = b := Units.ext (sub_eq_zero.mp hab)
    subst b
    exact Or.inl ⟨rfl, add_left_cancel h⟩
  · have : a = d := Units.ext (sub_eq_zero.mp had)
    subst d
    exact Or.inr ⟨rfl, add_left_cancel (h.trans (add_comm _ _))⟩

end ErdosSwarm
