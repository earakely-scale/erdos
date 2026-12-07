import ErdosSwarm.Erdos91ProfileEquations

/-! # Injectivity of three-distance profile decoding for Erdős #91 -/

namespace ErdosSwarm.Erdos91.ThreeDistance

variable {R : Type*} [CommRing R]

/-- Three distinct squared distances determine the digit used to label each one. -/
theorem label_injective {x y : R} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Function.Injective (label x y) := by
  simp [Function.Injective, Fin.forall_fin_succ, label, hx, hy, hxy,
    Ne.symm hx, Ne.symm hy, Ne.symm hxy]

/-- The three decoded labels determine the base-three digits of the profile index. -/
theorem decode_injective {x y : R} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Function.Injective (decode x y) := by
  intro i j h
  simp only [decode, Prod.mk.injEq, (label_injective hx hy hxy).eq_iff, Fin.mk.injEq] at h
  apply Fin.ext
  omega

end ErdosSwarm.Erdos91.ThreeDistance
