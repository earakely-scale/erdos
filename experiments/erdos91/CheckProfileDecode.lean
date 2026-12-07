import ErdosSwarm

/-! Root-import checks for three-distance profile decoding for Erdős #91. -/

namespace ErdosSwarm.Erdos91.ThreeDistance

variable {R : Type*} [CommRing R]

example {x y : R} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Function.Injective (label x y) :=
  label_injective hx hy hxy

example {x y : R} (hx : x ≠ 1) (hy : y ≠ 1) (hxy : x ≠ y) :
    Function.Injective (decode x y) :=
  decode_injective hx hy hxy

#print axioms label_injective
#print axioms decode_injective

end ErdosSwarm.Erdos91.ThreeDistance
