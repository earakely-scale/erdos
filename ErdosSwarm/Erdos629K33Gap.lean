import ErdosSwarm.Erdos629NTwo

/-!
# Ordinary and list colouring of `K₃,₃`

The bipartition gives a proper two-colouring. The Erdős–Rubin–Taylor lists on
the two parts show that the list chromatic number exceeds two.
-/

open SimpleGraph

namespace ErdosSwarm.Erdos629

/-- The chromatic number of `K₃,₃` is strictly smaller than its list chromatic number. -/
theorem chromaticNumber_lt_listChromaticNumber_k33 :
    k33.chromaticNumber < (k33.listChromaticNumber : ℕ∞) := by
  calc
    k33.chromaticNumber ≤ 2 := k33_colorable.chromaticNumber_le
    _ < (k33.listChromaticNumber : ℕ∞) :=
      ENat.natCast_lt_natCast.mpr two_lt_listChromaticNumber_k33

end ErdosSwarm.Erdos629
