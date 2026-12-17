import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic

/-!
# A two-colouring for one recorded pair in Erdős #530

In `experiments/erdos530/upper-marginal-sharp/terminal/SINGLE_PAIR.md`, edges
supported by one pair have sum `s` or length `d`. Away from the midpoint
`s / 2`, colour by the parity of the number of full steps of length `d` from
the midpoint, with opposite colours at reflected sites. We double all distances
so that the same formula works for odd and even `s`.
-/

namespace ErdosSwarm.Erdos530OnePair

/-- A graph on the integers supported by one sum and one positive length is
two-colourable if no edge touches the midpoint of the sum. -/
theorem colorable_two_of_pair (G : SimpleGraph ℤ) (s d : ℤ) (hd : 0 < d)
    (h : ∀ x y, G.Adj x y → x + y = s ∨ |x - y| = d)
    (hmid : ∀ x y, G.Adj x y → 2 * x ≠ s) : G.Colorable 2 := by
  let band (t : ℤ) : ZMod 2 := (t / (2 * d) : ℤ)
  have nextBand (t : ℤ) : band (t + 2 * d) = band t + 1 := by
    have hdiv : (t + 2 * d) / (2 * d) = t / (2 * d) + 1 := by
      simpa using Int.add_mul_ediv_right t 1 (show 2 * d ≠ 0 by omega)
    simp [band, hdiv]
  have firstBand {t : ℤ} (ht : 0 ≤ t) (hlt : t < 2 * d) : band t = 0 := by
    simp [band, Int.ediv_eq_zero_of_lt ht hlt]
  let color (x : ℤ) : ZMod 2 :=
    if 2 * x < s then band (s - 2 * x) + 1 else band (2 * x - s)
  have reflect {x y : ℤ} (hs : x + y = s) (hx : 2 * x < s) : color x ≠ color y := by
    simp [color, hx, show ¬ 2 * y < s by omega, show 2 * y - s = s - 2 * x by omega]
  have step {x y : ℤ} (hxy : y = x + d) (hy : 2 * y ≠ s) : color x ≠ color y := by
    by_cases hleft : 2 * y < s
    · have shift : s - 2 * x = (s - 2 * y) + 2 * d := by omega
      simp [color, hleft, show 2 * x < s by omega, shift, nextBand]
    by_cases hright : s ≤ 2 * x
    · have shift : 2 * y - s = (2 * x - s) + 2 * d := by omega
      simp [color, hleft, not_lt.mpr hright, shift, nextBand]
    · have bx : band (s - 2 * x) = 0 := firstBand (by omega) (by omega)
      have by' : band (2 * y - s) = 0 := firstBand (by omega) (by omega)
      simp [color, hleft, show 2 * x < s by omega, bx, by']
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  rcases h x y hxy with hs | hl
  · rcases lt_or_gt_of_ne (hmid x y hxy) with hx | hx
    · exact reflect hs hx
    · exact (reflect (x := y) (y := x) (by omega) (by omega)).symm
  · rcases (abs_eq hd.le).mp hl with hpos | hneg
    · exact (step (by omega) (hmid x y hxy)).symm
    · exact step (by omega) (hmid y x hxy.symm)

end ErdosSwarm.Erdos530OnePair
