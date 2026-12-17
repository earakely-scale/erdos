import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic

/-!
# Two-colourings of integer graphs with a fixed edge length or sum

In (T5) of `experiments/erdos530/upper-marginal-sharp/terminal/NOTES.md`, record
edges arise from sums and differences. For a single positive length `d`, the
parity of `x / d` changes across every edge. For a single sum `s`, exactly one
endpoint `x` of each edge satisfies `2 * x < s`.
-/

namespace ErdosSwarm.Erdos530OneLength

/-- An integer graph whose edges all have the same positive length is two-colourable. -/
theorem colorable_two_of_length (G : SimpleGraph ℤ) (d : ℤ) (hd : 0 < d)
    (h : ∀ x y, G.Adj x y → |x - y| = d) : G.Colorable 2 := by
  let color (x : ℤ) : ZMod 2 := (x / d : ℤ)
  have step (x : ℤ) : color (x + d) ≠ color x := by
    have hdiv : (x + d) / d = x / d + 1 := by
      simpa using Int.add_mul_ediv_right x 1 hd.ne'
    simp [color, hdiv]
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y hxy
  rcases (abs_eq hd.le).mp (h x y hxy) with hpos | hneg
  · rw [show x = y + d by omega]
    exact step y
  · rw [show y = x + d by omega]
    exact (step x).symm

/-- A fixed endpoint sum determines the neighbour of each incident vertex. -/
theorem eq_of_adj_of_sum (G : SimpleGraph ℤ) (s : ℤ) (h : ∀ x y, G.Adj x y → x + y = s)
    {x y z : ℤ} (hy : G.Adj x y) (hz : G.Adj x z) : y = z :=
  add_left_cancel ((h x y hy).trans (h x z hz).symm)

/-- An integer graph whose edges all have the same endpoint sum is two-colourable. -/
theorem colorable_two_of_sum (G : SimpleGraph ℤ) (s : ℤ) (h : ∀ x y, G.Adj x y → x + y = s) :
    G.Colorable 2 := by
  let coloring : G.Coloring Bool := SimpleGraph.Coloring.mk (fun x => decide (2 * x < s)) (by
    intro x y hxy
    have hsum := h x y hxy
    have hne := G.ne_of_adj hxy
    simp only [ne_eq, decide_eq_decide]
    omega)
  simpa using coloring.colorable

end ErdosSwarm.Erdos530OneLength
