import FormalConjectures.ErdosProblems.«982»

/-!
# Erdős Problem 982: points on a circle

We prove `Erdos982.erdos_982.variants.concyclic`: if `n` distinct points of the plane lie on one
circle, then each of them has at least `⌊n/2⌋` distinct distances to the others.

* `fiber_card_le_two`: for a point `p i` and a distance `d`, at most two indices `j ≠ i` have
  `dist (p i) (p j) = d`. Such points lie on the circle about `c` and on the circle of radius `d`
  about `p i`; the centres differ (if `c = p i` then `R = 0` and every point equals `p i`), and two
  circles with distinct centres in the plane meet in at most two points.
* `concyclic`: the `n - 1` indices `j ≠ i` map onto the distance set with fibres of size at most
  two, so `n - 1 ≤ 2 · #distances`, which gives `⌊n/2⌋ ≤ #distances`.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos982

/-- At most two indices `j ≠ i` put `p j` at a given distance `d` from `p i`, when all the
points `p j` lie on a circle about `c`. -/
theorem fiber_card_le_two {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (c : ℝ²) (R : ℝ) (hR : ∀ j, dist (p j) c = R) (i : Fin n) (d : ℝ) :
    ((Finset.univ.erase i).filter fun j => dist (p i) (p j) = d).card ≤ 2 := by
  by_contra hlt
  obtain ⟨a, ha, b, hb, e, he, hab, hae, hbe⟩ := Finset.two_lt_card.1 (not_le.1 hlt)
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb he
  have hc : c ≠ p i := by
    rintro rfl
    have h0 : R = 0 := by simpa using (hR i).symm
    have : p a = p i := dist_eq_zero.1 ((hR a).trans h0)
    exact ha.1 (hp this)
  have hd : ∀ j, dist (p i) (p j) = d → dist (p j) (p i) = d := fun j h => by
    rw [dist_comm]; exact h
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin (r₂ := d) hc
      (fun h => hab (hp h)) (hR a) (hR b) (hR e) (hd a ha.2) (hd b hb.2) (hd e he.2) with h | h
  · exact hae (hp h).symm
  · exact hbe (hp h).symm

/-- **Erdős #982, concyclic case.** Distinct points on a common circle: every point has at least
`⌊n/2⌋` distinct distances to the other points. -/
theorem concyclic {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (c : ℝ²) (R : ℝ) (hR : ∀ j, dist (p j) c = R) (i : Fin n) :
    { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n / 2 := by
  classical
  set s : Finset (Fin n) := Finset.univ.erase i with hs
  have hset : { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) } =
      ↑(s.image fun j => dist (p i) (p j)) := by
    ext d
    simp [hs, eq_comm]
  rw [hset, Set.ncard_coe_finset]
  have hmul := Finset.card_le_mul_card_image s 2 fun d _ =>
    fiber_card_le_two p hp c R hR i d
  have hcard : s.card = n - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

end ErdosSwarm.Erdos982
