import FormalConjectures.ErdosProblems.«214»

/-!
# Discs avoiding unit distances for Erdős Problem 232

The hexagonal lattice construction uses open discs of radius `1 / 2`. Points in one disc
are less than a unit apart. Points in distinct discs are more than a unit apart whenever
their centres are at least two units apart.
-/

namespace ErdosSwarm.Erdos232

local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- Open discs of radius `1 / 2` avoid unit distances if their centres are at least `2` apart. -/
theorem unitDistanceAvoiding_iUnion_ball {ι : Type*} (c : ι → P)
    (hc : Pairwise fun i j => 2 ≤ dist (c i) (c j)) :
    Erdos214.UnitDistanceAvoiding (⋃ i, Metric.ball (c i) (1 / 2)) := by
  intro x hx y hy
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
  rw [Metric.mem_ball] at hxi hyj
  by_cases hij : i = j
  · subst j
    exact ne_of_lt (by linarith [dist_triangle_right x y (c i)])
  · have hpath := dist_triangle4 (c i) x y (c j)
    rw [dist_comm (c i) x] at hpath
    exact ne_of_gt (by linarith [hc hij])

/-- The open disc of radius `1 / 2` about any point avoids unit distances. -/
theorem unitDistanceAvoiding_ball (x : P) :
    Erdos214.UnitDistanceAvoiding (Metric.ball x (1 / 2)) := by
  simpa only [Set.iUnion_const] using
    unitDistanceAvoiding_iUnion_ball (fun _ : Unit => x) Subsingleton.pairwise

end ErdosSwarm.Erdos232
