import Mathlib.Analysis.Convex.Hull
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum

/-!
# A stable-set polytope certificate for the terminal graph S1 in Erdős #530

S1 is a seven-cycle with two vertices replaced by adjacent twins. Give each fibre total
mass one half. A clique meets at most two consecutive fibres. An induced cycle of length
at least four uses at most one vertex from each twin pair, so it runs through all seven
fibres and has mass three. The whole graph has mass seven halves, and the maximum
independent-set size is three.

The graph and its arithmetic realization come from
`experiments/erdos530/upper-marginal-sharp/terminal/REACH.md`.
-/

namespace ErdosSwarm.Erdos530S1

/-- The positions on the underlying seven-cycle, indexed by the nine vertex labels. -/
private def fibre : Fin 9 → Fin 7 := ![0, 1, 5, 5, 3, 3, 2, 6, 4]

/-- The clique blow-up of the seven-cycle at positions three and five. -/
def s1 : SimpleGraph (Fin 9) where
  Adj u v := u ≠ v ∧ (fibre u = fibre v ∨ (SimpleGraph.cycleGraph 7).Adj (fibre u) (fibre v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun hadj => hadj.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- S1 adjacency is decidable from the two fibre indices. -/
instance : DecidableRel s1.Adj := fun _ _ => by
  unfold s1
  infer_instance

/-- Each singleton fibre receives one half. Each vertex of a twin fibre receives one quarter. -/
def s1Point (v : Fin 9) : ℚ := if fibre v = 3 ∨ fibre v = 5 then 1 / 4 else 1 / 2

/-- A hole is an induced cycle of length at least four. Its induced graph is connected
and every vertex has exactly two neighbours in the vertex set. -/
def IsHole {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Prop :=
  4 ≤ S.card ∧ (∀ v ∈ S, (S.filter (G.Adj v)).card = 2) ∧ (G.induce (S : Set V)).Connected

/-- The size, induced degree and connectivity conditions of a finite hole are decidable. -/
instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (IsHole G S) := by
  unfold IsHole
  infer_instance

/-- The total mass of the seven fibres is seven halves. -/
theorem s1Point_sum : ∑ v, s1Point v = 7 / 2 := by decide +kernel

/-- Every coordinate of the certificate is nonnegative. -/
theorem s1Point_nonneg (v : Fin 9) : 0 ≤ s1Point v := by
  unfold s1Point
  split <;> norm_num

/-- Every clique in S1 has mass at most one. -/
theorem s1Point_clique (S : Finset (Fin 9)) (hS : s1.IsClique (S : Set (Fin 9))) :
    ∑ v ∈ S, s1Point v ≤ 1 := by
  revert S
  decide +kernel

/-- The point satisfies the odd-hole inequality on every induced odd cycle of length ≥ 5. -/
theorem s1Point_oddHole (S : Finset (Fin 9)) (hS : IsHole s1 S) (hodd : Odd S.card) :
    ∑ v ∈ S, s1Point v ≤ ((S.card : ℚ) - 1) / 2 := by
  have bound : ∀ T : Finset (Fin 9), 4 ≤ T.card → Odd T.card →
      (∀ v ∈ T, (T.filter (s1.Adj v)).card = 2) →
      ∑ v ∈ T, s1Point v ≤ ((T.card : ℚ) - 1) / 2 := by decide +kernel
  exact bound S hS.1 hodd hS.2.1

/-- Every independent set in S1 has cardinality at most three. -/
theorem s1_indep_card_le (S : Finset (Fin 9)) (hS : s1.IsIndepSet (S : Set (Fin 9))) :
    S.card ≤ 3 := by
  revert S
  decide +kernel

/-- The independent set at cycle positions zero, two and four attains the bound. -/
theorem s1_exists_indep_card_three :
    ∃ S : Finset (Fin 9), s1.IsIndepSet (S : Set (Fin 9)) ∧ S.card = 3 :=
  ⟨{0, 6, 8}, by decide⟩

/-- The sum of coordinates separates the point from the convex hull of independent-set
indicators. -/
theorem s1Point_not_mem_stab : s1Point ∉ convexHull ℚ
    ((fun S : Finset (Fin 9) => fun v => if v ∈ S then (1 : ℚ) else 0) ''
      {S | s1.IsIndepSet (S : Set (Fin 9))}) := by
  have halfSpace : Convex ℚ {y : Fin 9 → ℚ | ∑ v, y v ≤ 3} :=
    convex_halfSpace_le
      ⟨fun x y => Finset.sum_add_distrib, fun a x => by simp [Finset.mul_sum]⟩ 3
  intro h
  have hle : ∑ v, s1Point v ≤ 3 := by
    refine convexHull_min ?_ halfSpace h
    rintro _ ⟨S, hS, rfl⟩
    change (∑ v : Fin 9, if v ∈ S then (1 : ℚ) else 0) ≤ 3
    simpa using (show (S.card : ℚ) ≤ 3 by exact_mod_cast s1_indep_card_le S hS)
  rw [s1Point_sum] at hle
  norm_num at hle

end ErdosSwarm.Erdos530S1
