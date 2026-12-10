import ErdosSwarm.Erdos934EdgeGrowth

/-!
# Monotonicity of the far-edge threshold in Erdős Problem 934

FC's `Erdos934.h t d` is the infimum of the set of edge counts `m` such that every graph
with maximum degree at most `d` and at least `m` edges has two edges at distance at least
`t`. This set is nonempty for every `t` and `d`, including `t = 0`: by the edge-growth bound
`ncard_edgeSet_lt_two_mul_geom_sum`, it contains `2 * ∑ j ∈ range (t + 1), (d - 1) ^ j`.
So `h t d` itself lies in the set (`hasFarEdges_of_h_le_ncard`).

* Two edges at distance at least `t + 1` are at distance at least `t`, so `h (t + 1) d`
  lies in the set for `(t, d)`, and `h t d ≤ h (t + 1) d`.
* A graph of maximum degree at most `d` has maximum degree at most `d + 1`, so `h t (d + 1)`
  lies in the set for `(t, d)`, and `h t d ≤ h t (d + 1)`.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- `h t d` belongs to its own defining set: every graph with maximum degree at most `d`
and at least `h t d` edges has two edges at distance at least `t`. -/
theorem hasFarEdges_of_h_le_ncard {t d n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hcard : h t d ≤ G.edgeSet.ncard) :
    HasFarEdges G t := by
  have hne : {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}.Nonempty :=
    ⟨2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j, fun n G hdeg hcard => by
      by_contra hfar
      exact (ncard_edgeSet_lt_two_mul_geom_sum G hdeg hfar).not_ge hcard⟩
  exact Nat.sInf_mem hne n G hdeg hcard

/-- The far-edge threshold does not decrease when the distance grows by one. -/
theorem h_le_h_succ_dist (t d : ℕ) : h t d ≤ h (t + 1) d := by
  apply h_le
  intro n G hdeg hcard
  obtain ⟨u, v, w, x, huv, hwx, hfar⟩ := hasFarEdges_of_h_le_ncard G hdeg hcard
  have ht : (t : ℕ∞) ≤ ((t + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ t
  exact ⟨u, v, w, x, huv, hwx, fun a ha b hb => ht.trans (hfar a ha b hb)⟩

/-- The far-edge threshold does not decrease when the maximum degree grows by one. -/
theorem h_le_h_succ_degree (t d : ℕ) : h t d ≤ h t (d + 1) := by
  apply h_le
  intro n G hdeg hcard
  exact hasFarEdges_of_h_le_ncard G (fun v => (hdeg v).trans (Nat.le_succ d)) hcard

/-- `h t d` is monotone in the distance `t`. -/
theorem h_monotone_dist (d : ℕ) : Monotone fun t => h t d :=
  monotone_nat_of_le_succ fun t => h_le_h_succ_dist t d

/-- `h t d` is monotone in the maximum degree `d`. -/
theorem h_monotone_degree (t : ℕ) : Monotone (h t) :=
  monotone_nat_of_le_succ (h_le_h_succ_degree t)

end ErdosSwarm.Erdos934
