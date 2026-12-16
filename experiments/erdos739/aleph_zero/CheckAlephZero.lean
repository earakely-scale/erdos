import ErdosSwarm

/-!
# Checks for Erdős Problem 739, `variants.aleph_zero`

The FC statement `erdos_739.variants.aleph_zero` is restated token for token and proved from the
Results export. It is then specialised to graphs on `ℝ`, and the export is combined with
`chromaticCardinal_le_aleph0` to show that the subgraph it gives is not finitely colourable. The
axioms of the export are pinned.
-/

open Cardinal SimpleGraph

universe u

namespace Erdos739

theorem erdos_739.variants.aleph_zero' :
    ∀ (V : Type u) (G : SimpleGraph V), ℵ₀ < G.chromaticCardinal →
      ∃ H : G.Subgraph, H.coe.chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_739_variants_aleph_zero

end Erdos739

/-- The statement at `V = ℝ`. -/
example (G : SimpleGraph ℝ) (hG : ℵ₀ < G.chromaticCardinal) :
    ∃ H : G.Subgraph, H.coe.chromaticCardinal = ℵ₀ :=
  ErdosSwarm.Results.erdos_739_variants_aleph_zero ℝ G hG

/-- The subgraph given by the export is not `n`-colourable for any `n : ℕ`. -/
example (G : SimpleGraph ℝ) (hG : ℵ₀ < G.chromaticCardinal) :
    ∃ H : G.Subgraph, ∀ n : ℕ, ¬ H.coe.Colorable n := by
  obtain ⟨H, hH⟩ := ErdosSwarm.Results.erdos_739_variants_aleph_zero ℝ G hG
  refine ⟨H, fun n hn => ?_⟩
  have := ErdosSwarm.Erdos739AlephZero.chromaticCardinal_le_of_colorable hn
  rw [hH] at this
  exact (not_le.2 (natCast_lt_aleph0 (n := n))) this

/-- info: 'ErdosSwarm.Results.erdos_739_variants_aleph_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_739_variants_aleph_zero
