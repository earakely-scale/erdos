import ErdosSwarm

/-!
# Check: Erdős #110, `variants.de_bruijn_erdos`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos110/de_bruijn_erdos/CheckDeBruijnErdos.lean`

The FC statement `erdos_110.variants.de_bruijn_erdos` is restated token for token and proved from
the Results export. It is then applied to the complete graph on `ℕ`, which gives a finite subgraph
with chromatic number exactly `3`. The axioms of the export are pinned.
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos110.erdos_110.variants.de_bruijn_erdos :=
  @ErdosSwarm.Results.erdos_110_variants_de_bruijn_erdos

-- The same statement, written out token for token as in FC 110.lean.
section Literal

open Filter

namespace Erdos110

theorem erdos_110.variants.de_bruijn_erdos' {V : Type*} (G : SimpleGraph V)
    (hG : G.chromaticNumber = ⊤) (n : ℕ) (hn : 1 ≤ n) :
    ∃ H : G.Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = (n : ℕ∞) :=
  ErdosSwarm.Results.erdos_110_variants_de_bruijn_erdos G hG n hn

end Erdos110

end Literal

section Instance

/-- The complete graph on `ℕ` has a finite subgraph with chromatic number exactly `3`. -/
example : ∃ H : (⊤ : SimpleGraph ℕ).Subgraph, H.verts.Finite ∧ H.coe.chromaticNumber = 3 :=
  ErdosSwarm.Results.erdos_110_variants_de_bruijn_erdos (⊤ : SimpleGraph ℕ)
    (SimpleGraph.chromaticNumber_top_eq_top_of_infinite ℕ) 3 (by norm_num)

end Instance

/-- info: 'ErdosSwarm.Results.erdos_110_variants_de_bruijn_erdos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_110_variants_de_bruijn_erdos
