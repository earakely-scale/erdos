import ErdosSwarm

/-!
# Public interface for the cyclic construction in Erdős #712

At class sizes `0`, `1`, `2` and `3`, the construction gives lower bounds `0`, `1`, `14` and `54`.
-/

open ErdosSwarm.Erdos712

example (m : ℕ) : (cyclicTripleFamily m).IsUniform 3 := cyclicTripleFamily_uniform m

example (m : ℕ) : ¬ (cyclicTripleFamily m).ContainsCompleteHypergraph 3 4 :=
  cyclicTripleFamily_free m

example (m : ℕ) : (cyclicTripleFamily m).card = m ^ 3 + 3 * m.choose 2 * m :=
  card_cyclicTripleFamily m

example : ({0, 2, 4} : Finset (Fin 6)) ∈ cyclicTripleFamily 2 := by decide

example : ({0, 1, 2} : Finset (Fin 6)) ∈ cyclicTripleFamily 2 := by decide

example : ({0, 1, 4} : Finset (Fin 6)) ∉ cyclicTripleFamily 2 := by decide

example (m : ℕ) :
    m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3 * m) 3 4 :=
  cyclic_triples_le_cliqueExtremalNumber m

example : 0 ≤ Hypergraph.cliqueExtremalNumber 0 3 4 := cyclic_triples_le_cliqueExtremalNumber 0

example : 1 ≤ Hypergraph.cliqueExtremalNumber 3 3 4 := cyclic_triples_le_cliqueExtremalNumber 1

example : 14 ≤ Hypergraph.cliqueExtremalNumber 6 3 4 := cyclic_triples_le_cliqueExtremalNumber 2

example : 54 ≤ Hypergraph.cliqueExtremalNumber 9 3 4 := cyclic_triples_le_cliqueExtremalNumber 3

/-- info: 'ErdosSwarm.Erdos712.cyclic_triples_le_cliqueExtremalNumber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos712.cyclic_triples_le_cliqueExtremalNumber
