import ErdosSwarm

/-!
Fixture for Erdős #611, `variants.bollobas_erdos` (Bollobás–Erdős): if every maximal clique of a
graph on `n` vertices has at least `n + 3 - 2√n` vertices, then `τ(G) = 1`.
Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos611.erdos_611.variants.bollobas_erdos :=
  ErdosSwarm.Results.erdos_611_variants_bollobas_erdos

example : type_of% @_root_.Erdos611.erdos_611.variants.bollobas_erdos :=
  ErdosSwarm.Erdos611.bollobas_erdos

open Filter

namespace Erdos611

-- the FC statement, token for token (FC 611.lean:93-96, inside `namespace Erdos611`, under
-- FC's `open Filter`)
example :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      AllMaximalCliquesAtLeast G ((n : ℝ) + 3 - 2 * Real.sqrt (n : ℝ)) →
        G.cliqueTransversalNumber = 1 :=
  ErdosSwarm.Results.erdos_611_variants_bollobas_erdos

end Erdos611

open ErdosSwarm.Erdos611 SimpleGraph Finset

-- the hypothesis is met (not vacuous): in the complete graph on `Fin 4` every maximal clique is
-- all of `Fin 4`, with `4 ≥ 4 + 3 - 2√4 = 3` vertices, so the export gives `τ(⊤) = 1`
example : (⊤ : SimpleGraph (Fin 4)).cliqueTransversalNumber = 1 := by
  apply ErdosSwarm.Results.erdos_611_variants_bollobas_erdos 4
  rintro k ⟨S, hS, rfl⟩
  have hS4 : S = univ := by
    ext v
    simp only [mem_univ, iff_true]
    exact mem_of_universal (G := ⊤) (fun w hw => (top_adj v w).2 (Ne.symm hw)) hS
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hS4, h4]
  norm_num

-- the core bound: a smallest maximal clique `I` in a graph with no vertex adjacent to all others
-- has `4 |I| ≤ (|Iᶜ| + 1)²`
example {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (I : Finset V)
    (hI : Maximal (fun T : Finset V => G.IsClique (T : Set V)) I)
    (hmin : ∀ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S →
      I.card ≤ S.card)
    (hnu : ∀ v : V, ∃ w, w ≠ v ∧ ¬ G.Adj v w) :
    4 * I.card ≤ (Iᶜ.card + 1) ^ 2 :=
  four_mul_card_le_of_minimal hI hmin hnu

-- on `Fin 4` with no edges there is no vertex adjacent to all others, so some maximal clique
-- (a single vertex) has fewer than `4 + 3 - 2√4 = 3` vertices
example : ¬ ∀ S : Finset (Fin 4),
    Maximal (fun T : Finset (Fin 4) => (⊥ : SimpleGraph (Fin 4)).IsClique (T : Set (Fin 4))) S →
      (Fintype.card (Fin 4) : ℝ) + 3 - 2 * Real.sqrt (Fintype.card (Fin 4)) ≤ S.card := by
  intro h
  obtain ⟨v, hv⟩ := exists_universal h
  exact (hv (v + 1) (by omega)).elim

-- a vertex adjacent to all others meets every maximal clique, and then `τ = 1` as soon as some
-- maximal clique has two vertices
example {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V} (hv : ∀ w, w ≠ v → G.Adj v w)
    (hbig : ∃ s, G.IsBigMaximalClique s) : G.cliqueTransversalNumber = 1 :=
  cliqueTransversalNumber_eq_one_of_universal hv hbig

/--
info: 'ErdosSwarm.Results.erdos_611_variants_bollobas_erdos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_611_variants_bollobas_erdos
