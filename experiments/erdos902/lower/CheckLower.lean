import ErdosSwarm

/-!
# Check: Erdős #902, `f(2) = 7` and Erdős's lower bound `2^(n+1) - 1 ≤ f(n)`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos902/lower/CheckLower.lean`
-/

-- The Results export against the pinned statement.
example : type_of% @_root_.Erdos902.erdos_902.variants.f_two :=
  ErdosSwarm.Results.erdos_902_variants_f_two

-- The same statement written out.
example : Erdos902.f 2 = 7 := ErdosSwarm.Results.erdos_902_variants_f_two

example : type_of% @_root_.Erdos902.erdos_902.variants.erdos_lower :=
  ErdosSwarm.Results.erdos_902_variants_erdos_lower

-- The same statement written out (binders as in pinned 902.lean, line 140).
example (n : ℕ) : 2 ^ (n + 1) - 1 ≤ Erdos902.f n :=
  ErdosSwarm.Results.erdos_902_variants_erdos_lower n

example : ∀ n, 2 ^ (n + 1) - 1 ≤ Erdos902.f n := ErdosSwarm.Results.erdos_902_variants_erdos_lower

-- Instances: f 3 ≥ 15 (Szekeres's f 3 = 19 is open in this repo) and f 4 ≥ 31.
example : 15 ≤ Erdos902.f 3 := ErdosSwarm.Results.erdos_902_variants_erdos_lower 3
example : 31 ≤ Erdos902.f 4 := ErdosSwarm.Results.erdos_902_variants_erdos_lower 4

-- Erdős's existence theorem: some tournament has property S_n, for every n.
example (n : ℕ) : ∃ m, n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧ Erdos902.HasPropertyS G n :=
  ErdosSwarm.Erdos902.exists_hasPropertyS n

-- The general bound on a vertex set, at n = 3: a tournament with property S₃ on at least three
-- vertices has at least 15.
example {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U : Finset V} (hS : ErdosSwarm.Erdos902.SOn G U 3) (hU : 3 ≤ U.card) : 15 ≤ U.card :=
  ErdosSwarm.Erdos902.two_pow_succ_sub_one_le_card hG 3 hS hU

-- The conditional bound on f: 2^(n+1) - 1 ≤ f n once some tournament has property S_n.
example (n : ℕ)
    (hne : {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧
      Erdos902.HasPropertyS G n}.Nonempty) : 2 ^ (n + 1) - 1 ≤ Erdos902.f n :=
  ErdosSwarm.Erdos902.two_pow_succ_sub_one_le_f hne

-- f 1 = 3 (proved upstream) agrees with the bound at n = 1.
example : 2 ^ (1 + 1) - 1 ≤ Erdos902.f 1 := by
  rw [Erdos902.erdos_902.variants.f_one]; norm_num

#print axioms ErdosSwarm.Results.erdos_902_variants_f_two
#print axioms ErdosSwarm.Results.erdos_902_variants_erdos_lower
#print axioms ErdosSwarm.Erdos902.exists_hasPropertyS
#print axioms ErdosSwarm.Erdos902.two_pow_succ_sub_one_le_card
#print axioms ErdosSwarm.Erdos902.two_pow_succ_sub_one_le_f
