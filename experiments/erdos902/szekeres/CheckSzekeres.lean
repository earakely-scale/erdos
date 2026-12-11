import ErdosSwarm

/-!
# Check: Erdős #902, Szekeres's bound `(n+2)·2^(n-1) - 1 ≤ f(n)`, `f(3) = 19` and `n 2^n ≪ f(n)`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos902/szekeres/CheckSzekeres.lean`
-/

-- The Results exports against the pinned statements.
example : type_of% @_root_.Erdos902.erdos_902.variants.szekeres_f_three :=
  ErdosSwarm.Results.erdos_902_variants_szekeres_f_three

example : type_of% @_root_.Erdos902.erdos_902.variants.szekeres_lower :=
  ErdosSwarm.Results.erdos_902_variants_szekeres_lower

-- The same statements written out (as in pinned 902.lean).
example : Erdos902.f 3 = 19 := ErdosSwarm.Results.erdos_902_variants_szekeres_f_three

example : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, c * n * 2 ^ n ≤ (Erdos902.f n : ℝ) :=
  ErdosSwarm.Results.erdos_902_variants_szekeres_lower

-- The general bound on f.
example (n : ℕ) (hn : 1 ≤ n) : (n + 2) * 2 ^ (n - 1) - 1 ≤ Erdos902.f n :=
  ErdosSwarm.Erdos902.szekeres_le_f n hn

-- Instances: f 4 ≥ 47 and f 5 ≥ 111 (Erdős's bound gives 31 and 63).
example : 47 ≤ Erdos902.f 4 := by simpa using ErdosSwarm.Erdos902.szekeres_le_f 4 (by norm_num)
example : 111 ≤ Erdos902.f 5 := by simpa using ErdosSwarm.Erdos902.szekeres_le_f 5 (by norm_num)

-- The bound agrees with f 1 = 3 (upstream) and f 2 = 7 (Results) at n = 1, 2.
example : (1 + 2) * 2 ^ (1 - 1) - 1 ≤ Erdos902.f 1 := by
  rw [Erdos902.erdos_902.variants.f_one]; norm_num
example : (2 + 2) * 2 ^ (2 - 1) - 1 = Erdos902.f 2 := by
  rw [ErdosSwarm.Results.erdos_902_variants_f_two]; norm_num

-- The key step on a vertex set: in a tournament with property S₃ on at least three vertices,
-- every pair has at least four common dominators, and there are at least 19 vertices.
example {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U X : Finset V} (hS : ErdosSwarm.Erdos902.SOn G U 3) (hU : 3 ≤ U.card) (hXU : X ⊆ U)
    (hX : X.card = 2) : 4 ≤ (ErdosSwarm.Erdos902.dom G U X).card :=
  ErdosSwarm.Erdos902.succ_le_card_dom hG hS hU hXU (by omega)

example {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    {U : Finset V} (hS : ErdosSwarm.Erdos902.SOn G U 3) (hU : 3 ≤ U.card) : 19 ≤ U.card := by
  simpa using ErdosSwarm.Erdos902.szekeres_le_card hG (by norm_num) hS hU

-- The common dominators are the vertices of U outside X that beat all of X.
example {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (U X : Finset V) (v : V) :
    v ∈ ErdosSwarm.Erdos902.dom G U X ↔ v ∈ U ∧ v ∉ X ∧ ∀ x ∈ X, G.Adj v x := by
  simp [ErdosSwarm.Erdos902.dom]

-- The Paley tournament on ℤ/19 uses the nine nonzero squares.
example : ErdosSwarm.Erdos902.sq19 = (Finset.univ.filter (fun x : Fin 19 => x ≠ 0)).image (· ^ 2) := by
  decide

/--
info: 'ErdosSwarm.Results.erdos_902_variants_szekeres_f_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_902_variants_szekeres_f_three

/--
info: 'ErdosSwarm.Results.erdos_902_variants_szekeres_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_902_variants_szekeres_lower

/--
info: 'ErdosSwarm.Erdos902.szekeres_le_f' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos902.szekeres_le_f
