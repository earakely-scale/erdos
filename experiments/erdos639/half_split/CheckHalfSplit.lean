import ErdosSwarm

/-!
Fixture for `ErdosSwarm/Erdos639HalfSplit.lean`: the half-split colouring of `K_n` leaves
exactly `n ^ 2 / 4` edges uncovered for `n ≥ 6`. With FC's `erdos_639.variants.ten_le` as a
hypothesis, this gives the `n ≥ 10` branch of FC's `erdos_639.variants.exact`
(`FormalConjectures/ErdosProblems/639.lean:81`). The fixture restates the three theorems,
derives the `n = 7` instance, and pins the axioms.
-/

open ErdosSwarm.Erdos639HalfSplit

example {n : ℕ} (hn : 6 ≤ n) :
    (Erdos639.uncoveredEdges (halfColouring n)).ncard = n ^ 2 / 4 :=
  ncard_uncoveredEdges_halfColouring hn

example {n : ℕ} (hn : 6 ≤ n) :
    ∃ C : Sym2 (Fin n) → Fin 2, (Erdos639.uncoveredEdges C).ncard = n ^ 2 / 4 :=
  exists_uncoveredEdges_ncard_eq hn

example (h : type_of% @Erdos639.erdos_639.variants.ten_le) {n : ℕ} (hn : 10 ≤ n) :
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (Erdos639.uncoveredEdges C).ncard)
      (n ^ 2 / 4) :=
  isGreatest_of_ten_le h hn

/-- The colouring on a pair, by definition. -/
example (n : ℕ) (x y : Fin n) :
    halfColouring n s(x, y) = if (x.val < n / 2 ↔ y.val < n / 2) then 1 else 0 :=
  halfColouring_mk x y

/-- The `n = 7` instance: sides `{0, 1, 2}` and `{3, 4, 5, 6}`, so `3 · 4 = 12` cross edges. -/
example : (Erdos639.uncoveredEdges (halfColouring 7)).ncard = 12 := by
  rw [ncard_uncoveredEdges_halfColouring (by norm_num)]; norm_num

/--
info: 'ErdosSwarm.Erdos639HalfSplit.ncard_uncoveredEdges_halfColouring' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ncard_uncoveredEdges_halfColouring

/--
info: 'ErdosSwarm.Erdos639HalfSplit.isGreatest_of_ten_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isGreatest_of_ten_le
