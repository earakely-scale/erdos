import ErdosSwarm

/-! Attainment and optimality of the two-parameter bound for families of pairs. -/

namespace CheckExtremalPairs

open Finset ErdosSwarm.Erdos20

private def Attainable (d m n : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : Finset (Finset V)),
    T.card = n ∧ (∀ e ∈ T, e.card = 2) ∧ (∀ x, (T.filter (x ∈ ·)).card ≤ d) ∧
    ∀ M ⊆ T, (M : Set (Finset V)).PairwiseDisjoint id → M.card ≤ m

example (d m : ℕ) (hd : 0 < d) :
    Attainable d m (d * m + (d / 2) * (m / ((d + 1) / 2))) :=
  exists_extremal_pair_family d m hd

/-- The construction and the separator bound give the exact maximum. -/
private theorem exact_maximum (d m : ℕ) (hd : 0 < d) :
    IsGreatest {n | Attainable d m n} (d * m + (d / 2) * (m / ((d + 1) / 2))) := by
  refine ⟨exists_extremal_pair_family d m hd, ?_⟩
  rintro n ⟨V, _, _, T, rfl, hpairs, hdegree, hmatch⟩
  obtain ⟨U, P, hbudget, hcover⟩ := exists_pair_separator T m hpairs hmatch
  exact card_le_of_rank_two_barrier hd hpairs hdegree hbudget hcover

example (d : ℕ) (hd : 0 < d) : IsGreatest {n | Attainable d 0 n} 0 := by
  simpa using exact_maximum d 0 hd

example (m : ℕ) : IsGreatest {n | Attainable 1 m n} m := by
  simpa using exact_maximum 1 m (by decide)

example : IsGreatest {n | Attainable 3 4 n} 14 := exact_maximum 3 4 (by decide)
example : IsGreatest {n | Attainable 4 3 n} 14 := exact_maximum 4 3 (by decide)

#print axioms ErdosSwarm.Erdos20.exists_extremal_pair_family
#print axioms exact_maximum

end CheckExtremalPairs
