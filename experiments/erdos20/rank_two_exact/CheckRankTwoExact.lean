import ErdosSwarm

/-! Root-import checks for the edge bound and the rank-two sunflower threshold. -/

namespace CheckRankTwoExact

open ErdosSwarm.Erdos20 Finset

example {α : Type*} [DecidableEq α] {T : Finset (Finset α)} {d m : ℕ} (hd : 1 ≤ d)
    (hu : ∀ e ∈ T, e.card = 2) (hdeg : ∀ x, (T.filter (x ∈ ·)).card ≤ d)
    (hmatch : ∀ M ⊆ T, (M : Set (Finset α)).PairwiseDisjoint id → M.card ≤ m) :
    T.card ≤ d * m + (d / 2) * (m / ((d + 1) / 2)) :=
  card_le_of_degree_matching hd hu hdeg hmatch

example {α : Type*} [DecidableEq α] {T : Finset (Finset α)}
    (hu : ∀ e ∈ T, e.card = 2) (hdeg : ∀ x, (T.filter (x ∈ ·)).card ≤ 3)
    (hmatch : ∀ M ⊆ T, (M : Set (Finset α)).PairwiseDisjoint id → M.card ≤ 4) :
    T.card ≤ 14 :=
  card_le_of_degree_matching (by decide : 1 ≤ 3) hu hdeg hmatch

/-- A triangle attains the bound with degree two and matching number one. -/
example : ((univ : Finset (Fin 3)).powersetCard 2).card = 3 := by
  apply Nat.le_antisymm
  · apply card_le_of_degree_matching (d := 2) (m := 1) (by decide)
    · exact fun _ he => (mem_powersetCard.mp he).2
    · decide
    · intro M hM hdisj
      have hsize : M.card * 2 ≤ 3 := calc
        M.card * 2 = (M.biUnion id).card := by
          rw [card_biUnion hdisj]
          exact (sum_const_nat (fun e he => (mem_powersetCard.mp (hM he)).2)).symm
        _ ≤ 3 := card_le_univ _
      omega
  · decide

example (s : ℕ) (hs : 1 ≤ s) :
    _root_.Erdos20.f 2 (s + 1) = (if Even s then s * (s + 1) else s ^ 2 + s / 2) + 1 :=
  f_two_succ s hs

example : _root_.Erdos20.f 2 2 = 2 := f_two_succ 1 (by decide)
example : _root_.Erdos20.f 2 3 = 7 := f_two_succ 2 (by decide)
example : _root_.Erdos20.f 2 4 = 11 := f_two_succ 3 (by decide)
example : _root_.Erdos20.f 2 5 = 21 := f_two_succ 4 (by decide)
example : _root_.Erdos20.f 2 6 = 28 := f_two_succ 5 (by decide)

end CheckRankTwoExact

#print axioms ErdosSwarm.Erdos20.card_le_of_degree_matching
#print axioms ErdosSwarm.Erdos20.f_two_succ
