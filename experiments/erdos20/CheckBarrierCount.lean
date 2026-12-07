import ErdosSwarm

/-! Root-import checks for the counting half of the rank-two matching bound. -/

namespace CheckBarrierCount

open ErdosSwarm.Erdos20 Finset

section Bounds

variable {α : Type*} [DecidableEq α] {T P : Finset (Finset α)} {U : Finset α}
    (hpair : ∀ e ∈ T, e.card = 2)
    (hcover : ∀ e ∈ T, Disjoint e U → ∃ B ∈ P, e ⊆ B)

example {d m : ℕ} (hd : 1 ≤ d) (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ d)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ m) :
    T.card ≤ d * m + (d / 2) * (m / ((d + 1) / 2)) :=
  card_le_of_rank_two_barrier hd hpair hdegree hbudget hcover

example (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ 2)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ 2) : T.card ≤ 6 :=
  card_le_of_rank_two_barrier (by decide : 0 < 2) hpair hdegree hbudget hcover

example (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ 3)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ 3) : T.card ≤ 10 :=
  card_le_of_rank_two_barrier (by decide : 0 < 3) hpair hdegree hbudget hcover

example (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ 4)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ 4) : T.card ≤ 20 :=
  card_le_of_rank_two_barrier (by decide : 0 < 4) hpair hdegree hbudget hcover

example (hdegree : ∀ x, (T.filter (x ∈ ·)).card ≤ 5)
    (hbudget : U.card + (∑ B ∈ P, B.card / 2) ≤ 5) : T.card ≤ 27 :=
  card_le_of_rank_two_barrier (by decide : 0 < 5) hpair hdegree hbudget hcover

example : (∅ : Finset (Finset α)).card ≤ 0 :=
  card_le_of_rank_two_barrier (U := ∅) (P := ∅) (m := 0) (by decide : 0 < 1)
    (by simp) (by simp) (by simp) (by simp)

end Bounds

/-- Both odd blocks attain the surplus: two triangles have six edges at d = m = 2. -/
example : twoTriangles.card = 6 := by
  apply le_antisymm
  · exact card_le_of_rank_two_barrier (U := ∅) (P := {{0, 1, 2}, {3, 4, 5}}) (m := 2)
      (by decide : 0 < 2) twoTriangles_uniform (by decide) (by decide) (by decide)
  · exact twoTriangles_card.ge

/-- Removing the centre of the three-edge star leaves the five-vertex block
of the accepted ten-edge example. The count on this cover is sharp. -/
example : tenEdges.card = 10 := by
  apply le_antisymm
  · let B : Finset (Fin 9) := {0, 1, 2, 3, 4}
    have hB : tenEdges.filter (Disjoint · {5}) ⊆ B.powersetCard 2 := by decide
    apply card_le_of_rank_two_barrier (U := {5}) (P := {B}) (m := 3)
      (by decide : 0 < 3) tenEdges_uniform (by decide) (by decide)
    intro e he hd
    exact ⟨B, mem_singleton_self _, (mem_powersetCard.mp (hB (mem_filter.mpr ⟨he, hd⟩))).1⟩
  · exact tenEdges_card.ge

/-- The five-vertex block has budget two, below ⌈5/2⌉. Its ten pairs
attain the bound at this budget. -/
example : ((univ : Finset (Fin 5)).powersetCard 2).card ≤ 10 :=
  card_le_of_rank_two_barrier (U := ∅) (P := {univ}) (m := 2) (by decide : 0 < 5)
    (fun _ he => (mem_powersetCard.mp he).2) (by decide) (by decide)
    (fun _ he _ => ⟨_, mem_singleton_self _, (mem_powersetCard.mp he).1⟩)

/-- A nonempty separator and two overlapping blocks cover the five-cycle. The
edge {2,3} lies in both blocks, and the degree bound differs from the budget. -/
example : ({{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}} : Finset (Finset (Fin 5))).card ≤ 9 :=
  card_le_of_rank_two_barrier (U := {0}) (P := {{1, 2, 3}, {2, 3, 4}}) (m := 3)
    (by decide : 0 < 2) (by decide) (by decide) (by decide) (by decide)

end CheckBarrierCount

#print axioms ErdosSwarm.Erdos20.card_le_of_rank_two_barrier
