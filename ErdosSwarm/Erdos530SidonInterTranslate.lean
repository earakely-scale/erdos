import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Overlap of a Sidon set with a translate (Erdős problem 530)

Each point in the overlap represents the shift as a difference of two
elements of the set. For uniqueness of nonzero differences see Phal and
Gemini, *An Upper Bound Below √N for Guaranteed Sidon Subsets of N-Element
Sets*, §2.1.
-/

namespace ErdosSwarm

/-- A Sidon set of naturals meets each positive translate in at most one point. -/
theorem subsingleton_inter_image_add_left {A : Set ℕ} (hA : IsSidon A) {t : ℕ} (ht : 0 < t) :
    (A ∩ (t + ·) '' A).Subsingleton := by
  rintro _ ⟨hx, a, ha, rfl⟩ _ ⟨hy, b, hb, rfl⟩
  rcases hA (t + a) hx (t + b) hy b hb a ha (add_right_comm t a b) with h | h
  · exact h.1
  · exact (ne_of_gt (Nat.lt_add_of_pos_left ht) h.1).elim

end ErdosSwarm
