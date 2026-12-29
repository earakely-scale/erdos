import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# A set and its positive translate (Erdős Problem 530)

Two distinct points and their translates realize the same positive difference
twice, contradicting uniqueness of nonzero differences in a Sidon set
(Phal and Gemini, §2.1). The argument also covers overlapping translates.
-/

namespace ErdosSwarm

/-- A set with two distinct naturals and its positive translate cannot have a Sidon union. -/
theorem not_isSidon_union_image_add_left {A : Set ℕ} (hA : A.Nontrivial) {t : ℕ} (ht : 0 < t) :
    ¬ IsSidon (A ∪ (t + ·) '' A) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hA
  intro h
  rcases h (t + a) (.inr ⟨a, ha, rfl⟩) (t + b) (.inr ⟨b, hb, rfl⟩)
      b (.inl hb) a (.inl ha) (add_right_comm t a b) with hpair | hpair
  · exact hab (add_left_cancel hpair.1)
  · exact (ne_of_gt (Nat.lt_add_of_pos_left ht)) hpair.1

end ErdosSwarm
