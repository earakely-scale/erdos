import ErdosSwarm.Erdos530LabelSharp
import ErdosSwarm.Erdos530ThreeSums
import ErdosSwarm.Erdos530TwoLengths
import ErdosSwarm.Erdos530TwoSums

/-!
# Erdős #530 P9ds: which numbers of sums and differences force h-perfection

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/THREE_SUMS.md`, the Corollary in the
section "Consequence for Erdős #530".

`ForcesHPerfect a b` says that every graph on a finite set of integers whose edges have one of at
most `a` sums or one of at most `b` differences is h-perfect.

**Lean-checked here:**

* `forcesHPerfect_iff`: `ForcesHPerfect a b` holds exactly for three sums, for two sums and one
  difference, for two differences, and for fewer labels than one of these. The direction `→` is
  `ErdosSwarm.Erdos530LabelSharp`; the direction `←` assembles `hPerfect_of_three_sums`,
  `hPerfect_of_two_sums` and `hPerfect_of_two_lengths`.
* `hPerfect_of_two_pairs`: if every edge is labelled by the sum of one of two recorded pairs or by
  the difference of the first, the graph is h-perfect.

**Not Lean-checked:** which label sets occur on terminal graphs, which stays open, and the
consequences for #530 that the paper draws. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect

/-- The positive elements of a set of at most one integer are all equal to one positive number. -/
private theorem exists_one_pos {D : Finset ℤ} (hD : D.card ≤ 1) :
    ∃ d : ℤ, 0 < d ∧ ∀ x ∈ D, 0 < x → x = d := by
  by_cases h : ∃ d ∈ D, 0 < d
  · obtain ⟨d, hd, h0⟩ := h
    exact ⟨d, h0, fun x hx _ => Finset.card_le_one.1 hD x hx d hd⟩
  · exact ⟨1, one_pos, fun x hx h0 => absurd ⟨x, hx, h0⟩ h⟩

/-- The positive elements of a set of at most two integers lie in a pair of distinct positive
numbers. -/
private theorem exists_two_pos {D : Finset ℤ} (hD : D.card ≤ 2) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ ∀ x ∈ D, 0 < x → x = a ∨ x = b := by
  by_cases h : ∃ a ∈ D, 0 < a
  · obtain ⟨a, ha, ha0⟩ := h
    have hc : (D.erase a).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ha]
      omega
    by_cases h' : ∃ b ∈ D.erase a, 0 < b
    · obtain ⟨b, hb, hb0⟩ := h'
      refine ⟨a, b, ha0, hb0, (Finset.ne_of_mem_erase hb).symm, fun x hx _ => ?_⟩
      by_cases hxa : x = a
      · exact .inl hxa
      · exact .inr (Finset.card_le_one.1 hc x (Finset.mem_erase.2 ⟨hxa, hx⟩) b hb)
    · refine ⟨a, a + 1, ha0, by omega, by omega, fun x hx h0 => .inl ?_⟩
      by_contra hxa
      exact h' ⟨x, Finset.mem_erase.2 ⟨hxa, hx⟩, h0⟩
  · exact ⟨1, 2, one_pos, two_pos, by decide, fun x hx h0 => absurd ⟨x, hx, h0⟩ h⟩

/-- **Which numbers of labels force h-perfection.** Every finite integer graph labelled by at most
`a` sums and at most `b` differences is h-perfect exactly when `(a, b)` is at most `(3, 0)`,
`(2, 1)` or `(0, 2)`. -/
theorem forcesHPerfect_iff {a b : ℕ} :
    ForcesHPerfect a b ↔ (a ≤ 3 ∧ b = 0) ∨ (a ≤ 2 ∧ b ≤ 1) ∨ (a = 0 ∧ b ≤ 2) := by
  refine ⟨fun h => h.bounds, fun h S D hS hD U G hG => ?_⟩
  have hf : Function.Injective (fun u : U => (u : ℤ)) := Subtype.val_injective
  have hpos : ∀ u v : U, G.Adj u v → 0 < |(u : ℤ) - v| := fun u v h =>
    abs_pos.2 (sub_ne_zero.2 fun e => h.ne (Subtype.ext e))
  rcases h with ⟨ha, rfl⟩ | ⟨ha, hb⟩ | ⟨rfl, hb⟩
  · obtain rfl : D = ∅ := by simpa using hD
    obtain ⟨T, hT, hc⟩ := Infinite.exists_superset_card_eq S 3 (hS.trans ha)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
    refine hPerfect_of_three_sums hf hxy hxz hyz fun u v huv => ?_
    simpa using hT ((hG u v huv).resolve_right (by simp))
  · obtain ⟨T, hT, hc⟩ := Infinite.exists_superset_card_eq S 2 (hS.trans ha)
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc
    obtain ⟨d, hd, h⟩ := exists_one_pos (hD.trans hb)
    refine hPerfect_of_two_sums hf hxy hd fun u v huv => ?_
    rcases hG u v huv with h' | h'
    · have := hT h'
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.imp_right .inl
    · exact .inr (.inr (h _ h' (hpos u v huv)))
  · obtain rfl : S = ∅ := by simpa using hS
    obtain ⟨x, y, hx, hy, hxy, h⟩ := exists_two_pos (hD.trans hb)
    exact hPerfect_of_two_lengths hx hy hxy hf fun u v huv =>
      h _ ((hG u v huv).resolve_left (by simp)) (hpos u v huv)

/-- **Two recorded pairs, one difference.** If every edge of a graph on a finite set of integers has
the sum of `(p₁, q₁)` or of `(p₂, q₂)`, or the difference of `(p₁, q₁)`, the graph is h-perfect. -/
theorem hPerfect_of_two_pairs {U : Finset ℤ} {G : SimpleGraph U} {p₁ q₁ p₂ q₂ : ℤ}
    (hG : ∀ u v : U, G.Adj u v →
      (u : ℤ) + v ∈ ({p₁ + q₁, p₂ + q₂} : Finset ℤ) ∨ |(u : ℤ) - v| = |q₁ - p₁|) :
    HPerfect G :=
  forcesHPerfect_iff.2 (.inr (.inl ⟨le_rfl, le_rfl⟩)) {p₁ + q₁, p₂ + q₂} {|q₁ - p₁|}
    Finset.card_le_two (Finset.card_singleton _).le U G fun u v huv =>
      (hG u v huv).imp_right Finset.mem_singleton.2

end ErdosSwarm.Erdos530HPerfect
