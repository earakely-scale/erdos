import FormalConjectures.ErdosProblems.«21»

/-!
# The first two values in Erdős problem 21

A single one-point set attains `f 1`. For `f 2`, the three edges of a triangle attain the
minimum. In any admissible family of pairs, two distinct members meet at a point, and some
third member must miss that point.
-/

open Erdos21 (f)

namespace ErdosSwarm.Erdos21

/-- A smallest Erdős–Lovász family of singletons has one member. -/
theorem f_one : f 1 = 1 := by
  unfold f
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨{{0}}, ⟨by decide, by decide, ?_⟩, by decide⟩
    intro S hS
    have h : S = ∅ := by simpa using hS
    exact ⟨{0}, by decide, by simp [h]⟩
  · rintro _ ⟨F, hF, rfl⟩
    obtain ⟨A, hA, _⟩ := hF.2.2 ∅ (by decide)
    exact Finset.card_pos.mpr ⟨A, hA⟩

/-- A smallest Erdős–Lovász family of pairs has three members. -/
theorem f_two : f 2 = 3 := by
  unfold f
  apply IsLeast.csInf_eq
  constructor
  · let triangle : Finset (Finset ℕ) := {{0, 1}, {1, 2}, {0, 2}}
    refine ⟨triangle, ⟨by decide, by decide, ?_⟩, by decide⟩
    intro S hS
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
    suffices ∃ A ∈ triangle, x ∉ A by
      obtain ⟨A, hA, hxA⟩ := this
      exact ⟨A, hA, (Finset.disjoint_singleton_left.mpr hxA).mono_left hx⟩
    by_cases h0 : x = 0
    · exact ⟨{1, 2}, by decide, by simp [h0]⟩
    by_cases h1 : x = 1
    · exact ⟨{0, 2}, by decide, by simp [h1]⟩
    exact ⟨{0, 1}, by decide, by simp [h0, h1]⟩
  · rintro _ ⟨F, ⟨hsize, hmeet, hmiss⟩, rfl⟩
    have avoid (x : ℕ) : ∃ B ∈ F, x ∉ B := by
      simpa only [Finset.disjoint_singleton_left] using hmiss {x} (by simp)
    obtain ⟨A, hA, _⟩ := hmiss ∅ (by decide)
    obtain ⟨x, hxA⟩ := Finset.card_pos.mp (by rw [hsize A hA]; decide)
    obtain ⟨B, hB, hxB⟩ := avoid x
    obtain ⟨y, hy⟩ := hmeet A hA B hB
    obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
    obtain ⟨C, hC, hyC⟩ := avoid y
    exact Finset.two_lt_card_iff.mpr ⟨A, B, C, hA, hB, hC,
      fun h => hxB (h ▸ hxA), fun h => hyC (h ▸ hyA), fun h => hyC (h ▸ hyB)⟩

end ErdosSwarm.Erdos21
