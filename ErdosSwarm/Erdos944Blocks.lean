import ErdosSwarm.Erdos944LargeKExport

/-!
# Square block sums for Erdős #944

In the square construction of `experiments/erdos944/large-k/large-k.tex`
(the theorem labelled `uniform`), the six block sizes are 9, 12, 15, 16, 20 and 25. Their
nonempty sums include nine consecutive integers starting at 27. Gluing
another block of size 9 therefore gives every larger tile count.
-/

open Erdos944 SimpleGraph

universe u

namespace ErdosSwarm.Erdos944.LargeK

/-- Gluing square blocks realizes every tile count from 27 onward and nine smaller counts. -/
theorem realizable_of_blocks {q r : ℕ} (hr : r + 2 ≤ q)
    (hb : ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ), Realizable q (a * b) r) :
    ∀ m : ℕ, (27 ≤ m ∨ m ∈ ({9, 12, 15, 16, 18, 20, 21, 24, 25} : Finset ℕ)) →
      Realizable q m r := by
  have h9 : Realizable q 9 r := hb 3 (by decide) 3 (by decide)
  have h12 : Realizable q 12 r := hb 3 (by decide) 4 (by decide)
  have h15 : Realizable q 15 r := hb 3 (by decide) 5 (by decide)
  have h16 : Realizable q 16 r := hb 4 (by decide) 4 (by decide)
  have h20 : Realizable q 20 r := hb 4 (by decide) 5 (by decide)
  have h25 : Realizable q 25 r := hb 5 (by decide) 5 (by decide)
  intro m hm
  rcases hm with hm | hm
  · induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases h : m ≤ 35
      · interval_cases m
        · exact h12.add hr h15
        · exact h12.add hr h16
        · exact h9.add hr h20
        · exact h15.add hr h15
        · exact h15.add hr h16
        · exact h16.add hr h16
        · exact (h9.add hr h12).add hr h12
        · exact h9.add hr h25
        · exact h15.add hr h20
      · rw [← Nat.sub_add_cancel (by omega : 9 ≤ m)]
        exact (ih (m - 9) (by omega) (by omega)).add hr h9
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h9
    · exact h12
    · exact h15
    · exact h16
    · exact h9.add hr h9
    · exact h20
    · exact h9.add hr h12
    · exact h12.add hr h12
    · exact h25

/-- Given the square family, the chromatic cutoff 28 works for every positive deletion
bound `r`, with nine further chromatic numbers below the cutoff. -/
theorem isErdos944_of_square_blocks
    (hsq : ∀ r : ℕ, 1 ≤ r → ∀ a ∈ ({3, 4, 5} : Finset ℕ), ∀ b ∈ ({3, 4, 5} : Finset ℕ),
      Realizable ((r + 1) ^ 2) (a * b) r)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 28 ≤ k ∨ k ∈ ({10, 13, 16, 17, 19, 21, 22, 25, 26} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  cases k with
  | zero => norm_num at hk
  | succ m =>
    have hm : 27 ≤ m ∨ m ∈ ({9, 12, 15, 16, 18, 20, 21, 24, 25} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      omega
    have hq : r + 2 ≤ (r + 1) ^ 2 := by nlinarith
    obtain ⟨V, _, G, hG⟩ := realizable_of_blocks hq (hsq r hr) m hm
    exact ⟨ULift.{u} V, inferInstance, G.comap Equiv.ulift,
      isErdos944_of_hyp944 (hG.comap Equiv.ulift)⟩

end ErdosSwarm.Erdos944.LargeK
