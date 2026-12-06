import ErdosSwarm

/-! Root-import checks for finite targets and intersecting orbits on translated intervals. -/

namespace CheckUniformOrbitVisits

open ErdosSwarm.Erdos955 Filter Finset
open _root_.Erdos955 (s)

-- At horizon zero the set of starts that hit the target is exactly the target.
example (T : Set ℕ) : aliquotOrbitVisits 0 T = T := by
  ext n
  simp [aliquotOrbitVisits]

-- [4,12) has one full period modulo 5 and a remainder of length three.
example : 8 % 5 = 3 ∧
    intervalCount {n : ℕ | n % 5 = 1 ∨ n % 5 = 4} 4 8 = 4 := by decide

-- The start 4 and its preimage 9 hit {4} by time one in that interval.
open scoped Classical in
example : (Ico 4 12).filter (· ∈ aliquotOrbitVisits 1 ({4} : Set ℕ)) = {4, 9} := by
  have hits : (Ico 4 12).filter (fun n : ℕ => n = 4 ∨ s n = 4) = {4, 9} := by decide +kernel
  rw [← hits]
  apply filter_congr
  intro n _
  constructor
  · rintro ⟨j, hj, hn⟩
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact Or.inl hn
    · exact Or.inr hn
  · rintro (h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩

-- The two orbits meet at 8 at times one and two respectively.
example : s 10 = 8 ∧ s 8 = 7 ∧ s 75 = 49 ∧ s 49 = 8 := by decide +kernel

private theorem meeting_pairs :
    aliquotOrbitMeetingPairs 2 9 74 2 = {(10, 75)} := by decide +kernel

example : ((aliquotOrbitMeetingPairs 2 9 74 2).card : ℝ) / 2 ^ 2 = 1 / 4 := by
  rw [meeting_pairs]
  norm_num

-- Even though s(6) = 6 supplies several witnessing times, the pair occurs once.
example : s 6 = 6 ∧ aliquotOrbitMeetingPairs 2 6 6 1 = {(6, 6)} := by decide +kernel

open scoped Classical

example (k K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (u : ℕ) (T : Finset ℕ), T.card ≤ K →
      (((Ico u (u + L)).filter fun n => ∃ j ≤ k, s^[j] n ∈ T).card : ℝ) < ε * L := by
  obtain ⟨L₀, h⟩ := eventually_atTop.mp (uniform_intervalCount_aliquotOrbitVisits k K hε)
  refine ⟨L₀, fun L hL u T hT => ?_⟩
  simpa only [intervalCount_eq_card_filter_Ico, aliquotOrbitVisits, Set.mem_ofPred_eq, mem_coe]
    using h L hL u T hT

example (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ u v : ℕ,
      ((((Ico u (u + L)) ×ˢ (Ico v (v + L))).filter fun p =>
        ∃ i j : Fin (k + 1), s^[i.val] p.1 = s^[j.val] p.2).card : ℝ) < ε * (L : ℝ) ^ 2 :=
  eventually_atTop.mp (uniform_card_aliquotOrbitMeetingPairs k hε)

#print axioms intervalCount_eq_card_filter_Ico
#print axioms ncard_alternating_hit_residues_le
#print axioms uniform_intervalCount_aliquotOrbitVisits
#print axioms uniform_card_aliquotOrbitMeetingPairs

end CheckUniformOrbitVisits
