import ErdosSwarm

/-!
# Checks for joint survivor counts on a template and disjoint block trials

The first example restates `prob_jointEvent` with the translated template `b + T` and the
translated complement `b + ([1,M] \ T)` written as images. The template `T = {1, 3}` sits in the
window `[1,3]` with `s = 2` and complement `{2}`. At offset `5` the event reads the sites `6, 8`
and `7`. One concrete mask is in the event at offset `5` but not at offset `0`. The formula is
then evaluated with `u = v = 1`, for two disjoint windows (`J = 2`, sites `6–8` and `9–11`),
at `p = 0` and `p = 1`, for infeasible counts, for `M = 0` and for `J = 0`.
-/

open MeasureTheory
open ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.TemplateWindows

theorem hT13 : ({1, 3} : Finset ℕ) ⊆ host 3 := by decide

theorem card13 : ({1, 3} : Finset ℕ).card = 2 := by decide

/-- The joint law, with the translated sets written out as images. -/
example (p : unitInterval) {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v b : ℕ) :
    (infiniteDeletionLaw p).real
        {ω | ((T.image (b + ·)).filter fun x => ω x = false).card = u ∧
          (((host M \ T).image (b + ·)).filter fun x => ω x = false).card = v} =
      (T.card.choose u : ℝ) * ((M - T.card).choose v : ℝ) *
        ((1 - (p : ℝ)) ^ (u + v) * (p : ℝ) ^ ((T.card - u) + (M - T.card - v))) := by
  rw [← prob_jointEvent p hT u v b]
  simp only [jointEvent, shiftCount_eq_card_image]

/-- The block trials, restated: `J` windows at offsets `a + j*M`. -/
example (p : unitInterval) {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v a J : ℕ) :
    (infiniteDeletionLaw p).real {ω | ∀ j < J, ω ∉ jointEvent M T u v (a + j * M)} =
      (1 - (infiniteDeletionLaw p).real (jointEvent M T u v a)) ^ J := by
  rw [prob_no_jointEvent p hT, prob_jointEvent p hT]

/-- At offset `5` the window is `6, 7, 8`: the translate of `{1, 3}` is `{6, 8}`, the rest `{7}`. -/
example (ω : ℕ → Bool) : ω ∈ jointEvent 3 {1, 3} 1 1 5 ↔
    (({6, 8} : Finset ℕ).filter fun x => ω x = false).card = 1 ∧
      (({7} : Finset ℕ).filter fun x => ω x = false).card = 1 := by
  have h1 : ({1, 3} : Finset ℕ).image (5 + ·) = {6, 8} := by decide
  have h2 : (host 3 \ {1, 3}).image (5 + ·) = {7} := by decide
  simp only [jointEvent, Set.mem_ofPred_eq, shiftCount_eq_card_image, h1, h2]

/-- Only site `8` is deleted: one survivor on `{6, 8}` and one on `{7}` at offset `5`, but two
survivors on `{1, 3}` at offset `0`. -/
example : (fun x : ℕ => decide (x = 8)) ∈ jointEvent 3 {1, 3} 1 1 5 ∧
    (fun x : ℕ => decide (x = 8)) ∉ jointEvent 3 {1, 3} 1 1 0 ∧
    (fun x : ℕ => decide (x = 8)) ∈ jointEvent 3 {1, 3} 2 1 0 := by
  simp only [jointEvent, Set.mem_ofPred_eq, shiftCount]
  decide

/-- One window, `u = v = 1`: `C(2,1) C(1,1) (1-p)^2 p`, at every offset. -/
example (p : unitInterval) (b : ℕ) :
    (infiniteDeletionLaw p).real (jointEvent 3 {1, 3} 1 1 b) = 2 * ((1 - (p : ℝ)) ^ 2 * p) := by
  rw [prob_jointEvent p hT13, card13]
  norm_num

/-- Two disjoint windows `6–8` and `9–11`. -/
example (p : unitInterval) :
    {ω : ℕ → Bool | ∀ j < 2, ω ∉ jointEvent 3 {1, 3} 1 1 (5 + j * 3)} =
      {ω | ω ∉ jointEvent 3 {1, 3} 1 1 5 ∧ ω ∉ jointEvent 3 {1, 3} 1 1 8} ∧
    (infiniteDeletionLaw p).real {ω | ∀ j < 2, ω ∉ jointEvent 3 {1, 3} 1 1 (5 + j * 3)} =
      (1 - 2 * ((1 - (p : ℝ)) ^ 2 * p)) ^ 2 := by
  refine ⟨?_, ?_⟩
  · ext ω
    constructor
    · intro h
      exact ⟨h 0 (by norm_num), h 1 (by norm_num)⟩
    · rintro ⟨h0, h1⟩ j hj
      interval_cases j
      · exact h0
      · exact h1
  · rw [prob_no_jointEvent p hT13, card13]
    norm_num

/-- `p = 0`: every site survives. -/
example {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (b : ℕ) :
    (infiniteDeletionLaw 0).real (jointEvent M T T.card (M - T.card) b) = 1 ∧
      (infiniteDeletionLaw 0).real (jointEvent 3 {1, 3} 1 1 b) = 0 := by
  rw [prob_jointEvent 0 hT, prob_jointEvent 0 hT13, card13]
  norm_num

/-- `p = 1`: every site is deleted. -/
example {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (b : ℕ) :
    (infiniteDeletionLaw 1).real (jointEvent M T 0 0 b) = 1 ∧
      (infiniteDeletionLaw 1).real (jointEvent 3 {1, 3} 1 1 b) = 0 := by
  rw [prob_jointEvent 1 hT, prob_jointEvent 1 hT13, card13]
  norm_num

/-- Infeasible counts: `u = 3 > s = 2`, or `v = 2 > M - s = 1`. -/
example (p : unitInterval) (b : ℕ) :
    (infiniteDeletionLaw p).real (jointEvent 3 {1, 3} 3 0 b) = 0 ∧
      (infiniteDeletionLaw p).real (jointEvent 3 {1, 3} 0 2 b) = 0 := by
  rw [prob_jointEvent p hT13, prob_jointEvent p hT13, card13]
  norm_num

/-- `M = 0`: the window is empty, so `u = v = 0` is certain and anything else impossible; then
every one of `J ≥ 1` windows has the event. -/
example (p : unitInterval) (a b : ℕ) :
    (infiniteDeletionLaw p).real (jointEvent 0 ∅ 0 0 b) = 1 ∧
      (infiniteDeletionLaw p).real (jointEvent 0 ∅ 1 0 b) = 0 ∧
      (infiniteDeletionLaw p).real {ω | ∀ j < 3, ω ∉ jointEvent 0 ∅ 0 0 (a + j * 0)} = 0 := by
  have h0 : (∅ : Finset ℕ) ⊆ host 0 := Finset.empty_subset _
  rw [prob_jointEvent p h0, prob_jointEvent p h0, prob_no_jointEvent p h0]
  norm_num

/-- `J = 0`: there is nothing to miss. -/
example (p : unitInterval) (a u v : ℕ) :
    (infiniteDeletionLaw p).real {ω | ∀ j < 0, ω ∉ jointEvent 3 {1, 3} u v (a + j * 3)} = 1 := by
  rw [prob_no_jointEvent p hT13]
  norm_num

/-- info: 'ErdosSwarm.Erdos530Gap93.TemplateWindows.prob_jointEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_jointEvent

/-- info: 'ErdosSwarm.Erdos530Gap93.TemplateWindows.prob_no_jointEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_no_jointEvent

/-- info: 'ErdosSwarm.Erdos530Gap93.TemplateWindows.card_jointFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_jointFamily

/-- info: 'ErdosSwarm.Erdos530Gap93.TemplateWindows.shiftCount_eq_card_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shiftCount_eq_card_image
