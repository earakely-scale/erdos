import ErdosSwarm

/-!
# Prefix insertion counts in the final refinement for Erdős #530

The initial state admits only the zero insertion counts. For an empty container,
the same holds at every prefix and for every choice of answers. The finite pruning
example attains both loss bounds, including the loss through a newly inserted edge.
-/

open Finset ErdosSwarm.Erdos530Gap.Refinement ErdosSwarm.Erdos530Gap93

example (C : Finset ℕ) (L : ℕ) (answer : ℕ → Finset ℕ → Bool) (hL : 1024 ≤ L) (i : ℕ) :
    let s := (runT C (Thresholds.final L) answer i).1
    ∃ g t : ℕ,
      g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
      t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
      1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
        1024 * L ^ 2 * C.card + 128 * L * g + t :=
  final_prefix_counts C answer L i hL

example (C : Finset ℕ) {L : ℕ} (hL : 1024 ≤ L) (answer : ℕ → Finset ℕ → Bool) :
    let s := (runT C (Thresholds.final L) answer 0).1
    ∃ g t : ℕ, g = 0 ∧ t = 0 ∧
      1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
        1024 * L ^ 2 * C.card + 128 * L * g + t := by
  obtain ⟨g, t, hg, ht, hr⟩ := final_prefix_counts C answer L 0 hL
  simp only [runT, card_empty, Nat.add_zero] at hg ht
  have eg : g = 0 := by omega
  rw [eg, Nat.mul_zero, Nat.add_zero] at ht
  exact ⟨g, t, eg, by omega, hr⟩

example {L : ℕ} (hL : 1024 ≤ L) (answer : ℕ → Finset ℕ → Bool) (i : ℕ) :
    let s := (runT ∅ (Thresholds.final L) answer i).1
    ∃ g t : ℕ, g = 0 ∧ t = 0 ∧
      1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤ 128 * L * g + t := by
  have stop : queryT (⟨∅, ∅, ∅, ∅⟩ : State) (Thresholds.final L) = none := by
    simpa [steps, runT] using runT_terminates ∅ (Thresholds.final L) answer
      (by dsimp [Thresholds.final]; omega) (by dsimp [Thresholds.final]; positivity)
  have empty_run (j : ℕ) : runT ∅ (Thresholds.final L) answer j = (⟨∅, ∅, ∅, ∅⟩, ∅) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [runT, ih, stop]
  obtain ⟨g, t, hg, ht, hr⟩ := final_prefix_counts ∅ answer L i hL
  simp only [empty_run, card_empty, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hg ht hr ⊢
  have eg : g = 0 := by omega
  rw [eg, Nat.mul_zero] at ht
  exact ⟨g, t, eg, by omega, hr⟩

/-- Removing vertex 0 discards one edge and two triples. Inserting the edge
`{2,3}` discards the third old triple. Both fresh faces survive. -/
example :
    let s : State := ⟨∅, range 7, {{0, 1}}, {{0, 2, 4}, {0, 3, 5}, {2, 3, 6}}⟩
    let E : Faces := {{2, 3}}
    let T : Faces := {{1, 4, 5}}
    let s' := Accounting.prune s ∅ {0} E T
    s'.edges = E ∧ s'.triples = T ∧
      s.edges.card + E.card = s'.edges.card + 1 ∧
      s.triples.card + T.card = s'.triples.card + 2 + E.card := by
  decide

/--
info: 'ErdosSwarm.Erdos530Gap93.final_prefix_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_prefix_counts
