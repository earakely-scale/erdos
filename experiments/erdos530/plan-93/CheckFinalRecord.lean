import ErdosSwarm

/-!
# The final record fraction from the insertion counts in the 93/100 plan

`final_record_of_counts` gives the `record` field of `FinalRules`, conditional only on
the prefix insertion counts of threshold Lemma 5. Below, that input is spelled out in
full, the field is replaced with it, `l = 0` is specialized, and the input is checked at
prefix zero with `g = t = 0`.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open scoped Classical

example
    (hcount : ∀ (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) (L i : ℕ), 1024 ≤ L →
      let s := (runT C (Thresholds.final L) answer i).1
      ∃ g t : ℕ, g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
        t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
        1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
          1024 * L ^ 2 * C.card + 128 * L * g + t)
    {C I : Finset ℕ} {L : ℕ} {m A l : ℝ} (hL : 1024 ≤ L) (hm : 0 < m)
    (hC : (C.card : ℝ) ≤ A * m) (hl : 0 ≤ l) (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ))
    (hu : l * m ≤ ((followT C (Thresholds.final L) I).1.live.card : ℝ)) :
    ((followT C (Thresholds.final L) I).1.fixed.card : ℝ) ≤ recordFrac A l L * m :=
  final_record_of_counts hcount hL hm hC hl hI hs hu

/-- The `record` field of `FinalRules` replaced by the conditional theorem. -/
example (R : FinalRules)
    (hcount : ∀ (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) (L i : ℕ), 1024 ≤ L →
      let s := (runT C (Thresholds.final L) answer i).1
      ∃ g t : ℕ, g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
        t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
        1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
          1024 * L ^ 2 * C.card + 128 * L * g + t) : FinalRules :=
  { R with record := final_record_of_counts hcount }

/-- The case `l = 0`: no lower bound on the live set is needed. -/
example
    (hcount : ∀ (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) (L i : ℕ), 1024 ≤ L →
      let s := (runT C (Thresholds.final L) answer i).1
      ∃ g t : ℕ, g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
        t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
        1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
          1024 * L ^ 2 * C.card + 128 * L * g + t)
    {C I : Finset ℕ} {L : ℕ} {m A : ℝ} (hL : 1024 ≤ L) (hm : 0 < m)
    (hC : (C.card : ℝ) ≤ A * m) (hI : I ⊆ C) (hs : IsSidon (I : Set ℕ)) :
    ((followT C (Thresholds.final L) I).1.fixed.card : ℝ) ≤
      (A + 3 * A / 8 + (30 * A + 6 * A / L) / 1024) / L * m := by
  have h := final_record_of_counts hcount hL hm hC le_rfl hI hs (by simp)
  have he : recordFrac A 0 L = (A + 3 * A / 8 + (30 * A + 6 * A / L) / 1024) / L := by
    simp only [recordFrac]
    ring
  rwa [he] at h

/-- The scalar step with explicit counts. -/
example {L c u f E T g t : ℕ} {m A l : ℝ} (hL : 0 < L)
    (h₁ : g + 3 * L * u ≤ 3 * L * c + E)
    (h₂ : t + 24 * L ^ 2 * u ≤ 24 * L ^ 2 * c + (2 * L + 2) * g + T)
    (h₃ : 1024 * L ^ 3 * f + 1024 * L ^ 2 * u ≤ 1024 * L ^ 2 * c + 128 * L * g + t)
    (hE : 2 * E ≤ L * u) (hT : 3 * T ≤ 8 * L ^ 2 * u)
    (hC : (c : ℝ) ≤ A * m) (hu : l * m ≤ u) :
    (f : ℝ) ≤ recordFrac A l L * m :=
  fixed_le_recordFrac hL h₁ h₂ h₃ hE hT hC hu

/-- At prefix zero the state is `⟨∅, C, ∅, ∅⟩`, so the input holds with `g = t = 0`. -/
example (C : Finset ℕ) (answer : ℕ → Finset ℕ → Bool) (L : ℕ) :
    let s := (runT C (Thresholds.final L) answer 0).1
    ∃ g t : ℕ, g + 3 * L * s.live.card ≤ 3 * L * C.card + s.edges.card ∧
      t + 24 * L ^ 2 * s.live.card ≤ 24 * L ^ 2 * C.card + (2 * L + 2) * g + s.triples.card ∧
      1024 * L ^ 3 * s.fixed.card + 1024 * L ^ 2 * s.live.card ≤
        1024 * L ^ 2 * C.card + 128 * L * g + t :=
  ⟨0, 0, by simp [runT]⟩

/--
info: 'ErdosSwarm.Erdos530Gap93.final_record_of_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms final_record_of_counts

/--
info: 'ErdosSwarm.Erdos530Gap93.fixed_le_recordFrac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fixed_le_recordFrac
