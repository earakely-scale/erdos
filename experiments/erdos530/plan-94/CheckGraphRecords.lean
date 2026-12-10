import ErdosSwarm

/-!
# Seed graph record checks for Erdős #530

Brief S2 of `ErdosSwarm/Erdos530Gap94/PLAN.md`. The first example fixes the
plan's definition of `GraphRecords`. The explicit decoder below is a function
of the seed and the positive answers only, so it is chosen before the target.
The empty target has no positive answers.
-/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap94

example : GraphRecords = ∀ {M : ℕ}, LargeHost M → ∀ T ⊆ host M, IsSidon (T : Set ℕ) →
    T.card = firstSize M →
    ∃ decode : Finset ℕ → Finset ℕ, ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ decode F ∧ decode F ⊆ host M \ T ∧
        ((decode F).card : ℝ) ≤ 4 * M / (T.card : ℝ) := rfl

example : SeedFacts → GraphRecords := graph_records

example : GraphRecords := graph_records seed_facts

/-- The decoder is fixed by `M` and `T` before any target is given. -/
noncomputable def decoder (M : ℕ) (T : Finset ℕ) : Finset ℕ → Finset ℕ :=
  fun F => SeedReplay.run M T F (host M \ T)

-- One decoder serves every independent target.
example {M : ℕ} (hm : LargeHost M) {T : Finset ℕ} (hT : T ⊆ host M)
    (hs : IsSidon (T : Set ℕ)) (hc : T.card = firstSize M) :
    ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ decoder M T F ∧ decoder M T F ⊆ host M \ T ∧
        ((decoder M T F).card : ℝ) ≤ 4 * M / (T.card : ℝ) :=
  SeedReplay.run_records seed_facts hm hT hs hc

-- The empty target: no positive answers, and the decoded remainder obeys both bounds.
example {M : ℕ} (hm : LargeHost M) {T : Finset ℕ} (hT : T ⊆ host M)
    (hs : IsSidon (T : Set ℕ)) (hc : T.card = firstSize M) :
    decoder M T ∅ ⊆ host M \ T ∧ ((decoder M T ∅).card : ℝ) ≤ 4 * M / (T.card : ℝ) := by
  obtain ⟨F, hF, hFc, -, hsub, hcard⟩ :=
    SeedReplay.run_records seed_facts hm hT hs hc ∅ (empty_subset _) (by simp)
  rw [subset_empty.mp hF] at hsub hcard
  exact ⟨hsub, hcard⟩

-- The same through the abstract statement: `F = ∅` for the empty target.
example {M : ℕ} (hm : LargeHost M) {T : Finset ℕ} (hT : T ⊆ host M)
    (hs : IsSidon (T : Set ℕ)) (hc : T.card = firstSize M) :
    ∃ decode : Finset ℕ → Finset ℕ,
      decode ∅ ⊆ host M \ T ∧ ((decode ∅).card : ℝ) ≤ 4 * M / (T.card : ℝ) := by
  obtain ⟨decode, hdec⟩ := graph_records seed_facts hm T hT hs hc
  obtain ⟨F, hF, -, -, hsub, hcard⟩ := hdec ∅ (empty_subset _) (by simp)
  rw [subset_empty.mp hF] at hsub hcard
  exact ⟨decode, hsub, hcard⟩

-- The stopping rule: the remainder of any run satisfies `|T| * |U| ≤ 4 * M`.
example (M : ℕ) (T F : Finset ℕ) : T.card * (decoder M T F).card ≤ 4 * M :=
  SeedReplay.run_stop M T F _

#print axioms SeedReplay.run_records
#print axioms graph_records
