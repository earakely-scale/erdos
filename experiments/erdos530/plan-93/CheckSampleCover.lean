import ErdosSwarm

/-!
# Checks for the sampled first container K1 of the 93/100 plan (Erdős #530)

`sample_cover` is restated token for token from `Plan.lean` and closed by the library theorem in
`SampleCover.lean`; its use in `outer_cover` is replayed. The examples restate the cover written
out, the three steps of slope2 Lemma 6 (disjoint triple supports, fewer than `192 m` exceptional
points, survival probability at most `M⁻²`) and the triple count on a small Sidon set.
-/

open Finset ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.SampleCoverProof
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

theorem sample_cover' {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (193 * m M) (sampleCost M) := sample_cover _hm

/-- The plan's use: C2 with the proved K1 and C1. -/
example : OuterCover :=
  outer_cover_of_parts @sample_cover
    (first_leaf_size incidence_packing group_window group_exclusion first_error)

/-- The cover written out. -/
example {M : ℕ} (hm : LargeHost M) :
    ∃ family : Finset (Finset ℕ), (family.card : ℝ) ≤ Real.exp (sampleCost M) ∧
      (∀ C ∈ family, C ⊆ host M ∧ (C.card : ℝ) ≤ 193 * m M) ∧
      ∀ I ⊆ host M, IsSidon (I : Set ℕ) → target M ≤ I.card → ∃ C ∈ family, I ⊆ C :=
  sample_cover hm

/-- K1a: a disjoint subfamily holds at least a twelfth of the triples representing `x`. -/
example {I : Finset ℕ} {x : ℕ} (hsid : IsSidon (I : Set ℕ)) (hx : x ∉ I) :
    ∃ D ⊆ reps I x, (D : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint supp ∧
      (reps I x).card ≤ 12 * D.card :=
  disjoint_reps hsid hx

/-- K1b: fewer than `192 m` outside points have fewer than `m/1024` triples. -/
example {M : ℕ} {I : Finset ℕ} (hI : I ⊆ host M) (hsid : IsSidon (I : Set ℕ))
    (hm : 4096 ≤ m M) (hk1 : q * m M ≤ I.card) (hk2 : (I.card : ℝ) ≤ 9 / 10 * m M) :
    (((host M \ I).filter fun x => ((reps I x).card : ℝ) < m M / 1024).card : ℝ) <
      192 * m M :=
  exc_card_lt hI hsid hm hk1 hk2

/-- K1c: every other outside point survives the sample with probability at most `M⁻²`. -/
example {M : ℕ} (hm : LargeHost M) (p : unitInterval) (hp : (p : ℝ) = sampleRate M)
    {I : Finset ℕ} (hsid : IsSidon (I : Set ℕ)) {x : ℕ} (hxh : x ∈ host M) (hx : x ∉ I)
    (hxe : x ∉ exc M I) :
    (deletionLaw I p).real {ω | x ∈ extension M (deleted I ω)} ≤ 1 / (M : ℝ) ^ 2 :=
  prob_nonexc_le hm p hp hsid hxh hx hxe

/-- The sample rate: `p³ = 24576 log M / m`. -/
example {M : ℕ} (hm : LargeHost M) :
    0 < sampleRate M ∧ sampleRate M ≤ 1 ∧ sampleRate M ^ 3 = 24576 * Real.log M / m M :=
  rate_facts hm

/-- On the Sidon set `{1, 2, 4}`, the point `3` has the three triples `1 + 4 = 3 + 2`,
`4 + 1 = 3 + 2` and `2 + 2 = 3 + 1`, and the point `10` has none. -/
example : reps {1, 2, 4} 3 = {(1, 4, 2), (4, 1, 2), (2, 2, 1)} ∧ reps {1, 2, 4} 10 = ∅ := by
  decide

/--
info: 'ErdosSwarm.Erdos530Gap93.sample_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sample_cover

/--
info: 'ErdosSwarm.Erdos530Gap93.SampleCoverProof.exc_card_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exc_card_lt

/--
info: 'ErdosSwarm.Erdos530Gap93.SampleCoverProof.prob_nonexc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prob_nonexc_le
