import ErdosSwarm

/-!
# Checks for the fixed-size count at 93/100 (Erdős #530)

`FixedSize.lean` counts `N`-element subsets of the finite interval host `host M = {1, …, M}`,
`M = host93 N`. The examples restate the equal-mass identity for an arbitrary family of
`k`-subsets in its three forms, check the boundary cases (the empty host `M = 0`, `k = 0`,
`k > M` and the empty family), and restate the fixed-size count from the Bernoulli input
token for token. The axioms of every export are pinned.
-/

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.FixedSize
open scoped Classical

/-- Equal mass for any family of `k`-subsets of `host M`, any deletion probability. -/
example (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} =
      F.card * ((1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k)) :=
  prob_survivors_mem p hF

/-- The survivor count is binomial. -/
example (p : unitInterval) (M k : ℕ) :
    (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} =
      M.choose k * ((1 - (p : ℝ)) ^ k * (p : ℝ) ^ (M - k)) :=
  prob_card_eq p M k

/-- Deletion probability = uniform fixed-size probability × exact-size mass, for every `k`. -/
example (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} =
      (F.card : ℝ) / M.choose k * (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} :=
  prob_survivors_mem_eq_ratio p hF

example (p : unitInterval) {M k : ℕ} {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} * M.choose k =
      F.card * (deletionLaw (host M) p).real {ω | (survivors M ω).card = k} :=
  prob_survivors_mem_mul_choose p hF

/-- The empty host `M = 0`: nothing is deleted, so no survivor is the sure event. -/
example (p : unitInterval) :
    (deletionLaw (host 0) p).real {ω | (survivors 0 ω).card = 0} = 1 := by
  simpa using prob_card_eq p 0 0

/-- `k = 0`: the family `{∅}` has mass `p^M` (everything deleted). -/
example (p : unitInterval) (M : ℕ) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ ({∅} : Finset (Finset ℕ))} =
      (p : ℝ) ^ M := by
  have h : ({∅} : Finset (Finset ℕ)) ⊆ (host M).powersetCard 0 := by simp
  simpa using prob_survivors_mem p h

/-- `k > M`: a family of `k`-subsets of `host M` is empty and has mass `0`. -/
example (p : unitInterval) {M k : ℕ} (hk : M < k) {F : Finset (Finset ℕ)}
    (hF : F ⊆ (host M).powersetCard k) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ F} = 0 := by
  have hC : M.choose k = 0 := Nat.choose_eq_zero_of_lt hk
  rw [prob_survivors_mem_eq_ratio p hF, hC]
  simp

/-- The empty family has mass `0` for every `k`. -/
example (p : unitInterval) (M k : ℕ) :
    (deletionLaw (host M) p).real {ω | survivors M ω ∈ (∅ : Finset (Finset ℕ))} = 0 := by
  rw [prob_survivors_mem p (empty_subset ((host M).powersetCard k))]
  simp

/-- The fixed-size count from the Bernoulli input, restated token for token. -/
example (hB : ∀ {M : ℕ}, LargeHost M →
      ((M : ℝ) + 1) * (deletionLaw (host M) delta).real
        {ω | containsSidon (survivors M ω) (target M)} < Real.exp (-Real.sqrt M / 10 ^ 10))
    (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    ((((host (host93 N)).powersetCard N).filter fun B : Finset ℕ =>
        ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧ (93 / 100 : ℝ) * Real.sqrt N ≤ S.card).card : ℝ) /
      ((host93 N).choose N : ℝ) < Real.exp (-Real.sqrt (host93 N) / 10 ^ 10) :=
  exceptional_hosts_lt_of_bernoulli hB N hN

/-- The Bernoulli input itself, unconditional (edge rows from `Final93.edge_rows`). -/
example {M : ℕ} (hm : LargeHost M) :
    ((M : ℝ) + 1) * (deletionLaw (host M) delta).real
      {ω | containsSidon (survivors M ω) (target M)} < Real.exp (-Real.sqrt M / 10 ^ 10) :=
  bernoulliMargin hm

/-- **The fixed-size count, unconditional**, restated token for token. It counts `N`-subsets
of the finite interval host `host (host93 N) = {1, …, host93 N}`. -/
example (N : ℕ) (hN : 2 ^ 332 ≤ N) :
    ((((host (host93 N)).powersetCard N).filter fun B : Finset ℕ =>
        ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧ (93 / 100 : ℝ) * Real.sqrt N ≤ S.card).card : ℝ) /
      ((host93 N).choose N : ℝ) < Real.exp (-Real.sqrt (host93 N) / 10 ^ 10) :=
  exceptional_hosts_lt N hN

/-- The first allowed size `N = 2^332`. -/
example :
    ((((host (host93 (2 ^ 332))).powersetCard (2 ^ 332)).filter fun B : Finset ℕ =>
        ∃ S ⊆ B, IsSidon (S : Set ℕ) ∧
          (93 / 100 : ℝ) * Real.sqrt ((2 ^ 332 : ℕ) : ℝ) ≤ S.card).card : ℝ) /
      ((host93 (2 ^ 332)).choose (2 ^ 332) : ℝ) <
        Real.exp (-Real.sqrt (host93 (2 ^ 332)) / 10 ^ 10) :=
  exceptional_hosts_lt _ le_rfl

/-- The interval host is `Finset.Icc 1 M`; the empty host `M = 0` has no points. -/
example (M : ℕ) : host M = Finset.Icc 1 M := rfl
example : host 0 = ∅ := rfl

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.prob_survivors_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prob_survivors_mem

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.prob_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prob_card_eq

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.prob_survivors_mem_mul_choose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prob_survivors_mem_mul_choose

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.prob_survivors_mem_eq_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prob_survivors_mem_eq_ratio

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.exceptional_hosts_lt_of_bernoulli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exceptional_hosts_lt_of_bernoulli

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.bernoulliMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bernoulliMargin

/--
info: 'ErdosSwarm.Erdos530Gap93.FixedSize.exceptional_hosts_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms exceptional_hosts_lt
