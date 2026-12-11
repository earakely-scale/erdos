import ErdosSwarm

/-!
# Erdős #530, 93/100 plan P4a: the weighted heavy list of threshold Lemma 4

Imports only the library root. Restates the Cauchy–Schwarz moment bound, the weight bound on
the heavy maps and the inverse-closed heavy list, under pairwise common hits and under brief
P4's `RepBound`. Checks that P4's separation `K n J / (K - 1) ≤ H²` is Gap96's `2 n J ≤ H²`
at `K = 2` and `16 n J / 15 ≤ H²` at `K = 16`, and that an empty `B` gives an empty list.
-/

open Finset ErdosSwarm.Erdos530Gap103 ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap94 (RepBound)

-- Cauchy–Schwarz over `B` with full rows.
example {ι : Type} [DecidableEq ι] (T : Finset ι) (B : Finset ℕ) (mark : ι → Finset ℕ) {J : ℝ}
    (hB : ∀ g ∈ T, mark g ⊆ B)
    (hpair : ∀ g ∈ T, ∀ k ∈ T, g ≠ k → ((mark g ∩ mark k).card : ℝ) ≤ J) :
    (∑ g ∈ T, ((mark g).card : ℝ)) ^ 2 ≤
      B.card * (∑ g ∈ T, ((mark g).card : ℝ) + T.card * ((T.card : ℝ) - 1) * J) :=
  sum_card_sq_le T B mark hB hpair

-- The arithmetic step: `T² ≤ n (T + h² J)`, `h H ≤ T`, `K n J ≤ (K - 1) H²` give `T ≤ K n`.
example {n T h K H J : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T) (hh : 0 ≤ h) (hK : 1 < K) (hH : 0 ≤ H)
    (hmom : T ^ 2 ≤ n * (T + h ^ 2 * J)) (hhT : h * H ≤ T)
    (hsep : K * n * J ≤ (K - 1) * H ^ 2) : T ≤ K * n :=
  weight_le_of_moment hn hT hh hK hH hmom hhT hsep

-- The heavy maps have total weight at most `K n` and number at most `K n / H`.
example {S B : Finset ℕ} {K H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hK : 1 < K) (hH : 1 ≤ H) (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    (∑ g ∈ ErdosSwarm.Erdos530Gap96.heavyIsometries S B H, ((hits S B g).card : ℝ)) ≤
        K * B.card ∧
      ((ErdosSwarm.Erdos530Gap96.heavyIsometries S B H).card : ℝ) ≤ K * B.card / H :=
  heavyIsometries_weight_le hpair hK hH hsep

-- P4a: the inverse-closed heavy list.
example {S B : Finset ℕ} {K H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hK : 1 < K) (hH : 1 ≤ H) (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ),
      (Λ.card : ℝ) ≤ 2 * K * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * K * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H :=
  heavy_list_of_common_hits hpair hK hH hsep

-- P4a under the hypotheses of brief P4 (`IncidencePacking`): `RepBound S J`, `1 < K`, `1 ≤ H`
-- and `K |B| J / (K - 1) ≤ H²`.
example {S B : Finset ℕ} {K H J : ℝ} (hrep : RepBound S J) (hK : 1 < K) (hH : 1 ≤ H)
    (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ),
      (Λ.card : ℝ) ≤ 2 * K * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * K * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H :=
  heavy_list_of_repBound hrep hK hH hsep

-- At `K = 2` the separation is Gap96's `2 n J ≤ H²`: a list of at most `4 n / H` maps.
example {S B : Finset ℕ} {H J : ℝ} (hrep : RepBound S J) (hH : 1 ≤ H)
    (hsep : 2 * B.card * J ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ), (Λ.card : ℝ) ≤ 2 * 2 * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * 2 * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H :=
  heavy_list_of_repBound hrep (by norm_num) hH (by norm_num; linarith)

-- At `K = 16` brief P4 supplies only `16 n J / 15 ≤ H²`, which Gap96's hypothesis does not cover.
example {S B : Finset ℕ} {H J : ℝ} (hrep : RepBound S J) (hH : 1 ≤ H)
    (hsep : 16 * B.card * J / 15 ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ), (Λ.card : ℝ) ≤ 2 * 16 * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * 16 * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H :=
  heavy_list_of_repBound hrep (by norm_num) hH (by norm_num at hsep ⊢; linarith)

-- An empty `B`: the list is empty, and every map has no hits.
example {S : Finset ℕ} {J : ℝ} (hrep : RepBound S J) :
    ∃ Λ : Finset (Bool × ℤ), Λ = ∅ ∧ ∀ g ∉ Λ, ((hits S ∅ g).card : ℝ) < 1 := by
  obtain ⟨Λ, hc, -, -, hl⟩ := heavy_list_of_repBound (B := ∅) (K := 2) (H := 1) hrep
    (by norm_num) le_rfl (by simp)
  refine ⟨Λ, ?_, hl⟩
  have : (Λ.card : ℝ) ≤ 0 := by simpa using hc
  exact card_eq_zero.mp (by exact_mod_cast le_antisymm this (Nat.cast_nonneg _))

/--
info: 'ErdosSwarm.Erdos530Gap93.heavyIsometries_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms heavyIsometries_weight_le

/--
info: 'ErdosSwarm.Erdos530Gap93.heavy_list_of_common_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms heavy_list_of_common_hits

/--
info: 'ErdosSwarm.Erdos530Gap93.heavy_list_of_repBound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms heavy_list_of_repBound
