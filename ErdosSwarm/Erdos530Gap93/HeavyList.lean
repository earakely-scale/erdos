import ErdosSwarm.Erdos530Gap96.HeavyPacking
import ErdosSwarm.Erdos530Gap96.CommonHits
import ErdosSwarm.Erdos530Gap94.Data

/-!
# The weighted heavy list of threshold Lemma 4 (Erdős #530, 93/100 plan, P4a)

First step of brief P4 (`incidence_packing`). Write `n = |B|` and `w_g = |hits S B g|` for an
integer isometry `g`. If distinct isometries have at most `J` common hits, `1 < K`, `1 ≤ H` and
`K n J / (K - 1) ≤ H²`, then the heavy maps (`w_g ≥ H`) have total weight `T ≤ K n`. Indeed,
with `h` heavy maps, Cauchy–Schwarz over `B` with the full hit sets gives
`T² ≤ n (T + h (h - 1) J) ≤ n T + n J T² / H²`, since `h H ≤ T`. So `T ≤ K n` and `h ≤ K n / H`.
Closing the list under inversion at most doubles its size, and each added inverse is light, so
the closed list `Λ` has `|Λ| ≤ 2 K n / H` and `∑_{g ∈ Λ} w_g ≤ 2 K n`. Every map outside `Λ` has
`w_g < H`.

This generalizes Gap96 `heavyIsometries_card_le`, which assumes `2 n J ≤ H²` and marks only
`⌈H⌉` hits per map. At `K = 16` brief P4 supplies only `16 n J / 15 ≤ H²`.
[Threshold Lemma 4](../../experiments/erdos530/upper-slope-threshold/NOTES.md)
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap103

noncomputable section

/-- Cauchy–Schwarz over `B` with full rows: if every `mark g ⊆ B` and distinct marks share at
most `J` points, then `(∑ w)² ≤ |B| (∑ w + |T| (|T| - 1) J)`. -/
theorem sum_card_sq_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (B : Finset ℕ)
    (mark : ι → Finset ℕ) {J : ℝ} (hB : ∀ g ∈ T, mark g ⊆ B)
    (hpair : ∀ g ∈ T, ∀ k ∈ T, g ≠ k → ((mark g ∩ mark k).card : ℝ) ≤ J) :
    (∑ g ∈ T, ((mark g).card : ℝ)) ^ 2 ≤
      B.card * (∑ g ∈ T, ((mark g).card : ℝ) + T.card * ((T.card : ℝ) - 1) * J) := by
  classical
  let a (g : ι) (x : ℕ) : ℝ := if x ∈ mark g then 1 else 0
  have indicator_sum (C : Finset ℕ) (hC : C ⊆ B) :
      (∑ x ∈ B, if x ∈ C then (1 : ℝ) else 0) = C.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hC]
  have row (g : ι) (hg : g ∈ T) : ∑ x ∈ B, a g x = ((mark g).card : ℝ) :=
    indicator_sum _ (hB g hg)
  have overlap (g k : ι) (hg : g ∈ T) :
      ∑ x ∈ B, a g x * a k x = ((mark g ∩ mark k).card : ℝ) := by
    calc
      _ = ∑ x ∈ B, if x ∈ mark g ∩ mark k then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ mark g <;> by_cases hy : x ∈ mark k <;> simp [a, hx, hy]
      _ = _ := indicator_sum _ (inter_subset_left.trans (hB g hg))
  have upper (g : ι) (hg : g ∈ T) (k : ι) (hk : k ∈ T) :
      ∑ x ∈ B, a g x * a k x ≤ (if g = k then ((mark g).card : ℝ) - J else 0) + J := by
    rw [overlap g k hg]
    by_cases he : g = k
    · subst k
      simp
    · simpa [he] using hpair g hg k hk he
  have first : ∑ x ∈ B, ∑ g ∈ T, a g x = ∑ g ∈ T, ((mark g).card : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl row
  have second : ∑ x ∈ B, (∑ g ∈ T, a g x) ^ 2 ≤
      ∑ g ∈ T, ((mark g).card : ℝ) + T.card * ((T.card : ℝ) - 1) * J := by
    calc
      _ = ∑ g ∈ T, ∑ k ∈ T, ∑ x ∈ B, a g x * a k x := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ g ∈ T, ∑ k ∈ T, ((if g = k then ((mark g).card : ℝ) - J else 0) + J) :=
        sum_le_sum fun g hg => sum_le_sum fun k hk => upper g hg k hk
      _ = ∑ g ∈ T, (((mark g).card : ℝ) - J + T.card * J) :=
        sum_congr rfl fun g hg => by simp [sum_add_distrib, hg]
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,
          nsmul_eq_mul]; ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := fun x => ∑ g ∈ T, a g x)
  rw [first] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left second (Nat.cast_nonneg _))

/-- The arithmetic of threshold Lemma 4: `T² ≤ n (T + h² J)`, `h H ≤ T` and
`K n J ≤ (K - 1) H²` give `T ≤ K n`. -/
theorem weight_le_of_moment {n T h K H J : ℝ} (hn : 0 ≤ n) (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hK : 1 < K) (hH : 0 ≤ H) (hmom : T ^ 2 ≤ n * (T + h ^ 2 * J))
    (hhT : h * H ≤ T) (hsep : K * n * J ≤ (K - 1) * H ^ 2) : T ≤ K * n := by
  have hK0 : 0 ≤ K := by linarith
  have h1 : K * n * J * h ^ 2 ≤ (K - 1) * H ^ 2 * h ^ 2 :=
    mul_le_mul_of_nonneg_right hsep (sq_nonneg h)
  have h2 : (h * H) ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (mul_nonneg hh hH) hhT 2
  have h3 : (K - 1) * (h * H) ^ 2 ≤ (K - 1) * T ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : K * T ^ 2 ≤ K * (n * (T + h ^ 2 * J)) := mul_le_mul_of_nonneg_left hmom hK0
  have h5 : T * T ≤ (K * n) * T := by nlinarith only [h1, h3, h4]
  rcases hT.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h5 h0

/-- The heavy maps (`w_g ≥ H`) have total weight at most `K n` and number at most `K n / H`. -/
theorem heavyIsometries_weight_le {S B : Finset ℕ} {K H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hK : 1 < K) (hH : 1 ≤ H) (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    (∑ g ∈ Erdos530Gap96.heavyIsometries S B H, ((hits S B g).card : ℝ)) ≤ K * B.card ∧
      ((Erdos530Gap96.heavyIsometries S B H).card : ℝ) ≤ K * B.card / H := by
  classical
  set T := Erdos530Gap96.heavyIsometries S B H with hTdef
  set W := ∑ g ∈ T, ((hits S B g).card : ℝ) with hW
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hJ : 0 ≤ J := (Nat.cast_nonneg _).trans (hpair (false, 0) (true, 0) (by decide))
  have hcs := sum_card_sq_le T B (hits S B) (fun g _ x hx => (mem_hits.mp hx).1)
    (fun g _ k _ hne => hpair g k hne)
  have hTc : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
  have hmom : W ^ 2 ≤ B.card * (W + (T.card : ℝ) ^ 2 * J) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : (T.card : ℝ) * ((T.card : ℝ) - 1) * J ≤ (T.card : ℝ) ^ 2 * J := by nlinarith
    linarith
  have hhT : (T.card : ℝ) * H ≤ W := by
    have := card_nsmul_le_sum T (fun g => ((hits S B g).card : ℝ)) H
      fun g hg => (Erdos530Gap96.mem_heavyIsometries hHpos g).mp hg
    rwa [nsmul_eq_mul] at this
  have hsep' : K * B.card * J ≤ (K - 1) * H ^ 2 := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < K - 1)).mp hsep
    linarith
  have hWle : W ≤ K * B.card :=
    weight_le_of_moment (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _) hTc hK
      hHpos.le hmom hhT hsep'
  exact ⟨hWle, (le_div_iff₀ hHpos).mpr (hhT.trans hWle)⟩

/-- **P4a.** The inverse-closed heavy list of threshold Lemma 4. `Λ` has at most `2 K n / H`
members and total weight at most `2 K n`, it is closed under `isoInv`, and every map outside it
has fewer than `H` hits. -/
theorem heavy_list_of_common_hits {S B : Finset ℕ} {K H J : ℝ}
    (hpair : ∀ g k : Bool × ℤ, g ≠ k → ((hits S B g ∩ hits S B k).card : ℝ) ≤ J)
    (hK : 1 < K) (hH : 1 ≤ H) (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ),
      (Λ.card : ℝ) ≤ 2 * K * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * K * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H := by
  classical
  set T := Erdos530Gap96.heavyIsometries S B H with hTdef
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  obtain ⟨hW, hcard⟩ := heavyIsometries_weight_le hpair hK hH hsep
  rw [← hTdef] at hW hcard
  let Λ := T ∪ T.image isoInv
  have hlight : ∀ g ∉ T, ((hits S B g).card : ℝ) < H := fun g hg =>
    lt_of_not_ge fun hh => hg ((Erdos530Gap96.mem_heavyIsometries hHpos g).mpr hh)
  refine ⟨Λ, ?_, ?_, ?_, ?_⟩
  · have : (Λ.card : ℝ) ≤ T.card + (T.card : ℝ) := by
      exact_mod_cast (card_union_le T (T.image isoInv)).trans
        (Nat.add_le_add_left card_image_le _)
    calc (Λ.card : ℝ) ≤ T.card + (T.card : ℝ) := this
      _ ≤ K * B.card / H + K * B.card / H := add_le_add hcard hcard
      _ = 2 * K * B.card / H := by ring
  · have hsplit : Λ = T ∪ (T.image isoInv \ T) := (union_sdiff_self_eq_union).symm
    have hdisj : Disjoint T (T.image isoInv \ T) := disjoint_sdiff
    have hextra : (∑ g ∈ T.image isoInv \ T, ((hits S B g).card : ℝ)) ≤
        ((T.image isoInv \ T).card : ℝ) * H := by
      have := sum_le_card_nsmul (T.image isoInv \ T) (fun g => ((hits S B g).card : ℝ)) H
        fun g hg => (hlight g (mem_sdiff.mp hg).2).le
      rwa [nsmul_eq_mul] at this
    have hc : ((T.image isoInv \ T).card : ℝ) ≤ T.card := by
      exact_mod_cast (card_le_card sdiff_subset).trans card_image_le
    have hTH : (T.card : ℝ) * H ≤ K * B.card := by
      have := (le_div_iff₀ hHpos).mp hcard
      linarith
    rw [hsplit, sum_union hdisj]
    nlinarith only [hW, hextra, hc, hTH, hHpos]
  · intro g hg
    rcases mem_union.mp hg with hg | hg
    · exact mem_union_right _ (mem_image_of_mem _ hg)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
      rw [isoInv_isoInv]
      exact mem_union_left _ hk
  · intro g hg
    exact hlight g fun h => hg (mem_union_left _ h)

open ErdosSwarm.Erdos530Gap94 (RepBound) in
/-- P4a under brief P4's hypothesis `RepBound S J`, through Gap96 `card_hits_inter_le`. -/
theorem heavy_list_of_repBound {S B : Finset ℕ} {K H J : ℝ} (hrep : RepBound S J)
    (hK : 1 < K) (hH : 1 ≤ H) (hsep : K * B.card * J / (K - 1) ≤ H ^ 2) :
    ∃ Λ : Finset (Bool × ℤ),
      (Λ.card : ℝ) ≤ 2 * K * B.card / H ∧
      (∑ g ∈ Λ, ((hits S B g).card : ℝ)) ≤ 2 * K * B.card ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H :=
  heavy_list_of_common_hits (fun _ _ h => Erdos530Gap96.card_hits_inter_le hrep.1 hrep.2 h)
    hK hH hsep

end

end ErdosSwarm.Erdos530Gap93
