import ErdosSwarm.Erdos955OrbitStability

/-!
# Deficient numbers in injective aliquot orbits

On a forward-invariant set where the aliquot sum is injective, the
nonincreasing steps start on a set of natural density zero. If the initial
ratio is separated below one, ratio stability keeps the first `k` steps
contracting outside a set of density zero. Their distinct final values fit
below a geometrically smaller cutoff. The short-interval bound accounts for
initial ratios close to one, including fixed points.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

private theorem iterate_le_of_aliquot_steps_le {c : ℝ} (hc : 0 ≤ c) (n k : ℕ)
    (h : ∀ j < k, (s (s^[j] n) : ℝ) ≤ c * (s^[j] n : ℕ)) :
    (s^[k] n : ℝ) ≤ c ^ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (h k k.lt_succ_self).trans
      (mul_le_mul_of_nonneg_left (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) hc)

/-- Inputs below `X` satisfying `s m ≤ c * m` at each of the first `k` steps
map injectively into the naturals strictly below `⌈c ^ k * X⌉₊`. -/
theorem card_aliquot_contractions_le_of_injOn {P : Set ℕ}
    (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k X : ℕ) {c : ℝ} (hc : 0 < c) :
    ((range X).filter fun n => n ∈ P ∧
      ∀ j < k, (s (s^[j] n) : ℝ) ≤ c * (s^[j] n : ℕ)).card ≤ ⌈c ^ k * X⌉₊ := by
  rw [← card_range ⌈c ^ k * X⌉₊]
  apply card_le_card_of_injOn (s^[k])
  · intro n hn
    obtain ⟨hnX, _, hsteps⟩ := mem_filter.mp hn
    exact mem_range.mpr (Nat.lt_ceil.mpr ((iterate_le_of_aliquot_steps_le hc.le n k hsteps).trans_lt
      (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (mem_range.mp hnX)) (pow_pos hc k))))
  · exact (hinj.iterate hmap k).mono fun _ hn => (mem_filter.mp hn).2.1

/-- In any forward-invariant set where the aliquot sum is injective, the
numbers satisfying `s n ≤ n` have natural density zero among all naturals. -/
theorem hasDensity_zero_nonincreasing_aliquot_of_injOn {P : Set ℕ}
    (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) :
    (P ∩ {n : ℕ | s n ≤ n}).HasDensity 0 := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  have hthird : 0 < δ / 3 := by positivity
  obtain ⟨ρ, hρ, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt hthird
  let η := min (ρ / 2) (1 / 2 : ℝ)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hηρ : η ≤ ρ / 2 := min_le_left ..
  have hc : 0 < 1 - η := by linarith only [show η ≤ 1 / 2 from min_le_right ..]
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le
    (sub_lt_self 1 hη)).eventually_lt_const hthird).exists
  let W := {n : ℕ | |aliquotRatio n - 1| ≤ ρ}
  let D := P ∩ aliquotRatioDeviationSet k η
  let C := {n : ℕ | n ∈ P ∧ ∀ j < k, (s (s^[j] n) : ℝ) ≤ (1 - η) * (s^[j] n : ℕ)}
  have hcover : P ∩ {n : ℕ | s n ≤ n} ⊆ W ∪ (D ∪ C) := by
    rintro n ⟨hnP, hs⟩
    by_cases hnear : n ∈ W
    · exact Or.inl hnear
    by_cases hdev : n ∈ aliquotRatioDeviationSet k η
    · exact Or.inr (Or.inl ⟨hnP, hdev⟩)
    refine Or.inr (Or.inr ⟨hnP, fun j hj => ?_⟩)
    have hr : aliquotRatio n ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hs) (Nat.cast_nonneg n)
    change ¬ |aliquotRatio n - 1| ≤ ρ at hnear
    rw [abs_of_nonpos (sub_nonpos.mpr hr)] at hnear
    have hclose : |aliquotRatio (s^[j] n) - aliquotRatio n| < η :=
      lt_of_not_ge fun hd => hdev ⟨j, hj.le, hd⟩
    have hratio : aliquotRatio (s^[j] n) ≤ 1 - η := by
      linarith only [lt_of_not_ge hnear, (abs_lt.mp hclose).2, hηρ]
    rcases (s^[j] n).eq_zero_or_pos with hz | hp
    · simp [hz, show s 0 = 0 by decide]
    · exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mp hratio
  have hw : ∀ᶠ X in atTop, W.partialDensity Set.univ X < δ / 3 :=
    eventually_lt_of_limsup_lt (hwindow 1) (isBoundedUnder_of ⟨1, W.partialDensity_le_one Set.univ⟩)
  have hd := (hasDensity_zero_aliquotRatioDeviationSet_of_injOn hmap hinj k hη).eventually_lt_const
    hthird
  have hceil : Tendsto (fun X : ℕ => (⌈(1 - η) ^ k * X⌉₊ : ℝ) / X) atTop (𝓝 ((1 - η) ^ k)) :=
    (tendsto_nat_ceil_mul_div_atTop (pow_nonneg hc.le k)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hw, hd, hceil.eventually_lt_const hk] with X hW hD hceilX
  have hC : C.partialDensity Set.univ X < δ / 3 := by
    rw [partialDensity_eq_filter]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (card_aliquot_contractions_le_of_injOn hmap hinj k X hc)) (Nat.cast_nonneg X)).trans_lt hceilX
  change D.partialDensity Set.univ X < δ / 3 at hD
  have hu := partialDensity_le_add_of_subset_union (A := D ∪ C) (B := D) (E := C) Set.Subset.rfl X
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt (by linarith only [hu, hW, hD, hC])

end ErdosSwarm.Erdos955
