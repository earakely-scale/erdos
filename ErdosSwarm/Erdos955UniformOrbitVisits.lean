import ErdosSwarm.Erdos955UniformIntervals
import ErdosSwarm.Erdos955SquareDivisorAgreement

/-!
# Moving finite targets and intersections of aliquot orbits

An alternating residue itinerary can visit a finite target only if its start
or the negative of its start occurs among the target residues. The uniform
itinerary law therefore bounds visits independently of the values in the target
and of the interval start. Taking the orbit of a second input as the target
gives a bound for the number of ordered pairs of intersecting orbits.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)

/-- Ordered pairs of starts in the two length-`L` intervals whose orbits
share a value through time `k`. The two visiting times may differ. -/
def aliquotOrbitMeetingPairs (k u v L : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico u (u + L)) ×ˢ (Ico v (v + L))).filter fun p =>
    ∃ i j : Fin (k + 1), s^[i.val] p.1 = s^[j.val] p.2

/-- Counting offsets from `u` is equivalent to filtering `[u, u + L)`. -/
theorem intervalCount_eq_card_filter_Ico (A : Set ℕ) [DecidablePred (· ∈ A)] (u L : ℕ) :
    intervalCount A u L = ((Ico u (u + L)).filter (· ∈ A)).card := by
  have hI : (range L).map (addLeftEmbedding u) = Ico u (u + L) := by
    rw [range_eq_Ico, map_add_left_Ico, add_zero]
  rw [← hI, filter_map, card_map, intervalCount, Nat.count_eq_card_filter_range]
  rfl

open scoped Classical

/-- At most twice as many initial residues as target residues can produce an
alternating itinerary that hits `R`, including at time zero. -/
theorem ncard_alternating_hit_residues_le {m : ℕ} (k : ℕ) (R : Finset (ZMod m)) :
    {a : ZMod m | ∃ j : Fin (k + 1), (-1) ^ j.val * a ∈ R}.ncard ≤ 2 * R.card := by
  have hsub : {a : ZMod m | ∃ j : Fin (k + 1), (-1) ^ j.val * a ∈ R} ⊆
      ↑(R ∪ R.image (-·)) := by
    rintro a ⟨j, hj⟩
    rcases neg_one_pow_eq_or (ZMod m) j.val with h | h
    · exact mem_union_left _ (by simpa [h] using hj)
    · exact mem_union_right _ (mem_image.mpr ⟨-a, by simpa [h] using hj, neg_neg a⟩)
  calc
    _ ≤ ((R ∪ R.image (-·) : Finset _) : Set _).ncard :=
      Set.ncard_le_ncard hsub (finite_toSet _)
    _ = (R ∪ R.image (-·)).card := Set.ncard_coe_finset _
    _ ≤ R.card + (R.image (-·)).card := card_union_le ..
    _ ≤ 2 * R.card := by simpa only [two_mul] using Nat.add_le_add_left card_image_le R.card

/-- For fixed horizon and target size, a single length threshold bounds visits
through time `k` in every translated interval and for every such target. -/
theorem uniform_intervalCount_aliquotOrbitVisits (k K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ (u : ℕ) (T : Finset ℕ), T.card ≤ K →
      (intervalCount (aliquotOrbitVisits k T) u L : ℝ) < ε * L := by
  obtain ⟨m, hlarge⟩ := exists_nat_gt (2 * (K : ℝ) / (ε / 2))
  have hm : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hlarge
  have hsmall : 2 * (K : ℝ) / m < ε / 2 := by
    rw [div_lt_iff₀ hm, mul_comm (ε / 2)]
    exact (div_lt_iff₀ (half_pos hε)).mp hlarge
  filter_upwards [uniform_aliquot_itineraries (Nat.cast_pos.mp hm) k (half_pos hε),
    eventually_gt_atTop (0 : ℕ)] with L huniform hL
  intro u T hT
  let R : Finset (ZMod m) := T.image (Nat.cast : ℕ → ZMod m)
  let F : Set (Fin (k + 1) → ZMod m) := {f | ∃ j, f j ∈ R}
  let A := {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}
  let B := {a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}
  have hsub : aliquotOrbitVisits k T ⊆ A := by
    rintro n ⟨j, hj, ht⟩
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, mem_image_of_mem _ ht⟩
  have hcount : intervalCount (aliquotOrbitVisits k T) u L ≤ intervalCount A u L :=
    Nat.count_mono_left fun _ _ hn => hsub hn
  have hcard : B.ncard ≤ 2 * K :=
    (ncard_alternating_hit_residues_le k R).trans (Nat.mul_le_mul_left 2 (card_image_le.trans hT))
  have hmass : (B.ncard : ℝ) / m < ε / 2 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hcard) hm.le).trans_lt hsmall
  have herr : (intervalCount A u L : ℝ) / L - (B.ncard : ℝ) / m < ε / 2 := by
    convert! (abs_lt.mp (huniform u F)).2
  exact (Nat.cast_le.mpr hcount).trans_lt
    ((div_lt_iff₀ (Nat.cast_pos.mpr hL : (0 : ℝ) < L)).mp (by linarith only [hmass, herr]))

/-- Uniformly in both interval starts, the fraction of ordered pairs whose
orbits intersect through a fixed time tends to zero. -/
theorem uniform_card_aliquotOrbitMeetingPairs (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ u v : ℕ,
      ((aliquotOrbitMeetingPairs k u v L).card : ℝ) < ε * (L : ℝ) ^ 2 := by
  filter_upwards [uniform_intervalCount_aliquotOrbitVisits k (k + 1) hε,
    eventually_gt_atTop (0 : ℕ)] with L hvisit hL
  intro u v
  let targets (y : ℕ) := (range (k + 1)).image fun j => s^[j] y
  let row (y : ℕ) := (Ico u (u + L)).filter (· ∈ aliquotOrbitVisits k (targets y))
  have hrow (y : ℕ) : ((row y).card : ℝ) < ε * L := by
    simpa only [row, ← intervalCount_eq_card_filter_Ico] using
      hvisit u (targets y) (card_image_le.trans (card_range _).le)
  have hmeets (x y : ℕ) : (∃ i j : Fin (k + 1), s^[i.val] x = s^[j.val] y) ↔
      x ∈ aliquotOrbitVisits k (targets y) := by
    constructor
    · rintro ⟨i, j, hij⟩
      exact ⟨i.val, Nat.le_of_lt_succ i.isLt, mem_image.mpr ⟨j.val, mem_range.mpr j.isLt, hij.symm⟩⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨j, hj, hij⟩ := mem_image.mp hx
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, mem_range.mp hj⟩, hij.symm⟩
  have hpairs : (aliquotOrbitMeetingPairs k u v L).card = ∑ y ∈ Ico v (v + L), (row y).card := by
    simpa only [sum_const, smul_eq_mul, mul_one] using
      sum_finset_product_right (aliquotOrbitMeetingPairs k u v L) (Ico v (v + L)) row
        (f := fun _ => (1 : ℕ)) (fun p => by
          simp only [aliquotOrbitMeetingPairs, mem_filter, mem_product, row, hmeets]
          tauto)
  rw [hpairs, Nat.cast_sum]
  calc
    _ < ∑ _y ∈ Ico v (v + L), ε * L :=
      sum_lt_sum_of_nonempty (nonempty_Ico.mpr (by omega)) fun y _ => hrow y
    _ = ε * (L : ℝ) ^ 2 := by simp [sq, mul_left_comm]

end ErdosSwarm.Erdos955
