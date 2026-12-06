import ErdosSwarm.Erdos955AliquotItineraries
import ErdosSwarm.Erdos955AliquotRatio

/-!
# Lower bounds along a finite aliquot orbit

Fix a horizon `k` and a tolerance `ε > 0`. The inputs for which an aliquot
ratio through time `k` falls more than `ε` below the initial ratio have
natural density zero. On the complement, multiplying the successive ratios
gives a simultaneous lower bound for the iterate sizes.

Modulo `Y!`, the alternating residue law makes `gcd(Y!, n)` a divisor of
each iterate outside a set of upper Buck density zero. Orbits reaching zero
also have upper Buck density zero. At every other input, the ratio at the
common divisor bounds all the iterate ratios from below, so the approximation
error at the initial input controls the whole finite orbit.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- Inputs where the ratio drops by more than `ε` at some time through `k`. -/
def aliquotRatioDropSet (k : ℕ) (ε : ℝ) : Set ℕ :=
  {n | ∃ j ≤ k, aliquotRatio (s^[j] n) + ε < aliquotRatio n}

private theorem hasBuckDensityZero_orbit_hits_zero (k : ℕ) :
    HasBuckDensityZero {n : ℕ | ∃ j ≤ k, s^[j] n = 0} := by
  have hzero : HasBuckDensityZero ({0} : Set ℕ) := by
    intro δ hδ
    obtain ⟨m, hm, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      (tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hδ)).exists
    refine ⟨m, fun n : ℕ => (n : ZMod m) = 0, 1 / m, hm, fun n => by simp,
      Set.singleton_subset_iff.mpr (by simp), ?_, hsmall⟩
    simpa using hasDensity_natCast_residues hm ({0} : Set (ZMod m))
  apply (hzero.preimage_iterate_s k).mono
  rintro n ⟨j, hj, hz⟩
  change s^[k] n = 0
  rw [← Nat.sub_add_cancel hj, Function.iterate_add_apply, hz]
  exact Function.iterate_fixed (show s 0 = 0 by decide) _

-- Reducing the residue identity modulo gcd(M,n) sends n to zero.
private theorem gcd_dvd_of_natCast_eq_mul {M n a : ℕ} {u : ZMod M}
    (h : (a : ZMod M) = u * (n : ZMod M)) : M.gcd n ∣ a := by
  let f := ZMod.castHom (Nat.gcd_dvd_left M n) (ZMod (M.gcd n))
  have hn := (ZMod.natCast_eq_zero_iff n (M.gcd n)).mpr (Nat.gcd_dvd_right M n)
  apply (ZMod.natCast_eq_zero_iff a (M.gcd n)).mp
  simpa only [map_natCast, map_mul, hn, mul_zero] using congrArg f h

/-- For any fixed finite horizon, the inputs with a strict ratio drop greater
than a fixed positive tolerance have natural density zero. -/
theorem hasDensity_zero_aliquotRatioDropSet (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (aliquotRatioDropSet k ε).HasDensity 0 := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨Y, hY, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1 / ε)).eventually_lt_const (half_pos hδ))).exists
  let M := Y.factorial
  let R := {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod M) ≠ (-1) ^ j * (n : ZMod M)}
  let Z := {n : ℕ | ∃ j ≤ k, s^[j] n = 0}
  let E := {n : ℕ | 0 < n ∧ ε ≤ aliquotRatio n - aliquotRatio (M.gcd n)}
  have hRZ : (R ∪ Z).HasDensity 0 :=
    ((hasBuckDensityZero_aliquot_orbit_exceptions (Nat.factorial_pos Y) k).union
      (hasBuckDensityZero_orbit_hits_zero k)).hasDensity_zero
  have hcover : aliquotRatioDropSet k ε ⊆ (R ∪ Z) ∪ E := by
    rintro n ⟨j, hj, hdrop⟩
    by_cases hbad : n ∈ R ∪ Z
    · exact Or.inl hbad
    have hpos (i : ℕ) (hi : i ≤ k) : 0 < s^[i] n :=
      Nat.pos_of_ne_zero (fun hz => hbad (Or.inr ⟨i, hi, hz⟩))
    have hres : (s^[j] n : ZMod M) = (-1) ^ j * (n : ZMod M) :=
      not_ne_iff.mp (fun h => hbad (Or.inl ⟨j, hj, h⟩))
    have hdiv := gcd_dvd_of_natCast_eq_mul hres
    have hlow : aliquotRatio (M.gcd n) ≤ aliquotRatio (s^[j] n) := by
      simpa only [Nat.gcd_eq_left hdiv] using aliquotRatio_gcd_le (M.gcd n) (hpos j hj)
    exact Or.inr ⟨hpos 0 (Nat.zero_le _), by linarith only [hdrop, hlow]⟩
  filter_upwards [hRZ.eventually_lt_const (half_pos hδ)] with X hX
  have hE : E.partialDensity Set.univ X < δ / 2 := by
    apply (partialDensity_aliquotRatio_sub_gcd_ge_le X hY
      (fun _ hd hle => Nat.dvd_factorial hd hle) hε).trans_lt
    simpa only [div_div, mul_comm ε] using hsmall
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt (by linarith only [hX, hE])

/-- Outside the ratio-drop set, each iterate through time `k` is at least the
initial size times the indicated power of the common lower bound on ratios. -/
theorem mul_pow_le_iterate_s_of_notMem_aliquotRatioDropSet {n k : ℕ} {ε : ℝ}
    (hn : n ∉ aliquotRatioDropSet k ε) :
    ∀ j ≤ k, (n : ℝ) * (max 0 (aliquotRatio n - ε)) ^ j ≤ (s^[j] n : ℝ) := by
  let c := max 0 (aliquotRatio n - ε)
  have hratio (j : ℕ) (hj : j ≤ k) : c ≤ aliquotRatio (s^[j] n) :=
    max_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (sub_le_iff_le_add.mpr (le_of_not_gt (fun h => hn ⟨j, hj, h⟩)))
  have hstep (m : ℕ) : (m : ℝ) * aliquotRatio m = s m := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [show s 0 = 0 by decide]
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)
  intro j hj
  change (n : ℝ) * c ^ j ≤ (s^[j] n : ℝ)
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk := Nat.le_of_succ_le hj
    rw [pow_succ, ← mul_assoc, Function.iterate_succ_apply']
    calc
      _ ≤ (s^[j] n : ℝ) * c := mul_le_mul_of_nonneg_right (ih hjk) (le_max_left _ _)
      _ ≤ (s^[j] n : ℝ) * aliquotRatio (s^[j] n) :=
        mul_le_mul_of_nonneg_left (hratio j hjk) (Nat.cast_nonneg _)
      _ = _ := hstep _

end ErdosSwarm.Erdos955
