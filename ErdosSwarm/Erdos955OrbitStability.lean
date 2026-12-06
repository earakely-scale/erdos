import ErdosSwarm.Erdos955AliquotItineraries
import ErdosSwarm.Erdos955AliquotRatioConcentration
import ErdosSwarm.Erdos955InjectiveVisits
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Stability of the aliquot ratio and bounded-period returns

On any forward-invariant domain where the aliquot sum is injective, a ratio
change of at least a fixed positive tolerance through any fixed time occurs
on a set of natural density zero. This includes periodic points of arbitrary
period. The same conclusion holds for all starting points assuming Erdős #955.

Outside the alternating-residue exceptions, all iterates through the given
time have the same gcd with a chosen factorial. A visit bound controls the
orbits on which this gcd approximates any of the ratios poorly. On an
invariant injective domain the restricted visit estimate supplies this bound.

On a positive returning orbit some step is nonincreasing and some step is
nondecreasing. Stability therefore puts the initial ratio near one. The
unconditional short-interval bound makes the density of such inputs
arbitrarily small.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)

/-- Inputs with an absolute ratio change of at least `ε` by time `k`. -/
def aliquotRatioDeviationSet (k : ℕ) (ε : ℝ) : Set ℕ :=
  {n | ∃ j ≤ k, ε ≤ |aliquotRatio (s^[j] n) - aliquotRatio n|}

/-- Inputs that return to their starting value at a positive time through `k`. -/
def aliquotReturnSet (k : ℕ) : Set ℕ :=
  {n | ∃ j, 0 < j ∧ j ≤ k ∧ s^[j] n = n}

private theorem hasDensity_zero_of_upperDensity_lt {A : Set ℕ}
    (h : ∀ δ > (0 : ℝ), A.upperDensity < δ) : A.HasDensity 0 := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  exact eventually_lt_of_limsup_lt (h δ hδ)
    (isBoundedUnder_of ⟨1, A.partialDensity_le_one Set.univ⟩)

private theorem upperDensity_insert_zero_le (A : Set ℕ) :
    (insert 0 A).upperDensity ≤ A.upperDensity := by
  calc
    _ ≤ ({0} : Set ℕ).upperDensity + A.upperDensity :=
      upperDensity_le_add_of_subset_union (by rw [Set.singleton_union])
    _ = _ := by
      rw [show ({0} : Set ℕ).upperDensity = 0 from
        (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0)).limsup_eq, zero_add]

-- Congruence up to a sign preserves the gcd with the modulus.
private theorem gcd_eq_of_alternating_natCast {M a n j : ℕ}
    (h : (a : ZMod M) = (-1) ^ j * (n : ZMod M)) : M.gcd a = M.gcd n := by
  have hmod := (ZMod.intCast_eq_intCast_iff' (a : ℤ) ((-1 : ℤ) ^ j * n) M).mp (by simpa using h)
  have hgcd := congrArg (fun x : ℤ => x.gcd M) hmod
  simp only [Int.gcd_emod] at hgcd
  simpa [Int.gcd, Int.natAbs_mul, Int.natAbs_pow, Nat.gcd_comm M] using hgcd

-- The gcd approximation works on any set of starts with a uniform bound on visits.
private theorem hasDensity_zero_aliquotRatioDeviationSet_of_visits {P : Set ℕ}
    (k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hvisits : ∀ δ > (0 : ℝ), ∃ b > (0 : ℝ), ∀ A : Set ℕ, A.upperDensity < b →
      (P ∩ {n : ℕ | ∃ j ≤ k, s^[j] n ∈ A}).upperDensity < δ) :
    (P ∩ aliquotRatioDeviationSet k ε).HasDensity 0 := by
  apply hasDensity_zero_of_upperDensity_lt
  intro δ hδ
  obtain ⟨b, hb, hvisit⟩ := hvisits δ hδ
  obtain ⟨Y, hY, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat (1 / ε)).eventually_lt_const hb)).exists
  let M := Y.factorial
  let E := {n : ℕ | 0 < n ∧ ε ≤ aliquotRatio n - aliquotRatio (M.gcd n)}
  let V := {n : ℕ | ∃ j ≤ k, s^[j] n ∈ insert 0 E}
  let R := {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod M) ≠ (-1) ^ j * (n : ZMod M)}
  have hE : E.upperDensity ≤ 1 / ((Y : ℝ) * ε) :=
    limsup_le_of_le (u := E.partialDensity Set.univ)
      (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
      (.of_forall fun X => partialDensity_aliquotRatio_sub_gcd_ge_le X hY
        (fun _ hd hdY => Nat.dvd_factorial hd hdY) hε)
  have hV : (P ∩ V).upperDensity < δ := by
    apply hvisit
    apply ((upperDensity_insert_zero_le E).trans hE).trans_lt
    simpa only [div_div, mul_comm ε] using hsmall
  have hcover : P ∩ aliquotRatioDeviationSet k ε ⊆ R ∪ (P ∩ V) := by
    rintro n ⟨hnP, j, hj, hdev⟩
    by_cases hr : n ∈ R
    · exact Or.inl hr
    refine Or.inr ⟨hnP, ?_⟩
    by_contra hv
    have hbounds (i : ℕ) (hi : i ≤ k) :
        aliquotRatio (M.gcd n) ≤ aliquotRatio (s^[i] n) ∧
          aliquotRatio (s^[i] n) < aliquotRatio (M.gcd n) + ε := by
      have hpos := Nat.pos_of_ne_zero (fun hz => hv ⟨i, hi, Or.inl hz⟩)
      have hres : (s^[i] n : ZMod M) = (-1) ^ i * (n : ZMod M) :=
        not_ne_iff.mp (fun he => hr ⟨i, hi, he⟩)
      rw [← gcd_eq_of_alternating_natCast hres]
      refine ⟨aliquotRatio_gcd_le M hpos, ?_⟩
      have herr : aliquotRatio (s^[i] n) - aliquotRatio (M.gcd (s^[i] n)) < ε :=
        lt_of_not_ge (fun he => hv ⟨i, hi, Or.inr ⟨hpos, he⟩⟩)
      linarith only [herr]
    obtain ⟨h0, h0'⟩ := hbounds 0 (Nat.zero_le k)
    obtain ⟨hjlo, hjhi⟩ := hbounds j hj
    simp only [Function.iterate_zero, id_eq] at h0 h0'
    exact hdev.not_gt (abs_lt.mpr
      ⟨by linarith only [h0', hjlo], by linarith only [h0, hjhi]⟩)
  apply (upperDensity_le_add_of_subset_union hcover).trans_lt
  rw [show R.upperDensity = 0 from
    (hasBuckDensityZero_aliquot_orbit_exceptions (Nat.factorial_pos Y) k).hasDensity_zero.limsup_eq,
    zero_add]
  exact hV

/-- Assuming the pinned Erdős #955 conjecture, an absolute ratio change of at
least `ε > 0` through any fixed horizon has natural density zero. -/
theorem hasDensity_zero_aliquotRatioDeviationSet (h : type_of% @_root_.Erdos955.erdos_955)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) : (aliquotRatioDeviationSet k ε).HasDensity 0 := by
  rw [← Set.univ_inter (aliquotRatioDeviationSet k ε)]
  apply hasDensity_zero_aliquotRatioDeviationSet_of_visits k hε
  intro δ hδ
  simpa only [Set.univ_inter] using exists_upperDensity_aliquot_orbit_visits_lt h k hδ

/-- On a forward-invariant domain where the aliquot sum is injective, starts
with a fixed positive ratio deviation through a fixed horizon have density zero. -/
theorem hasDensity_zero_aliquotRatioDeviationSet_of_injOn {P : Set ℕ}
    (hmap : Set.MapsTo s P P) (hinj : Set.InjOn s P) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (P ∩ aliquotRatioDeviationSet k ε).HasDensity 0 := by
  apply hasDensity_zero_aliquotRatioDeviationSet_of_visits k hε
  intro δ hδ
  obtain ⟨b, hb, hvisit⟩ := exists_upperDensity_aliquot_orbit_visits_lt_of_injOn k hδ
  exact ⟨b, hb, hvisit P hmap hinj⟩

/-- Among all natural numbers, the periodic starts whose aliquot ratio changes
by at least `ε > 0` by time `k` have density zero, with no bound on the period. -/
theorem hasDensity_zero_periodic_aliquotRatioDeviationSet (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (Function.periodicPts s ∩ aliquotRatioDeviationSet k ε).HasDensity 0 := by
  exact hasDensity_zero_aliquotRatioDeviationSet_of_injOn (Function.bijOn_periodicPts s).mapsTo
    (Function.bijOn_periodicPts s).injOn k hε

-- The steps around a positive cycle have the same sum before and after a cyclic shift.
-- Consequently the step ratios attain values on both sides of one, allowing equality.
private theorem abs_aliquotRatio_sub_one_lt_of_return {n j : ℕ} (hn : n ≠ 0) (hj : 0 < j)
    (hreturn : s^[j] n = n) {η : ℝ}
    (hclose : ∀ i < j, |aliquotRatio (s^[i] n) - aliquotRatio n| < η) :
    |aliquotRatio n - 1| < η := by
  let a (i : ℕ) := s^[i] n
  change ∀ i < j, |aliquotRatio (a i) - aliquotRatio n| < η at hclose
  have hpos (i : ℕ) (hi : i < j) : 0 < a i := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hn
    calc
      n = s^[j] n := hreturn.symm
      _ = s^[j - i] (a i) := by
        change s^[j] n = s^[j - i] (s^[i] n)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]
      _ = 0 := by rw [hz]; exact Function.iterate_fixed (show s 0 = 0 by decide) _
  have hsum : ∑ i ∈ range j, a (i + 1) = ∑ i ∈ range j, a i := by
    have e := sum_range_succ' a j
    rw [sum_range_succ, show a j = a 0 from hreturn] at e
    exact (Nat.add_right_cancel e).symm
  have hne := nonempty_range_iff.mpr hj.ne'
  obtain ⟨lo, hlo, hdown⟩ := exists_le_of_sum_le hne hsum.le
  obtain ⟨hi, hhi, hup⟩ := exists_le_of_sum_le hne hsum.ge
  have hrlo : aliquotRatio (a lo) ≤ 1 := by
    rw [aliquotRatio, div_le_iff₀ (Nat.cast_pos.mpr (hpos lo (mem_range.mp hlo))),
      one_mul, Nat.cast_le]
    simpa only [a, Function.iterate_succ_apply'] using hdown
  have hrhi : 1 ≤ aliquotRatio (a hi) := by
    rw [aliquotRatio, le_div_iff₀ (Nat.cast_pos.mpr (hpos hi (mem_range.mp hhi))),
      one_mul, Nat.cast_le]
    simpa only [a, Function.iterate_succ_apply'] using hup
  exact abs_lt.mpr
    ⟨by linarith only [hrhi, (abs_lt.mp (hclose hi (mem_range.mp hhi))).2],
     by linarith only [hrlo, (abs_lt.mp (hclose lo (mem_range.mp hlo))).1]⟩

/-- Assuming the pinned Erdős #955 conjecture, inputs returning at some
positive time at most `k` have natural density zero. -/
theorem hasDensity_zero_aliquotReturnSet (h : type_of% @_root_.Erdos955.erdos_955) (k : ℕ) :
    (aliquotReturnSet k).HasDensity 0 := by
  apply hasDensity_zero_of_upperDensity_lt
  intro δ hδ
  obtain ⟨η, hη, hwindow⟩ := exists_radius_upperDensity_aliquotRatio_lt hδ
  let W := {n : ℕ | |aliquotRatio n - 1| ≤ η}
  have hcover : aliquotReturnSet k ⊆ insert 0 W ∪ aliquotRatioDeviationSet k η := by
    rintro n ⟨j, hj, hjk, hret⟩
    by_cases hn : n = 0
    · exact Or.inl (Or.inl hn)
    by_cases hdev : n ∈ aliquotRatioDeviationSet k η
    · exact Or.inr hdev
    exact Or.inl (Or.inr (abs_aliquotRatio_sub_one_lt_of_return hn hj hret
      (fun i hi => lt_of_not_ge fun he => hdev ⟨i, hi.le.trans hjk, he⟩)).le)
  apply (upperDensity_le_add_of_subset_union hcover).trans_lt
  rw [show (aliquotRatioDeviationSet k η).upperDensity = 0 from
    (hasDensity_zero_aliquotRatioDeviationSet h k hη).limsup_eq, add_zero]
  exact (upperDensity_insert_zero_le W).trans_lt (hwindow 1)

end ErdosSwarm.Erdos955
