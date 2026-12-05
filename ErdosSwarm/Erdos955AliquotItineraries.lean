import ErdosSwarm.Erdos955BuckDensity

/-!
# Residue itineraries of finite aliquot orbits

Modulo a positive integer `m`, the first `k + 1` terms of an aliquot orbit
alternate between its initial residue and its negative outside a set of upper
Buck density zero. The natural density of any family of such itineraries is
therefore the fraction of initial residues whose alternating itinerary lies in
the family.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma

/-- Inputs at which some iterate through time `k` deviates from the alternating
residues have upper Buck density zero. -/
theorem hasBuckDensityZero_aliquot_orbit_exceptions {m : ℕ} (hm : 0 < m) (k : ℕ) :
    HasBuckDensityZero {n : ℕ | ∃ j ≤ k, (s^[j] n : ZMod m) ≠ (-1) ^ j * (n : ZMod m)} := by
  let E := {u : ℕ | ¬m ∣ σ 1 u}
  refine (hasBuckDensityZero_biUnion_finset (range k) (fun i => s^[i] ⁻¹' E)
    (fun i _ => (hasBuckDensityZero_not_dvd_sigma_one hm).preimage_iterate_s i)).mono ?_
  intro n hn
  by_contra hout
  have horbit (j : ℕ) (hj : j ≤ k) : (s^[j] n : ZMod m) = (-1) ^ j * (n : ZMod m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hd : m ∣ σ 1 (s^[j] n) := by
        by_contra hdiv
        exact hout (Set.mem_iUnion₂.mpr ⟨j, mem_range.mpr hj, hdiv⟩)
      rw [Function.iterate_succ_apply', s_cast_eq_neg_of_dvd_sigma_one hd,
        ih (Nat.le_of_succ_le hj), pow_succ]
      ring
  obtain ⟨j, hj, hbad⟩ := hn
  exact hbad (horbit j hj)

/-- The density of the natural numbers whose initial residue lies in `R`. -/
theorem hasDensity_natCast_residues {m : ℕ} (hm : 0 < m) (R : Set (ZMod m)) :
    {n : ℕ | (n : ZMod m) ∈ R}.HasDensity ((R.ncard : ℝ) / m) := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  have hper : Function.Periodic (fun n : ℕ => (n : ZMod m) ∈ R) m := fun n => by simp
  have hcount : Nat.count (fun n : ℕ => (n : ZMod m) ∈ R) m = R.ncard := by
    rw [← card_filter_zmod_val_eq_count, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  simpa only [hcount] using ErdosSwarm.Erdos929.hasDensity_of_periodic hm hper

/-- The joint density through time `k` counts each initial residue once if its
alternating itinerary belongs to `F`. -/
theorem hasDensity_aliquot_itineraries {m : ℕ} (hm : 0 < m) (k : ℕ)
    (F : Set (Fin (k + 1) → ZMod m)) :
    {n : ℕ | (fun j : Fin (k + 1) => (s^[j.val] n : ZMod m)) ∈ F}.HasDensity
      (({a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}.ncard : ℝ) / m) := by
  let R := {a : ZMod m | (fun j : Fin (k + 1) => (-1) ^ j.val * a) ∈ F}
  apply hasDensity_of_agree_off (hasDensity_natCast_residues hm R)
    (hasBuckDensityZero_aliquot_orbit_exceptions hm k).hasDensity_zero
  intro n hn
  apply Iff.of_eq
  apply congrArg (· ∈ F)
  funext j
  by_contra hbad
  exact hn ⟨j.val, Nat.le_of_lt_succ j.isLt, hbad⟩

end ErdosSwarm.Erdos955
