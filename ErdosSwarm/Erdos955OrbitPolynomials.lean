import ErdosSwarm.Erdos955AliquotItineraries
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots

/-!
# Polynomial equations along finite aliquot orbits

For a polynomial in the first `k + 1` orbit values, substitution of `(-1)^i T`
for the variable at time `i` gives a univariate polynomial. Its roots modulo
any positive integer give the density of solutions to the corresponding orbit
congruence. A nonzero specialization has only boundedly many roots modulo
every sufficiently large prime, giving periodic covers of arbitrarily small
density for the exact integer solutions.
-/

namespace ErdosSwarm.Erdos955

open _root_.Erdos955 (s)

/-- Evaluate an integer polynomial at the orbit from time zero through time `k`. -/
noncomputable def aliquotOrbitEval (k n : ℕ) : MvPolynomial (Fin (k + 1)) ℤ →+* ℤ :=
  MvPolynomial.eval fun i => (s^[i.val] n : ℤ)

/-- Restrict an orbit polynomial to the line with coordinates `T, -T, T, …`. -/
noncomputable def alternatingOrbitPolynomial (k : ℕ) :
    MvPolynomial (Fin (k + 1)) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C fun i => (-1 : Polynomial ℤ) ^ i.val * Polynomial.X

private theorem orbitEval_mod_eq {k m n : ℕ} (F : MvPolynomial (Fin (k + 1)) ℤ)
    (hn : ¬ ∃ j ≤ k, (s^[j] n : ZMod m) ≠ (-1) ^ j * (n : ZMod m)) :
    (aliquotOrbitEval k n F : ZMod m) =
      Polynomial.aeval (n : ZMod m) (alternatingOrbitPolynomial k F) := by
  apply RingHom.congr_fun (f := (Int.castRingHom (ZMod m)).comp (aliquotOrbitEval k n))
    (g := (Polynomial.aeval (n : ZMod m)).toRingHom.comp (alternatingOrbitPolynomial k))
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [aliquotOrbitEval, alternatingOrbitPolynomial]
  · intro i
    have hi : (s^[i.val] n : ZMod m) = (-1) ^ i.val * (n : ZMod m) := by
      by_contra h
      exact hn ⟨i.val, Nat.le_of_lt_succ i.isLt, h⟩
    simpa [aliquotOrbitEval, alternatingOrbitPolynomial] using hi

/-- The natural density of an orbit congruence is the fraction of residues
at which the alternating specialization vanishes, for every positive modulus. -/
theorem hasDensity_aliquotOrbitEval_mod_eq_zero {k m : ℕ} (hm : 0 < m)
    (F : MvPolynomial (Fin (k + 1)) ℤ) :
    {n : ℕ | (aliquotOrbitEval k n F : ZMod m) = 0}.HasDensity
      (({a : ZMod m | Polynomial.aeval a (alternatingOrbitPolynomial k F) = 0}.ncard : ℝ) / m) := by
  apply hasDensity_of_agree_off (hasDensity_natCast_residues hm _)
    (hasBuckDensityZero_aliquot_orbit_exceptions hm k).hasDensity_zero
  intro n hn
  exact (orbitEval_mod_eq F hn).congr_left

private theorem exists_prime_root_fraction_lt {q : Polynomial ℤ} (hq : q ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, p.Prime ∧ (({a : ZMod p | Polynomial.aeval a q = 0}.ncard : ℝ) / p) < ε := by
  obtain ⟨B, hB⟩ := exists_nat_gt ((q.natDegree : ℝ) / ε)
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max B (q.leadingCoeff.natAbs + 1))
  let _ : Fact p.Prime := ⟨hp⟩
  have hcoeff : q.leadingCoeff.natAbs < p :=
    Nat.lt_of_succ_le ((le_max_right ..).trans hbound)
  have hmap : q.map (algebraMap ℤ (ZMod p)) ≠ 0 := by
    intro hz
    have hc : (q.leadingCoeff : ZMod p) = 0 := by
      simpa using congrArg (fun g : Polynomial (ZMod p) => g.coeff q.natDegree) hz
    exact (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq))
      hcoeff) (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc))
  have hroots : {a : ZMod p | Polynomial.aeval a q = 0} = q.rootSet (ZMod p) := by
    ext a
    exact (Polynomial.mem_rootSet'.trans (and_iff_right hmap)).symm
  have hBp : (B : ℝ) ≤ p := by exact_mod_cast (le_max_left ..).trans hbound
  refine ⟨p, hp, ?_⟩
  rw [hroots, div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
  calc
    _ ≤ (q.natDegree : ℝ) := by exact_mod_cast q.ncard_rootSet_le (ZMod p)
    _ < ε * p := by simpa only [mul_comm] using (div_lt_iff₀ hε).mp (hB.trans_le hBp)

/-- If the restriction to the alternating line is a nonzero polynomial, the
starts whose orbit solves the integer equation have upper Buck density zero. -/
theorem hasBuckDensityZero_aliquotOrbitEval_eq_zero {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℤ)
    (hF : alternatingOrbitPolynomial k F ≠ 0) :
    HasBuckDensityZero {n : ℕ | aliquotOrbitEval k n F = 0} := by
  intro ε hε
  obtain ⟨p, hp, hfrac⟩ := exists_prime_root_fraction_lt hF (half_pos hε)
  let R := {a : ZMod p | Polynomial.aeval a (alternatingOrbitPolynomial k F) = 0}
  have hperiod : Function.Periodic (fun n : ℕ => (n : ZMod p) ∈ R) p := fun n => by simp
  obtain ⟨m, P, b, hm, hP, hcover, hb, hsmall⟩ :=
    hasBuckDensityZero_aliquot_orbit_exceptions hp.pos k (ε / 2) (half_pos hε)
  obtain ⟨d, hper, hd, hadd⟩ := periodic_union_density hp.pos hm hperiod hP
    (hasDensity_natCast_residues hp.pos R) hb
  refine ⟨p * m, _, d, Nat.mul_pos hp.pos hm, hper, ?_, hd,
    hadd.trans_lt ((add_lt_add hfrac hsmall).trans_eq (add_halves ε))⟩
  intro n hn
  by_cases he : ∃ j ≤ k, (s^[j] n : ZMod p) ≠ (-1) ^ j * (n : ZMod p)
  · exact Or.inr (hcover he)
  · apply Or.inl
    change Polynomial.aeval (n : ZMod p) (alternatingOrbitPolynomial k F) = 0
    rw [← orbitEval_mod_eq F he, show aliquotOrbitEval k n F = 0 from hn, Int.cast_zero]

end ErdosSwarm.Erdos955
