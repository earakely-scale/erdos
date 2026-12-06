import ErdosSwarm

/-! Root-import checks for polynomial equations on finite aliquot orbits. -/

namespace CheckOrbitPolynomials

open ErdosSwarm.Erdos955 MvPolynomial
open _root_.Erdos955 (s)

example {k m : ℕ} (hm : 0 < m) (F : MvPolynomial (Fin (k + 1)) ℤ) :
    {n : ℕ | ((eval (fun i : Fin (k + 1) => (s^[i.val] n : ℤ)) F : ℤ) : ZMod m) = 0}.HasDensity
      (({a : ZMod m | Polynomial.aeval a (alternatingOrbitPolynomial k F) = 0}.ncard : ℝ) / m) :=
  hasDensity_aliquotOrbitEval_mod_eq_zero hm F

example {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℤ) (hF : alternatingOrbitPolynomial k F ≠ 0) :
    HasBuckDensityZero {n : ℕ | eval (fun i : Fin (k + 1) => (s^[i.val] n : ℤ)) F = 0} :=
  hasBuckDensityZero_aliquotOrbitEval_eq_zero F hF

private noncomputable def mixed : MvPolynomial (Fin 2) ℤ := X 0 * X 1 - 7

private theorem mixed_line :
    alternatingOrbitPolynomial 1 mixed = -(Polynomial.X ^ 2) - 7 := by
  simp [mixed, alternatingOrbitPolynomial, pow_two]

private theorem mixed_value (n : ℕ) :
    aliquotOrbitEval 1 n mixed = (n : ℤ) * (s n : ℤ) - 7 := by
  simp [mixed, aliquotOrbitEval]

-- The quadratic specialization vanishes on four of the eight residue classes.
example : {n : ℕ | ((n : ZMod 8) * (s n : ZMod 8) - 7) = 0}.HasDensity (1 / 2) := by
  let roots : Finset (ZMod 8) := {1, 3, 5, 7}
  have hr : {a : ZMod 8 | Polynomial.aeval a (alternatingOrbitPolynomial 1 mixed) = 0} =
      (roots : Set (ZMod 8)) := by
    ext a
    simp only [mixed_line, Set.mem_ofPred_eq, map_sub, map_neg, map_pow, Polynomial.aeval_X,
      map_ofNat, Finset.mem_coe]
    decide +revert
  have hcard : roots.card = 4 := by decide
  have hd := hasDensity_aliquotOrbitEval_mod_eq_zero (by decide : 0 < 8) mixed
  rw [hr, Set.ncard_coe_finset, hcard] at hd
  norm_num [mixed_value] at hd ⊢
  exact hd

-- An exact solution at the prime input seven belongs to this Buck-null set.
example : HasBuckDensityZero {n : ℕ | (n : ℤ) * (s n : ℤ) - 7 = 0} := by
  have hq : alternatingOrbitPolynomial 1 mixed ≠ 0 := by
    rw [mixed_line]
    intro h
    have hc := congrArg (Polynomial.eval (0 : ℤ)) h
    norm_num at hc
  simpa only [mixed_value] using hasBuckDensityZero_aliquotOrbitEval_eq_zero mixed hq

example : aliquotOrbitEval 1 7 mixed = 0 := by rw [mixed_value]; decide

-- All three times contribute. The quadratic terms cancel on the alternating line.
private noncomputable def triple : MvPolynomial (Fin 3) ℤ := X 0 * X 2 - X 1 ^ 2 + 1

example : HasBuckDensityZero {n : ℕ | (n : ℤ) * (s^[2] n : ℤ) - (s n : ℤ) ^ 2 + 1 = 0} := by
  have hq : alternatingOrbitPolynomial 2 triple = 1 := by
    simp [triple, alternatingOrbitPolynomial, pow_two]
  simpa [aliquotOrbitEval, triple] using
    hasBuckDensityZero_aliquotOrbitEval_eq_zero triple (hq ▸ one_ne_zero)

example : aliquotOrbitEval 2 3 triple = 0 := by
  simp [aliquotOrbitEval, triple]
  decide

-- The nonzero polynomial X₀ + X₁ restricts to zero on the alternating line.
private noncomputable def cancelling : MvPolynomial (Fin 2) ℤ := X 0 + X 1

private theorem cancelling_line : alternatingOrbitPolynomial 1 cancelling = 0 := by
  simp [cancelling, alternatingOrbitPolynomial]

example {m : ℕ} (hm : 0 < m) :
    {n : ℕ | (aliquotOrbitEval 1 n cancelling : ZMod m) = 0}.HasDensity 1 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  simpa [cancelling_line, hm.ne'] using hasDensity_aliquotOrbitEval_mod_eq_zero hm cancelling

-- At horizon zero a nonzero constant can vanish on every residue modulo eight.
example : HasBuckDensityZero {n : ℕ | aliquotOrbitEval 0 n (C (8 : ℤ)) = 0} := by
  apply hasBuckDensityZero_aliquotOrbitEval_eq_zero
  norm_num [alternatingOrbitPolynomial]

example : {n : ℕ | (aliquotOrbitEval 0 n (C (8 : ℤ)) : ZMod 8) = 0}.HasDensity 1 := by
  have hr : {a : ZMod 8 | Polynomial.aeval a (alternatingOrbitPolynomial 0 (C (8 : ℤ))) = 0} =
      Set.univ := by
    ext a
    change Polynomial.aeval a (alternatingOrbitPolynomial 0 (C (8 : ℤ))) = 0 ↔ True
    rw [iff_true, alternatingOrbitPolynomial, MvPolynomial.eval₂Hom_C, Polynomial.aeval_C]
    decide
  have hd := hasDensity_aliquotOrbitEval_mod_eq_zero (k := 0) (by decide : 0 < 8) (C (8 : ℤ))
  rw [hr] at hd
  simpa using hd

#print axioms periodic_union_density
#print axioms aliquotOrbitEval
#print axioms alternatingOrbitPolynomial
#print axioms hasDensity_aliquotOrbitEval_mod_eq_zero
#print axioms hasBuckDensityZero_aliquotOrbitEval_eq_zero

end CheckOrbitPolynomials
