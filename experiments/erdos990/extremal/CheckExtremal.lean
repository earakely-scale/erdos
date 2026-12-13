import ErdosSwarm

/-!
# Check: Erdős #990, Descartes-extremal sparse polynomials

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos990/extremal/CheckExtremal.lean`
-/

open Polynomial

namespace ErdosSwarm.Erdos990

-- Divided differences: `∑ w_i p(v_i) = p.coeff (#s - 1)` for distinct nodes and `deg p < #s`.
example {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → F}
    (hvs : Set.InjOn v s) {p : F[X]} (hp : p.degree < s.card) :
    ∑ i ∈ s, Lagrange.nodalWeight s v i * p.eval (v i) = p.coeff (s.card - 1) :=
  sum_nodalWeight_mul_eval hvs hp

-- The exact multiplicity and the support, for any nonempty exponent set and any `t ≠ 0`.
example {F : Type*} [Field F] [CharZero F] {s : Finset ℕ} (hs : s.Nonempty) {t : F}
    (ht : t ≠ 0) :
    (extremal s t).rootMultiplicity t = s.card - 1 ∧ (extremal s t).support = s :=
  ⟨rootMultiplicity_extremal hs ht, support_extremal s ht⟩

-- The coefficients are the nodal weights `∏_{j ∈ s, j ≠ i} (i - j)⁻¹`, scaled by `t⁻ⁱ`.
example {F : Type*} [Field F] (s : Finset ℕ) (t : F) (m : ℕ) :
    (extremal s t).coeff m =
      if m ∈ s then (∏ j ∈ s.erase m, ((m : F) - j)⁻¹) * t⁻¹ ^ m else 0 :=
  coeff_extremal s t m

-- A worked instance: `s = {0, 1, 2}`, `t = 1` gives `(X - 1)² / 2`.
example : extremal ({0, 1, 2} : Finset ℕ) (1 : ℚ) = C (1 / 2) * (X - 1) ^ 2 := by
  ext m
  rw [coeff_extremal]
  rcases m with _ | _ | _ | m
  · simp [wt, Lagrange.nodalWeight, sub_sq]
  · simp [wt, Lagrange.nodalWeight, sub_sq, coeff_X, coeff_one,
      show ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} by decide]
    norm_num
  · simp [wt, Lagrange.nodalWeight, sub_sq, coeff_X, coeff_one,
      show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide]
    norm_num
  · simp [sub_sq, coeff_X, coeff_one]

example : (extremal ({0, 1, 2} : Finset ℕ) (1 : ℚ)).rootMultiplicity 1 = 2 :=
  rootMultiplicity_extremal (by simp) one_ne_zero

-- FC's main statement reduces to the counterexample variant.
example : type_of% @_root_.Erdos990.erdos_990.variants.counterexample →
    type_of% @_root_.Erdos990.erdos_990 :=
  erdos_990_of_counterexample

-- The same, with FC's statements written out.
example (h : ∀ n : ℕ, 1 ≤ n → ∃ f : ℂ[X], f.coeff 0 ≠ 0 ∧ f.support.card = n ∧
      _root_.Erdos990.M f < 3 ∧ ∃ x : ℝ, 0 < x ∧ f.rootMultiplicity (x : ℂ) = n - 1) :
    ¬ ∃ C : ℝ, ∀ f : ℂ[X], f.coeff 0 ≠ 0 → ∀ α β : ℝ, 0 ≤ α → α ≤ β → β ≤ 2 * Real.pi →
      |(_root_.Erdos990.rootArgCount f (Set.Icc α β) : ℝ) -
          (β - α) / (2 * Real.pi) * (f.natDegree : ℝ)| ≤
        C * Real.sqrt ((f.support.card : ℝ) * Real.log (_root_.Erdos990.M f)) :=
  erdos_990_of_counterexample h

/--
info: 'ErdosSwarm.Erdos990.sum_nodalWeight_mul_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.sum_nodalWeight_mul_eval

/--
info: 'ErdosSwarm.Erdos990.rootMultiplicity_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.rootMultiplicity_extremal

/--
info: 'ErdosSwarm.Erdos990.support_extremal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.support_extremal

/--
info: 'ErdosSwarm.Erdos990.erdos_990_of_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Erdos990.erdos_990_of_counterexample

end ErdosSwarm.Erdos990
