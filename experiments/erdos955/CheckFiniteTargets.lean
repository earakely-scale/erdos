import ErdosSwarm

/-! Root-import checks for the finite-target and full-fibre formulations of Erdős #955. -/

namespace CheckFiniteTargets

open Filter Finset ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

private abbrev FiniteTargets : Prop :=
  ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ,
    (B.card : ℝ) ≤ δ * X → (((Ioc 0 X).filter fun n => s n ∈ B).card : ℝ) ≤ η * X

private abbrev FullFibres : Prop :=
  ∀ η > (0 : ℝ), ∃ K : ℕ, ∀ᶠ X : ℕ in atTop, (((Ioc 0 X).filter fun n =>
    K < ((Ioc 0 X).filter fun m => s m = s n).card).card : ℝ) ≤ η * X

example (h : type_of% @_root_.Erdos955.erdos_955) : FiniteTargets :=
  erdos_955_iff_finiteTargetBound.mp h

example (h : FiniteTargets) : type_of% @_root_.Erdos955.erdos_955 :=
  erdos_955_iff_finiteTargetBound.mpr h

example (h : type_of% @_root_.Erdos955.erdos_955) : FullFibres :=
  erdos_955_iff_heavyFiberBound.mp h

example (h : FullFibres) : type_of% @_root_.Erdos955.erdos_955 :=
  erdos_955_iff_heavyFiberBound.mpr h

private def hits (X : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => s n ∈ B

private def heavy (X K : ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => K < aliquotFiberCard X (s n)

example (B : Finset ℕ) (X K : ℕ) :
    hits 0 B = ∅ ∧ hits X ∅ = ∅ ∧ heavy 0 K = ∅ := by simp [hits, heavy]

-- Both 0 and 1 have aliquot sum 0. The inclusive positive input interval contains only 1 here.
example : s 0 = 0 ∧ s 1 = 0 ∧ hits 1 {0} = {1} := by decide +kernel

-- Input 25 joins the fibre of 6 exactly at the endpoint. Output 36 already occurs at input 24.
example : hits 24 {6} = {6} ∧ hits 25 {6} = {6, 25} ∧ hits 25 {36} = {24} := by
  decide +kernel

-- The two inputs of the fibre of 6 drop out exactly at K = 2. The nine inputs of
-- the fibre of 1 still count separately.
example : aliquotFiberCard 25 6 = 2 ∧ aliquotFiberCard 25 1 = 9 ∧
    (heavy 25 0).card = 25 ∧ (heavy 25 1).card = 11 ∧ (heavy 25 2).card = 9 := by
  decide +kernel

#print axioms erdos_955_iff_finiteTargetBound
#print axioms erdos_955_iff_heavyFiberBound

end CheckFiniteTargets
