import ErdosSwarm

/-!
# Check: Erdős #670, `erdos_670.variants.choose_two`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos670/choose-two/CheckChooseTwo.lean`
-/

-- The FC statement, taken verbatim by `type_of%` with a `_root_`-qualified name.
example : type_of% @_root_.Erdos670.erdos_670.variants.choose_two :=
  ErdosSwarm.Results.erdos_670_variants_choose_two

-- The same statement, written out token for token as in FC (lines 93-95 of 670.lean), with
-- `open Erdos670` so that `HasSeparatedDistances` is FC's `Erdos670.HasSeparatedDistances`.
open Erdos670 in
example (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d)))
    (hA : HasSeparatedDistances A) (hn : A.card ≠ 2) :
    (A.card.choose 2 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) :=
  ErdosSwarm.Results.erdos_670_variants_choose_two d A hA hn

-- Instance: four points with separated distances have diameter at least C(4, 2) = 6.
open Erdos670 in
example (d : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : HasSeparatedDistances A)
    (h4 : A.card = 4) : (6 : ℝ) ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) := by
  have h := ErdosSwarm.Results.erdos_670_variants_choose_two d A hA (by omega)
  rw [h4] at h
  norm_num [Nat.choose] at h
  exact h

#print axioms ErdosSwarm.Results.erdos_670_variants_choose_two
