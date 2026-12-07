import ErdosSwarm

/-!
# Check: Erdős #669, `k = 2` (`f₂(n) = F₂(n) = n.choose 2`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos669/k-two/CheckKTwo.lean`
-/

open EuclideanGeometry

-- The Results export against the pinned statement.
example : type_of% @_root_.Erdos669.erdos_669.variants.k_two :=
  ErdosSwarm.Results.erdos_669_variants_k_two

-- The same statement with the binders written out.
example (n : ℕ) :
    Erdos669.maxLinesExactly 2 n = n.choose 2 ∧ Erdos669.maxLinesAtLeast 2 n = n.choose 2 :=
  ErdosSwarm.Results.erdos_669_variants_k_two n

-- n = 0 and n = 1: no lines.
example : Erdos669.maxLinesExactly 2 0 = 0 ∧ Erdos669.maxLinesAtLeast 2 0 = 0 :=
  ErdosSwarm.Results.erdos_669_variants_k_two 0

example : Erdos669.maxLinesExactly 2 1 = 0 ∧ Erdos669.maxLinesAtLeast 2 1 = 0 :=
  ErdosSwarm.Results.erdos_669_variants_k_two 1

-- n = 4: both maxima equal 6.
example : Erdos669.maxLinesExactly 2 4 = 6 ∧ Erdos669.maxLinesAtLeast 2 4 = 6 :=
  ErdosSwarm.Results.erdos_669_variants_k_two 4

-- The ingredients: the general-position construction and the pair counts.
example (n : ℕ) : ∃ S : Finset ℝ², S.card = n ∧ NonCollinearFor 3 (S : Set ℝ²) :=
  ErdosSwarm.Erdos669.KTwo.exists_finset_nonCollinearFor_three n

example (S : Finset ℝ²) (hS : NonCollinearFor 3 (S : Set ℝ²)) :
    (linesWithPointsFor 2 (S : Set ℝ²)).ncard = S.card.choose 2 :=
  ErdosSwarm.Erdos669.KTwo.ncard_linesWithPointsFor_two hS

example (S : Finset ℝ²) :
    (Erdos669.linesWithAtLeastPointsFor 2 (S : Set ℝ²)).ncard ≤ S.card.choose 2 :=
  ErdosSwarm.Erdos669.KTwo.ncard_linesWithAtLeastPointsFor_two_le S

#print axioms ErdosSwarm.Results.erdos_669_variants_k_two
#print axioms ErdosSwarm.Erdos669.KTwo.exists_finset_nonCollinearFor_three
#print axioms ErdosSwarm.Erdos669.KTwo.ncard_linesWithPointsFor_two
