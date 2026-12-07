import Mathlib

/-!
# Erdős #670: separated reals

The counting core of the textbook statement `Erdos670.erdos_670.variants.choose_two` in Formal
Conjectures (`FormalConjectures/ErdosProblems/670.lean`): if the `C(n, 2)` distances of a point set
are all at least `1` and pairwise at least `1` apart, the largest one is at least `C(n, 2)`.

Here, in its one-dimensional form: a nonempty finset of reals, each at least `1` and pairwise at
least `1` apart, has its maximum at least its cardinality.

Proof: strong induction on the finset. Remove the maximum `M`. If the rest `T` is empty, `S = {M}`
and `1 ≤ M`. Otherwise `T.max'` lies in `S`, differs from `M` and is below it, so the gap
`M - T.max'` is at least `1`, and the induction hypothesis for `T` gives
`#S = #T + 1 ≤ T.max' + 1 ≤ M`.
-/

namespace ErdosSwarm.Erdos670

/-- A nonempty finset of reals, each at least `1` and pairwise at least `1` apart, has its
maximum at least its cardinality. -/
theorem card_le_max'_of_separated (S : Finset ℝ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) : (S.card : ℝ) ≤ S.max' hS := by
  induction S using Finset.strongInduction with
  | H S ih =>
    set M := S.max' hS with hM
    have hMS : M ∈ S := S.max'_mem hS
    set T := S.erase M with hT
    have hcard : T.card + 1 = S.card := Finset.card_erase_add_one hMS
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · have hS1 : S.card = 1 := by rw [← hcard, hTe, Finset.card_empty]
      rw [hS1, Nat.cast_one]
      exact h1 M hMS
    · have hTS : T ⊂ S := Finset.erase_ssubset hMS
      have hTsub : T ⊆ S := Finset.erase_subset M S
      have ihT := ih T hTS hTne (fun x hx => h1 x (hTsub hx))
        (fun x hx y hy hxy => hsep x (hTsub hx) y (hTsub hy) hxy)
      set m := T.max' hTne with hm
      have hmT : m ∈ T := T.max'_mem hTne
      have hmS : m ∈ S := hTsub hmT
      have hmM : m ≠ M := Finset.ne_of_mem_erase hmT
      have hmle : m ≤ M := S.le_max' m hmS
      have hgap : 1 ≤ |M - m| := hsep M hMS m hmS (Ne.symm hmM)
      rw [abs_of_nonneg (sub_nonneg.mpr hmle)] at hgap
      have hc : (S.card : ℝ) = (T.card : ℝ) + 1 := by exact_mod_cast hcard.symm
      rw [hc]
      linarith

end ErdosSwarm.Erdos670
