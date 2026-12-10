import ErdosSwarm.Erdos28DigitBases

/-!
# A radix-28 digit basis at cyclic cap five for Erdős Problem 28

`digits28 = {0, 1, 2, 4, 5, 8, 10, 17, 22}` satisfies `GoodDigits 28 5`: every `r < 28` is an
ordinary sum of two digits, and each residue modulo `28` holds at most `5` ordered digit pairs.
The digit-block lift `feasible_digitBlock` then gives `Feasible 0 (5 ^ k) (28 ^ k - 1)` for
every `k`. The kernel checks the digit table by `decide +kernel`; no search is evaluated.

The offline classification in `experiments/erdos28/cap_five_moduli/` (`classify.py`, claims
listed in `NOTE.md` there) finds that a radix `q > 0` has a cap-five digit basis exactly for
`q ∈ {1, …, 23, 25, 27, 28}`, and that `digits28` is the only one at `q = 28`. That
classification is computed; this module does not prove it.

The restriction step used there for large radices is proved here in general:
a digit basis of radix `q` and cap `C` is itself the ordinary window `Feasible 0 C (q - 1)`
(`feasible_pred_of_goodDigits`), so any infeasible window `[0, N]` at cap `C` bounds `q ≤ N`
(`le_of_goodDigits_of_not_feasible`). With the cap-five cutoff `¬ Feasible 0 5 70` this gives
`q ≤ 70`.
-/

namespace ErdosSwarm.Erdos28Windows

open Finset

/-- The radix-`28` digit set, with cyclic cap `5`. -/
def digits28 : Finset ℕ := {0, 1, 2, 4, 5, 8, 10, 17, 22}

theorem digits28_subset : digits28 ⊆ range 28 := by decide +kernel

/-- Every `r < 28` is an ordinary sum of two radix-`28` digits. -/
theorem digits28_cover : ∀ r < 28, ∃ d ∈ digits28, ∃ e ∈ digits28, d + e = r := by
  decide +kernel

/-- Each residue modulo `28` has at most `5` ordered pairs of radix-`28` digits. -/
theorem digits28_cap : ∀ r < 28, (digitResiduePairs 28 digits28 r).card ≤ 5 := by
  decide +kernel

/-- `digits28` is a cap-five digit basis of radix `28`. -/
theorem goodDigits_twentyeight_five : GoodDigits 28 5 digits28 :=
  ⟨digits28_subset, digits28_cover, digits28_cap⟩

/-- Windows of length `28^k` at cap `5^k`. -/
theorem feasible_twentyeight (k : ℕ) : Feasible 0 (5 ^ k) (28 ^ k - 1) :=
  feasible_digitBlock (by norm_num) digits28_subset digits28_cover digits28_cap k

/-- A digit basis of radix `q` and cap `C` is the ordinary window `[0, q - 1]` at cap `C`. -/
theorem feasible_pred_of_goodDigits {q C : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (h : GoodDigits q C D) : Feasible 0 C (q - 1) := by
  obtain ⟨hD, hcover, hcap⟩ := h
  simpa using feasible_digitBlock hq hD hcover hcap 1

/-- An infeasible ordinary window `[0, N]` at cap `C` bounds the radix of every cap-`C` digit
basis by `N`. -/
theorem le_of_goodDigits_of_not_feasible {q C N : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (h : GoodDigits q C D) (hN : ¬ Feasible 0 C N) : q ≤ N := by
  by_contra hlt
  exact hN ((feasible_pred_of_goodDigits hq h).of_le (by omega))

end ErdosSwarm.Erdos28Windows
