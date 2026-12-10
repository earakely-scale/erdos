import ErdosSwarm.Erdos28FiniteObstruction
import ErdosSwarm.Erdos28Windows

/-!
# The finite obstruction criterion for Erdős #28 through the verified search

`Erdos28Windows.Feasible` and `Erdos28.FeasibleWindow` differ only in the order of the
hypotheses `H ≤ n` and `n ≤ N`. Since `Erdos28Windows.search_iff` proves the Boolean search
correct, the exact Formal Conjectures statement of Erdős #28 holds iff, for every start `H`
and cap `B`, the search returns `false` on some window `[H, N]`. The same holds for each fixed
cap, where the condition is equivalent to the representation limsup of every cofinite additive
basis exceeding `B`. The window predicate is also decidable by the search.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter
open scoped Pointwise

/-- The two finite-window predicates agree: only the order of `H ≤ n` and `n ≤ N` differs. -/
theorem feasible_iff_feasibleWindow (H B N : ℕ) :
    Erdos28Windows.Feasible H B N ↔ FeasibleWindow H B N :=
  ⟨fun ⟨S, hS, h⟩ => ⟨S, hS, fun n hn hH => h n hH hn⟩,
    fun ⟨S, hS, h⟩ => ⟨S, hS, fun n hH hn => h n hn hH⟩⟩

/-- The search decides `FeasibleWindow`. -/
theorem search_iff_feasibleWindow (H B N : ℕ) :
    Erdos28Windows.search H B N = true ↔ FeasibleWindow H B N :=
  (Erdos28Windows.search_iff H B N).trans (feasible_iff_feasibleWindow H B N)

/-- The search returns `false` exactly on the infeasible windows. -/
theorem search_eq_false_iff (H B N : ℕ) :
    Erdos28Windows.search H B N = false ↔ ¬ FeasibleWindow H B N := by
  rw [← search_iff_feasibleWindow, Bool.not_eq_true]

/-- `FeasibleWindow` is decidable by the verified search. -/
instance (H B N : ℕ) : Decidable (FeasibleWindow H B N) :=
  decidable_of_iff _ (search_iff_feasibleWindow H B N)

/-- The exact Formal Conjectures statement of Erdős #28 holds iff the verified search fails on
some window above every start, for every cap. The right side is the open part. -/
theorem erdos_28_iff_search :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ H B : ℕ, ∃ N ≥ H, Erdos28Windows.search H B N = false := by
  simp only [search_eq_false_iff]
  exact erdos_28_iff_finite_obstructions

/-- For a fixed cap `B`, the search fails on some window above every start iff every cofinite
additive basis has representation limsup greater than `B`. -/
theorem search_obstructions_iff_lt_limsup (B : ℕ) :
    (∀ H, ∃ N ≥ H, Erdos28Windows.search H B N = false) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (B : ℕ∞) < limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop := by
  simp only [search_eq_false_iff]
  exact finite_obstructions_iff_lt_limsup B

/-- The kernel-certified cap-four cutoff from `H = 0`, in terms of `FeasibleWindow`. -/
theorem feasibleWindow_zero_four_iff (N : ℕ) : FeasibleWindow 0 4 N ↔ N < 56 :=
  (feasible_iff_feasibleWindow 0 4 N).symm.trans (Erdos28Windows.feasible_zero_four_iff N)

end ErdosSwarm.Erdos28
