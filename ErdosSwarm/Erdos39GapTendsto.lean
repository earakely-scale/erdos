import ErdosSwarm.Erdos329
import Mathlib.Data.Nat.Nth

/-!
# Consecutive gaps in infinite Sidon sets (Erdős Problem 39)

Each positive difference determines its two endpoints. Hence each gap size
occurs at most once, so only finitely many gaps lie below any given bound.
-/

namespace ErdosSwarm.Erdos39

open Filter

/-- The consecutive gaps in the increasing enumeration of an infinite Sidon set tend to infinity. -/
theorem tendsto_nth_gap_atTop_of_isSidon {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite) :
    Tendsto (fun n => Nat.nth (· ∈ A) (n + 1) - Nat.nth (· ∈ A) n) atTop atTop := by
  let a := Nat.nth (· ∈ A)
  have hmono : StrictMono a := Nat.nth_strictMono hi
  have hmem : ∀ n, a n ∈ A := Nat.nth_mem_of_infinite hi
  apply Function.Injective.nat_tendsto_atTop
  intro m n heq
  change a (m + 1) - a m = a (n + 1) - a n at heq
  have hm : a m < a (m + 1) := hmono (Nat.lt_succ_self m)
  have hn : a n < a (n + 1) := hmono (Nat.lt_succ_self n)
  have hsum : a (m + 1) + a n = a (n + 1) + a m := by omega
  rcases hA _ (hmem (m + 1)) _ (hmem (n + 1)) _ (hmem n) _ (hmem m) hsum with h | h
  · exact hmono.injective h.2.symm
  · exact (hm.ne' h.1).elim

end ErdosSwarm.Erdos39
