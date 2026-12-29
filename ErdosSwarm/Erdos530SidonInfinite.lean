import ErdosSwarm.Erdos198

/-!
# Erdős #530 — Every infinite set of naturals contains an infinite Sidon set

Choose positive elements `a₀, a₁, …` of `S` one after another with `2 * aₙ < aₙ₊₁`. The sequence
is strictly increasing, so its range is infinite, and `Erdos198.isSidon_of_two_mul_le` shows that
the range is a Sidon set.
-/

namespace ErdosSwarm

theorem exists_infinite_isSidon_subset {S : Set ℕ} (hS : S.Infinite) :
    ∃ A ⊆ S, A.Infinite ∧ IsSidon A := by
  choose f hfS hf using hS.exists_gt
  let a : ℕ → ℕ := fun n => Nat.rec (f 0) (fun _ x => f (2 * x)) n
  have hsucc (n : ℕ) : 2 * a n < a (n + 1) := hf (2 * a n)
  have hpos (n : ℕ) : 0 < a n := by
    cases n with
    | zero => exact hf 0
    | succ n => exact (Nat.zero_le _).trans_lt (hsucc n)
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun n => by have := hsucc n; omega
  refine ⟨Set.range a, ?_, Set.infinite_range_of_injective hmono.injective,
    Erdos198.isSidon_of_two_mul_le ?_ ?_⟩
  · rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hfS 0
    | succ n => exact hfS (2 * a n)
  · rintro _ ⟨n, rfl⟩
    exact hpos n
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hlt
    exact (hsucc m).le.trans (hmono.monotone (hmono.lt_iff_lt.mp hlt))

end ErdosSwarm
