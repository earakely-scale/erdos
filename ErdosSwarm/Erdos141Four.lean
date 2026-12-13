import FormalConjectures.ErdosProblems.«141»

/-!
# Four consecutive primes in arithmetic progression

The primes at zero-based indices 53 through 56 are 251, 257, 263, and 269.
Counting the primes below each term certifies its index.
-/

namespace ErdosSwarm.Erdos141Four

open Erdos141

private theorem nth_prime_four (i : ℕ) (hi : i < 4) :
    Nat.nth Nat.Prime (53 + i) = 251 + i * 6 := by
  have h : ∀ j : Fin 4, (251 + (j : ℕ) * 6).Prime ∧
      Nat.count Nat.Prime (251 + (j : ℕ) * 6) = 53 + (j : ℕ) := by
    simp only [Nat.count_eq_card_filter_range]
    decide +kernel
  obtain ⟨hp, hc⟩ := h ⟨i, hi⟩
  exact (congrArg (Nat.nth Nat.Prime) hc.symm).trans (Nat.nth_count hp)

private theorem four_values (f : ℕ → ℕ) :
    {f n | (n : ℕ) (_ : (n : ℕ∞) < ↑(4 : ℕ))} = {f 0, f 1, f 2, f 3} := by
  ext x
  change (∃ n : ℕ, ∃ _ : (n : ℕ∞) < ↑(4 : ℕ), f n = x) ↔ _
  simp only [ENat.natCast_lt_natCast, exists_prop, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    interval_cases n <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

/-- The progression starting at 251 with common difference six uses consecutive primes. -/
theorem four_consecutive :
    ({251, 257, 263, 269} : Set ℕ).IsAPAndPrimeProgressionOfLength 4 := by
  have hcard : ENat.card ({251, 257, 263, 269} : Set ℕ) = 4 := by
    refine Set.encard_eq_four.mpr ⟨251, 257, 263, 269, ?_⟩
    norm_num
  refine ⟨⟨251, 6, hcard, ?_⟩, 53, hcard, ?_⟩
  · exact (four_values (fun n : ℕ => 251 + n • (6 : ℕ))).symm
  · rw [four_values (fun n => Nat.nth Nat.Prime (53 + n))]
    simp (disch := decide) only [nth_prime_four]

/-- There is an arithmetic progression of four consecutive primes. -/
theorem exists_four : ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength 4 :=
  ⟨_, four_consecutive⟩

end ErdosSwarm.Erdos141Four
