import ErdosSwarm.Erdos316Divisors
import ErdosSwarm.Erdos316Generalized

/-!
# Sándor's partition counterexamples for Erdős problem 316

For each `n ≥ 2`, Sándor's divisor construction gives a reciprocal sum of
`n - 1/N`. If each of at most `n` parts had sum below one, their total would
be at most `n - n/N`.

The Formal Conjectures statement cites Csaba Sándor, *On a problem of Erdős*
(1997).
-/

namespace ErdosSwarm.Erdos316

/-- Sándor's counterexample to partitioning a sum below `n` into `n` sums below one. -/
theorem generalized : type_of% @_root_.Erdos316.erdos_316.variants.generalized := by
  intro n hn
  obtain ⟨N, hN, A, hA, h0, h1, hdiv, hsum⟩ := exists_divisor_set n (by omega)
  have hNq : (0 : ℚ) < N := by exact_mod_cast hN
  have hnq : (1 : ℚ) < n := by exact_mod_cast (show 1 < n from hn)
  refine ⟨A, hA, h0, h1, ?_, fun P hcard => exists_part_one_le hN h0 hdiv ?_ P hcard⟩
  · rw [hsum]
    exact sub_lt_self _ (one_div_pos.mpr hNq)
  · rw [hsum]
    exact sub_lt_sub_left (div_lt_div_of_pos_right hnq hNq) _

end ErdosSwarm.Erdos316
