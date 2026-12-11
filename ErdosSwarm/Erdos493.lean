import FormalConjectures.ErdosProblems.«493»

/-!
# Erdős Problem 493: `k = 2` works (Seamans)

Every integer `n ≥ 0` is `∏ aᵢ − ∑ aᵢ` for the two integers `a = (2, n + 2)`, both `≥ 2`:
`2 (n + 2) − (2 + (n + 2)) = n`. So `erdos_493` holds with `k = 2` and `N = 0`.

* `pair_spec`: the identity `2 (n + 2) − (2 + (n + 2)) = n` for `a = ![2, n + 2]`.
* `erdos_493`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos493

/-- The witness `(2, n + 2)`. -/
def pair (n : ℤ) : Fin 2 → ℤ := ![2, n + 2]

/-- Both entries of `pair n` are at least `2` when `0 ≤ n`. -/
theorem pair_ge_two {n : ℤ} (hn : 0 ≤ n) (i : Fin 2) : 2 ≤ pair n i := by
  fin_cases i
  · simp [pair]
  · simpa [pair] using hn

/-- `∏ − ∑` of `pair n` is `n`, for every integer `n`. -/
theorem pair_spec (n : ℤ) : (∏ i : Fin 2, pair n i) - (∑ i : Fin 2, pair n i) = n := by
  simp [pair, Fin.prod_univ_two, Fin.sum_univ_two]
  ring

/-- **Erdős #493.** With `k = 2` and `N = 0`, every `n ≥ N` is `∏ aᵢ − ∑ aᵢ` with all `aᵢ ≥ 2`. -/
theorem erdos_493 : type_of% @_root_.Erdos493.erdos_493 :=
  ⟨2, 0, fun n hn => ⟨pair n, pair_ge_two hn, pair_spec n⟩⟩

end ErdosSwarm.Erdos493
