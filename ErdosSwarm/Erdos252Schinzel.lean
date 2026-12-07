import ErdosSwarm.Erdos252K0
import ErdosSwarm.Erdos252K1
import ErdosSwarm.Erdos252K2
import ErdosSwarm.Erdos252Cubic
import ErdosSwarm.Erdos252SchinzelTuples

/-!
# Erdős #252 under Schinzel's hypothesis, for every exponent

The unconditional proofs cover `k = 0, 1, 2`. For `k = 3` the cubic criterion needs prime
pairs `4n + 1`, `8n + 1`, and for `k ≥ 4` the FC `prime_tuples` variant needs prime `k`-tuples.
Both come from one family of linear prime tuples, which Schinzel's hypothesis supplies.

`schinzel_of_tuples` does the case split. It takes the prime-tuple statement for every `k`, and
the FC `prime_tuples` variant, as hypotheses. `schinzel_of_prime_tuples_variant` discharges the
first with `prime_tuples_of_schinzel`, so the FC Schinzel variant follows from the FC
`prime_tuples` variant alone.
-/

namespace ErdosSwarm.Erdos252

/-- If every admissible family of linear forms `a i * n + b i` is simultaneously prime
infinitely often, and the FC `prime_tuples` variant holds, then `∑ σ_k(n)/n!` is irrational for
every `k`. -/
theorem schinzel_of_tuples
    (ht : ∀ {k : ℕ} (a : Fin k → ℕ+) (b : Fin k → ℕ),
      (∀ p, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n | ∀ i : Fin k, (a i * n + b i).Prime})
    (hpt : type_of% @_root_.Erdos252.erdos_252.variants.prime_tuples) :
    ∀ k, Irrational (_root_.Erdos252.erdos_252_sum k)
  | 0 => k_eq_zero
  | 1 => k_eq_one
  | 2 => k_eq_two
  | 3 => k_eq_three_of_prime_tuples fun a b hab => ht a b hab
  | k + 4 => hpt (by omega) fun a b hab => ht a b hab

/-- The FC `prime_tuples` variant implies the FC `schinzel` variant. -/
theorem schinzel_of_prime_tuples_variant
    (hpt : type_of% @_root_.Erdos252.erdos_252.variants.prime_tuples) :
    type_of% @_root_.Erdos252.erdos_252.variants.schinzel := fun hs =>
  schinzel_of_tuples (fun a b hab => prime_tuples_of_schinzel hs a b hab) hpt

end ErdosSwarm.Erdos252
