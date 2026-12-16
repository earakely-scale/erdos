# Erdős #395: the `1 / n` rate is attained

`ErdosSwarm/Erdos395Sharp.lean` proves FC's `Erdos395.erdos_395.variants.sharp`, with `C = 8`.
It is exported as `ErdosSwarm.Results.erdos_395_variants_sharp` via `type_of%`.

## Proof (Lean-checked)

Take `z = 1` on the first `a = ⌊n/2⌋` coordinates and `z = i` on the other `b = n − a`
(`zSharp`). These are FC's witnesses.

1. `sum_zSharp`: the signed sum is `A + B i`, with `A` the sum of the signs in the first block
   and `B` the sum in the second.
2. If `|A + B i| ≤ √2`, then `A² + B² ≤ 2`, so `|A|, |B| ≤ 1` (`abs_le_one_of_sq`). By
   `sum_pm_one` the number of `+1` signs in a block of length `m` is then `⌊m/2⌋` or `⌈m/2⌉`.
3. `card_filter_half_le`: each block allows at most `2 C(m, ⌊m/2⌋)` such sign sets. Sending
   `ε` to its two `+1` sets is injective on sign patterns, so
   `signedSumCount_zSharp_le`: the count is `≤ 4 C(a, ⌊a/2⌋) C(b, ⌊b/2⌋)`.
4. `centralBinom_sq_mul_le`: `C(2k, k)² (2k+1) ≤ 16ᵏ`, by induction on
   `(k+1) C(2k+2, k+1) = 2(2k+1) C(2k, k)` and `(2k+1)(2k+3) ≤ 4(k+1)²`.
   `choose_half_sq_mul_le` derives `C(m, ⌊m/2⌋)² (m+1) ≤ 4ᵐ` for both parities, using
   `C(2k+2, k+1) = 2 C(2k+1, k)` for odd `m`.
5. `sharp`: `n² ≤ 4(a+1)(b+1)`, so `(count · n)² ≤ 64 · 4ⁿ` and `count / 2ⁿ ≤ 8 / n`.

Lean-checked: the statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_395` (the `≫ 1/n` lower bound, He–Juškevičius–Narayanan–Spiro).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos395/CheckSharp.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos395`). It also checks `choose_half_sq_mul_le` and
`signedSumCount_zSharp_le`, and pins the axioms to `[propext, Classical.choice, Quot.sound]`.
