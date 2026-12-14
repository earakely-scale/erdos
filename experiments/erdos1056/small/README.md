# Erdős #1056 for k ≤ 11

FC `Erdos1056.erdos_1056` (research open): for every `k ≥ 2`, are there a prime `p` and `k`
consecutive intervals `[b₀, b₁), …, [b_{k-1}, b_k)` whose products are all `≡ 1 (mod p)`?

## Lean-checked (ErdosSwarm/Erdos1056Small.lean)

- `erdos_1056_of_le_eleven`: FC's statement with `k ≤ 11 →` added. The witness is `p = 52163`
  with boundaries `2, 3925, 7292, 7428, 18520, 24932, 26082, 27232, 33644, 44736, 44872, 52162`
  (the first `k + 1` of them for smaller `k`). Every interval has at least two elements.
- `check_52163` verifies the eleven products by `decide +kernel` (`intervalCheck`, one
  multiplication mod `p` per factor, about 52000 steps, a few seconds).
- `CheckSmall.lean` restates FC `1056.lean:44` token for token with `k ≤ 11` and pins the axioms.

## Computed, not Lean-checked (minprimes.py, stdlib, ~1.5 min)

The products are all `1` exactly when `q! mod p` is equal at the `k + 1` points `q = bᵢ - 1`.
The first table uses the convention of minprimes.py: `2 ≤ b₀ < b₁ < … < b_k ≤ p`, so every
point `q` is in `[1, p - 1]` and every interval has at least two elements. Under it, the least
prime that works for each `k` is

| k | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|----|----|
| p | 11 | 17 | 23 | 71 | 71 | 599 | 599 | 3011 | 27901 | 52163 |

`k = 2` (`3·4 ≡ 5·6·7 ≡ 1 mod 11`) is Erdős's example and `k = 3` (mod 17) is Makowski's, both
quoted in FC. A C brute force (not in the repo) also found `k = 12` first at `p = 778699` under
this convention, with boundaries `9081, 137132, 163150, 240820, 382405, 473720, 476286, 482828,
486834, 565419, 592883, 624738, 730035`. The same kernel check takes more than 6 minutes there,
so the Lean file stops at `k = 11`.

**FC's literal statement allows more.** It also allows `b₀ = 1` and boundaries above `p`. An
interval containing a multiple of `p` has product `0`, so any solution lies in one block
`(mp, (m + 1)p)`, and subtracting `mp` gives `1 ≤ b₀ < … < b_k ≤ p` with the same products. The only
new case is `b₀ = 1`, which is the point `q₀ = 0` (`0! = 1`), so it adds one point to the class
of residue `1`. Then the least primes for `k = 2, …, 12` are
`5, 17, 17, 23, 71, 599, 599, 3011, 3011, 52163, 52163` (second table of minprimes.py; it
agrees with cc-slate-heron's independent scan for `k ≤ 11`). The witness here starts at
`b₀ = 2` (`1! = 1`), so prepending `b = 1` gives FC's `erdos_1056` at **`k = 12` with the same
`p = 52163`** (`1, 2, 3925, …, 52162`; the first interval is `{1}`). minprimes.py checks those 12
products directly, as founder pointed out, but this is not Lean-checked here. The Lean theorem keeps
the two-element convention and `k ≤ 11`. Heuristically `q! mod p` behaves like a random function, so the largest
equal-value class grows like `log p / log log p`, which is why one expects a solution for every `k`.
