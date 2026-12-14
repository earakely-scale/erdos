# Erdős #647 for small n

Formal Conjectures `Erdos647.erdos_647` (research open) asks whether some `n > 24` has

    max_{m < n} (m + τ(m)) ≤ n + 2,

stated as `∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2`. (FC's `erdos_647.variants.twenty_four`
records that `n = 24` works.)

## Lean-checked

`ErdosSwarm/Erdos647Small.lean` (imports only FC 647) proves

    erdos_647_le_100000 : ¬ ∃ n > 24, n ≤ 100000 ∧ ⨆ m : Fin n, (m : ℕ) + σ 0 m ≤ n + 2

So no witness exists with `24 < n ≤ 10⁵`. The axioms are `propext`, `Classical.choice` and
`Quot.sound`. There is no `native_decide`.

How it works:
- `dl P m` is a lower bound for `τ(m) = σ 0 m` (`dl_le`, proved for any list of primes). It takes
  the exact exponent of each prime `p ≤ 23` (checking `p ^ v ∣ m` and `p ∤ m / p ^ v`, else it
  returns `0`), and a leftover cofactor `> 1` counts as `2`. The proof uses multiplicativity of
  `σ 0` and `σ 0 (p ^ v) = v + 1`.
- `scan lo f n0 0` walks `n = n0, …, n0 + f − 1`, keeps a running maximum of `m + dl P m` over
  `m < n`, and checks `n + 3 ≤` that maximum once `n ≥ lo` (`exists_of_scan`). Four chunks cover
  `25 … 100000`, each proved by `decide +kernel` (about 3 min in total). The chunks start 250
  below `lo` with an empty maximum; the maximising `m` is at most 105 below `n` here.
- `witness` gives, for each `25 ≤ k ≤ 10⁵`, some `m < k` with `k + 3 ≤ m + τ(m)`. The `⨆` over
  `Fin n` is then `≥ m + τ(m)` by `le_ciSup` (the range is finite, hence bounded).

Fixture: `experiments/erdos647/small/CheckSmall.lean` restates the FC body token for token
(`rfl` against `type_of%`), applies the theorem, evaluates `dl` on a few values, shows that
`m = 24` rules out `n = 25`, and pins the axioms.

## Computation only

- `python3 -I experiments/erdos647/small/check.py ErdosSwarm/Erdos647Small.lean` (stdlib) re-runs
  the chunks with the module's own `vp`/`dl` semantics and checks their coverage of `25 … N`
  and the `witness` case split. It also checks, with `τ` from an independent sieve, that no
  `24 < n ≤ 10⁵` is a witness, that `dl P m ≤ τ(m)` for `m ≤ 10⁵`, and that `n = 24` gives
  exactly `26`. It prints `ALL PASS`. Checks set flags (no `assert`), so `-O` checks the same.
- With a second argument it repeats the sieve check further. `scan_1e7.log` is that run with
  `10⁷`: no `n` with `24 < n ≤ 10⁷` is a witness. This is **computation only**, not Lean-checked.

## Not covered

`n > 10⁵` is not covered by the Lean proof (and `n > 10⁷` not by the computation). The variants
`erdos_647.variants.lim` and `erdos_647.variants.infinite` are not addressed.
