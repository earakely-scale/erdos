# Erdős #186: Bosznay's lower bound `N^{1/4} ≪ F(N)` for non-averaging sets

`ErdosSwarm/Erdos186Bosznay.lean` proves FC's `Erdos186.erdos_186.variants.bosznay`: there is
`c > 0` with `c · N^{1/4} ≤ F(N)` for all large `N`. Here `F N` is FC's largest size of a
non-averaging subset of `{1, …, N}` (no element is the mean of two or more other elements). The
proof gives `c = 1/3` for every `N ≥ 3`. It is exported as
`ErdosSwarm.Results.erdos_186_variants_bosznay` via `type_of%`.

## Proof (Lean-checked)

1. `sum_seq_ne`: let `B = m³ + 1` and `a_i = i² + B·i` (`seq`). Suppose `T ⊆ [1, m]` is nonempty,
   `i ∈ [1, m]`, `i ∉ T` and `∑_{t∈T} a_t = |T|·a_i`. Put `D = ∑_{t∈T} (t - i)` and
   `E = ∑_{t∈T} (t² - i²)`, in `ℤ`. Then `E + B·D = 0`. Each term of `E` has absolute value at
   most `m²` and `|T| ≤ m`, so `|E| ≤ m³ < B`. Hence `D = 0` and `E = 0`, so
   `∑_{t∈T} (t - i)² = E - 2i·D = 0`. Every `t ∈ T` then equals `i`, a contradiction.
2. `bosznaySet_card`, `bosznaySet_nonAveraging`: `seq B` is strictly increasing, so
   `bosznaySet m = {a_i : 1 ≤ i ≤ m}` has `m` elements, and by step 1 it is non-averaging.
3. `bosznaySet_subset`, `le_F`: every `a_i ≤ m² + m⁴ + m ≤ 3m⁴`, so `F(N) ≥ m` when `3m⁴ ≤ N`
   (FC's `card_le_F`).
4. `quarter_le_F`: take `m = ⌊√⌊√⌊N/3⌋⌋⌋`. Then `3m⁴ ≤ N` and `N ≤ 81m⁴ = (3m)⁴`, so
   `N^{1/4} ≤ 3m ≤ 3·F(N)` for `N ≥ 3`.

Lean-checked: the FC statement above, with no extra hypotheses. Out of scope: FC's main
`erdos_186` (`log F(N) / log N → 1/4`), `variants.pham_zakharov` (the matching upper bound
`N^{1/4 + o(1)}`) and `variants.erdos_sarkozy` (`F(N) ≪ (N log N)^{1/2}`).

## Check

```
lake env lean -DwarningAsError=true experiments/erdos186/CheckBosznay.lean
```

The output is empty. The fixture checks the export against `type_of%` and against FC's text
token for token (namespace `Erdos186`, `open Filter Topology`). It replays `quarter_le_F`
(`c = 1/3` from `N = 3`), `le_F`, the size and non-averaging of `bosznaySet m`, checks
`bosznaySet 3 = {29, 60, 93}` and its non-averaging with FC's decidable definition, and pins the
axioms to `[propext, Classical.choice, Quot.sound]`.
