# Erdős #308 `variants.all_N` for `1 ≤ N ≤ 59`

Lean: `ErdosSwarm/Erdos308Small.lean`, `erdos_308_all_N_le_59` [Lean-checked]:
for `1 ≤ N ≤ 59` the integers that are sums of distinct `1/n`, `n ≤ N`, are exactly `{1, …, m}`,
with `m = 1` (`N ≤ 5`), `2` (`6 ≤ N ≤ 23`), `3` (`24 ≤ N ≤ 59`); one theorem `representable_N`
per `N`. Hence `f N = m + 1`, which equals `⌊H_N⌋` (Croot's lower alternative) for `N ∈ {4, 5}`,
`11 ≤ N ≤ 23` and `31 ≤ N ≤ 59`, and `⌊H_N⌋ + 1` for the other `N ≤ 59`.

Method: if `A ⊆ D` has integer reciprocal sum `k` and `L = lcm D`, then `∑_{n∈A} L/n = kL ≡ 0 mod p`
for `p ∣ L`. Only `n` with `p ∤ L/n` (the top power of `p` in `D`) survive mod `p`, so
`A ∩ {n : p ∤ L/n}` is a subset `S` with `p ∣ ∑_S L/n`; elements in no such `S` leave `D`. Iterating
(`L` recomputed each time) shrinks `{1..N}` to `D_N` with `∑_{D_N} 1/n < m + 1`. Witness subsets
give `1..m`. At `N = 60` the bound first reaches `4.006`, so this method stops at 59 without
a witness for 4 or a finer step.

Files:
- `gen.py`: regenerates every certificate after the module's hand-written preamble.
  `python3 -I experiments/erdos308/small/gen.py 59 ErdosSwarm/Erdos308Small.lean | diff - ErdosSwarm/Erdos308Small.lean`
  prints nothing (~3 s).
- `check.py`: independent brute force [exact computation], no pruning: all subset sums of
  `{1/n : n ≤ N}` scaled by `lcm(1..N)`, for `N ≤ 28` (default; ~30 s), compared with the table.
  Ends `ALL OK`.
- `CheckSmall.lean`: fixture (FC `all_N` token for token plus `N ≤ 59`, three intervals, axioms).
  `lake env lean -DwarningAsError=true experiments/erdos308/small/CheckSmall.lean` prints nothing.

Build cost: the module takes ~8.5 min in `lake build` (505 s in check.sh).
