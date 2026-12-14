# Erdős #414 for m, n ≤ 10000

FC `erdos_414` (`FormalConjectures/ErdosProblems/414.lean`, line 39) asks, with
`h(n) = n + τ(n)` (`Erdos414.h`, where `τ(n) = n.divisors.card`), whether for all `m, n > 0`
there are `i, j` with `h^[i] m = h^[j] n`. FC tags it `research open`.

## Lean-checked

`ErdosSwarm/Erdos414Small.lean`, theorem `erdos_414_le_10000`: the FC statement with the extra
hypotheses `m ≤ 10000` and `n ≤ 10000`. There is no `native_decide`, and the axioms are
`propext`, `Classical.choice` and `Quot.sound`.

- `reaches_le`: every `n ∈ [1, 10000]` reaches `T = 11118` under iteration of `h`
  (`Reaches n := ∃ i, h^[i] n = 11118`). So the orbits of any two such `m, n` meet at `T`.
  (`T` is the 1093rd iterate of 1; check.py checks this, the Lean proof does not need it.)
- `h_eq`: `h n = hfast n`. `hfast` counts divisors by trial division `d = 1, 2, …` while
  `d * d ≤ n`, counting `d` twice if `d * d < n` and once if `d * d = n` (`tauLoop_eq`). The
  pairing `d ↦ n / d` shows that this is `n.divisors.card` (`card_divisors_eq`).
- `sw` sweeps `v` downward through a chunk `[lo, lo + c)`, keeping an ascending list `G` of
  values known to reach `T`. It adds `v` to `G` when `hfast v ∈ G`, fails if some `v ≤ 10000`
  is not added, and at the end requires the window `W(j)` (the values reaching `T` just above
  the next chunk) to be in `G`. `sw_sound` proves that a `true` sweep gives `Reaches` for all of
  `W(j)` and for all `n ≤ 10000` in the chunk. Values `v ≤ 10000` that are missing from `G`
  make the sweep fail, so no case is skipped.
- `chunk1` … `chunk12`: one `decide +kernel` sweep per 1000-wide chunk, from `[10118, 11118)`
  down to `[1, 118)`. The windows `W1 … W12` are 80 wide (`τ(v) ≤ 72` for `v < T`; soundness
  does not depend on this, since a too-narrow window would only make a sweep fail).

The fixture `CheckSmall.lean` restates the FC body token for token, checks it against
`type_of% Erdos414.erdos_414` by `rfl`, applies the theorem with `m, n ≤ 10000` added, and pins
the axioms. The module takes about 3 min of CPU to build, about 14 s per chunk.

## Computation only (not Lean-checked)

`python3 -I experiments/erdos414/small/check.py ErdosSwarm/Erdos414Small.lean` uses the
standard library only and takes about 2 s. It computes `τ` by a divisor sieve, not by trial
division, and checks the following:

1. `T` is on the orbit of 1.
2. By direct iteration, every `n ≤ 10000` reaches `T`.
3. The chunks cover `[1, T)` with no gaps.
4. Each window `W(j)` lists exactly the values in its range that reach `T`.
5. It replays every `sw` sweep as the Lean definition runs it, and checks that it returns true.

Its last line, beyond the Lean result, reports that every `n ≤ 10⁵` meets the orbit of 1, the
latest at `104494` (from `n = 99227`); `--bound B` changes the range.

Scaling (an estimate): each value costs about `√v` trial divisions, so `N = 10⁵`
(`T = 104494`) would need about 105 chunks, each about 3 times as slow as here. That is over an
hour of CPU, too slow for `scripts/check.sh`.
