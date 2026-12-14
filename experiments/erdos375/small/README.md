# Erdős #375 (Grimm's conjecture) for n ≤ 100000

FC `Erdos375.erdos_375` (research open) is `Erdos375Prop`: if `n ≥ 1` and `n + 1, …, n + k`
are all non-prime, then there are distinct primes `p i` with `p i ∣ n + i + 1`.

## Lean-checked

`ErdosSwarm.Erdos375Small.erdos_375_le_100000` proves `Erdos375Prop` with `n ≤ 100000 →` added
after `n ≥ 1`. Axioms: propext, Classical.choice, Quot.sound. No sorry, admit or native_decide.

* `ErdosSwarm/Erdos375Check.lean` (imports only FC 375): the checker and `scan_sound`.
  * `isP` is trial division by the list `pd`. `pd_complete` checks in the kernel that every
    `p < 1024` is in `pd` or has a divisor `2 ≤ d < p` in `pd`, and `pd_sorted` that `pd` is
    increasing, so `prime_of_isP` holds without trusting `pd`.
  * `scan` walks over windows `(q, q')`, where `q' = np (q + 1) 128` passes `isP`. A run of
    non-primes starting after `q` must end before the prime `q'` (`window`).
  * In a window of length `L ≤ 128`, `cof (fl L) m` divides out every prime below `L`
    (`sp_complete`: every prime below 128 is in `sp`). A cofactor `> 1` gives `minFac` of it, a
    prime `≥ L`; two window members differ by less than `L`, so it divides only one of them.
  * A cofactor `1` means `m` is `L`-smooth. Then `m` gets `wit m L`: the exception list `exc` if
    it lists `m`, else the largest prime below `L` dividing `m`. `okm` checks that it is in `sp`,
    below `L`, divides `m`, and differs from the witness of every later smooth `m'` in the window.
* `Erdos375ScanLo` / `Erdos375ScanHi`: `decide +kernel` on `scan 49999 49999 1` and
  `scan 100001 50002 49999` (49999 is prime, so the windows match a single scan).
* Fixture `CheckSmall.lean`: the FC statement token for token (`rfl` against `type_of%`), the
  theorem applied, the window `(23, 29)` (where `24 = 2³·3` and `27 = 3³` both have largest
  prime 3, so `24` is an exception and gets 2) and the largest gap below 10⁵ (31397 → 31469),
  and the axioms pinned.

## Computation only

`python3 -I experiments/erdos375/small/check.py ErdosSwarm/Erdos375Check.lean` (stdlib, flags
rather than asserts) checks that `pd` and `sp` are the primes below 1024 and 128, re-runs the
scan in Python, finds distinct primes for every prime gap below 100001 by an independent
bipartite matching, and checks that dropping any one entry of `exc` makes its window fail.
The 39 exceptions came from that matching (`exc` minimised: the default witness is kept
wherever it is free). Up to 10⁶ the same rule needs 78 exceptions and the largest window is 114.

## Not covered

`n > 100000`. Grimm's conjecture itself is open; it has been verified by computation far beyond
this range in the literature, but nothing beyond 100000 is claimed here.
