"""Host size M under the STEPS prime-step rule (Erdős #530, BOUND part P6x; see DENSITY4_HOSTM.md).

For each row, build DENSITY4_WR's layout (old steps s_j = S_j + 1) and DENSITY4_STEPS's layout
(s_j = least unused prime > max(S_j, B_h), region redrawn), both with the unchanged modules
density4_wr / density4_steps, and report X = max(max_j S_j, B_h), s* = max_j s_j, alpha* = max_j max A_j,
the occupied M and the reserved endpoint (density4_steps.host_M), old and new. It asserts on every row:

  (H1) every ruler has 6 marks, the 15k differences are pairwise distinct, so 15k <= X;
  (H2) s* <= p_{pi(X)+k}  (exact, by counting primes)  <  n(ln n + ln ln n), n = floor(1.25506 X/ln X) + k
       (Rosser-Schoenfeld 1962: pi(x) < 1.25506 x/ln x for x > 1, p_n < n(ln n + ln ln n) for n >= 6);
  (H3) occupied M <= reserved endpoint <= Mb(s*, alpha*), with
         Wb(s, a) = 2((2X+1)P + (2X + 4 s B_h + 1)(a + 1)) + 1,
         Mb(s, a) = (2 Wb(s, a) + 1) a_{k-1} + Wb(s, a) + 1,   a_{k-1} = 2q(k-1) + ((k-1)^2 mod q),
       q = next_prime(k), for both layouts (old with s = X + 1);
  (H4) Mb(s*, a)/Mb(X+1, a) <= s*/(X+1) <= F_ub(k, X) := (1.25506/ln X + k/X)(ln X + ln ln X)  (any a);
  and that every pool's width equals Wmax_j + max(Wmax_j, rho_j) + rho_j + 1.

Run: python3 -IB density4_hostm.py > density4_hostm.log   (assertions on; times go to stderr)
"""
from fractions import Fraction
from math import log
from pathlib import Path
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_wr as wr
import density4_steps as st
from density4_random import next_prime, diffs

GREEDY_KS = [2, 4, 8, 16, 32, 64]


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    return [i for i in range(n + 1) if sieve[i]]


def Wb(X, P, Bh, s, a):
    return 2 * ((2 * X + 1) * P + (2 * X + 4 * s * Bh + 1) * (a + 1)) + 1


def Mb(X, P, Bh, k, s, a):
    q = next_prime(k)
    ak = 2 * q * (k - 1) + (k - 1) ** 2 % q
    w = Wb(X, P, Bh, s, a)
    return (2 * w + 1) * ak + w + 1


def F_ub(k, X):
    return (1.25506 / log(X) + k / X) * (log(X) + log(log(X)))


def check_pools(pools):
    for pl in pools:
        Wmax = pl["slot"] * (pl["P"] - 1) + pl["S"]
        assert pl["width"] == Wmax + max(Wmax, pl["rho"]) + pl["rho"] + 1


def run(name, old):
    t0 = time.time()
    k, P, B = len(old), old[0]["P"], old[0]["B"]
    Bh = max(B)
    steps = st.new_steps(old)
    new = st.restep(old, steps, name)
    for pl in new:                      # restep stores width = omega + Wmax with Wmax at P-1
        pl["P"] = old[0]["P"]
    check_pools(old)
    check_pools(new)
    # (H1)
    alld = []
    for pl in old:
        assert len(pl["D"]) == 6
        alld += sorted(diffs(pl["D"]))
    assert len(alld) == len(set(alld)) == 15 * k
    X = max(max(pl["S"] for pl in old), Bh)
    assert 15 * k <= X
    # (H2)
    ss = max(steps)
    pr = primes_upto(2 * X + 200 * k + 1000)
    piX = sum(1 for p in pr if p <= X)
    pn = pr[piX + k - 1]                # p_{pi(X)+k}, 1-indexed
    n = int(1.25506 * X / log(X)) + k
    assert n >= 6 and ss <= pn < n * (log(n) + log(log(n)))
    # (H3)
    aold = max(max(pl["A"]) for pl in old)
    anew = max(max(pl["A"]) for pl in new)
    (mo, ro, Ro, _), (mn, rn, Rn, _) = st.host_M(old), st.host_M(new)
    bo, bn = Mb(X, P, Bh, k, X + 1, aold), Mb(X, P, Bh, k, ss, anew)
    assert all(pl["step"] <= X + 1 for pl in old)
    assert mo <= ro <= bo and mn <= rn <= bn
    # (H4)
    Fr = Fraction(ss, X + 1)
    for a in (aold, anew):
        assert Fraction(Mb(X, P, Bh, k, ss, a), Mb(X, P, Bh, k, X + 1, a)) <= Fr
    fu = F_ub(k, X)
    assert float(Fr) <= fu
    wq = max(range(k), key=lambda j: new[j]["width"])
    print(f"{name}: k={k} P={P} B_h={Bh} X={X} (15k={15 * k}) s*={ss} p_(pi(X)+k)={pn} "
          f"RS bound n(ln n+lnln n)={n * (log(n) + log(log(n))):.1f}", flush=True)
    print(f"  s*/(X+1)={float(Fr):.6f}  F_ub={fu:.4f}  max_j s_j/(S_j+1)="
          f"{max(Fraction(p['step'], p['S'] + 1) for p in new).__float__():.4f}  "
          f"s_j/(S_j+1) of the R-fixing pool {wq}: {new[wq]['step'] / (new[wq]['S'] + 1):.4f}", flush=True)
    print(f"  alpha* old={aold} new={anew}; R-fixing pool: rho={new[wq]['rho']} "
          f"Wmax={new[wq]['slot'] * (P - 1) + new[wq]['S']}", flush=True)
    print(f"  occupied M {mo} -> {mn} (x{mn / mo:.4f}); reserved {ro} -> {rn} (x{rn / ro:.4f}); "
          f"R fixed by pool {Ro} -> {Rn}", flush=True)
    print(f"  bound Mb old={bo} (M/Mb={mo / bo:.4f})  new={bn} (M/Mb={mn / bn:.4f}); "
          f"Mb(s*,a)/Mb(X+1,a) at a=alpha*_new: {Mb(X, P, Bh, k, ss, anew) / Mb(X, P, Bh, k, X + 1, anew):.6f}",
          flush=True)
    print(f"time {name} {time.time() - t0:.1f}s", file=sys.stderr, flush=True)
    return k, X, ss, mo, mn


if __name__ == "__main__":
    t0 = time.time()
    labs = wr.logged_labels()
    for level, table, k, hh, P in wr.ROWS:
        pools, T = wr.layout_logged(level, table, k, hh, P)
        assert [pl["D"] for pl in pools] == labs[(level, table, k)]
        run(f"logged L={level} {table} k={k}", pools)
    out = []
    for k in GREEDY_KS:
        pools, T = wr.layout_greedy(6, "ordinary", k, 3, 9216)
        out.append(run(f"greedy L=6 ordinary k={k}", pools))
    print("greedy summary: k, X, s*, M old, M new, M new/(k^3 P)", flush=True)
    for k, X, ss, mo, mn in out:
        print(f"  {k} {X} {ss} {mo} {mn} {mn / (k ** 3 * 9216):.1f}", flush=True)
    print(f"time total {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
