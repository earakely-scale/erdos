"""Float probe (not a certificate): witnesses built by superposing shared profiles.

h_v = 6 + dE[v] + dC[v - i] + dE[n - 71 - v]   (deviations added where they overlap),
with dE on windows [-71, KE] and dC on [-35-KC, -36+KC] taken from the optimum of the
long case (1440, 720) with those supports.  Every case (n, i), 150 <= n <= NMAX,
0 <= i <= n/2, is evaluated; reported: slack statistics and the failing cases.

Run: python3 -B superpose_probe.py [KE KC NMAX]
"""

import sys

import numpy as np

from box_probe import GAMMA, D, SPAN, MARGIN, bt, local_term, optimise
from support_probe import mask_for


def profiles(ke, kc):
    n, i = 1440, 720
    h, _ = optimise(n, local_term(n, [i]), mask=mask_for(n, i, ke, kc),
                    h0=np.full(n + SPAN, 6.0))
    de = h[0 : ke + SPAN] - 6.0                      # v = -71 .. ke
    lo = i - 35 - kc + SPAN - 1
    dc = h[lo : lo + 2 * kc] - 6.0                    # v - i = -35-kc .. -36+kc
    return de, dc


def witness(n, i, de, dc, ke, kc):
    h = np.full(n + SPAN, 6.0)                       # index = v + 71
    m = min(len(de), n + SPAN)
    h[:m] += de[:m]
    h[::-1][:m] += de[:m]                            # mirror: index n+71-1-k <-> k
    lo = i - 35 - kc + SPAN - 1
    for k in range(len(dc)):
        if 0 <= lo + k < n + SPAN:
            h[lo + k] += dc[k]
    return h


def slack(n, i, h):
    x = 1 - GAMMA * bt(h, n) - local_term(n, [i])
    r = np.maximum(x, 0)
    return n / 12 - 2 - MARGIN - (GAMMA * h @ h + r @ r / D)


def main():
    ke, kc, nmax = (int(a) for a in sys.argv[1:4]) if len(sys.argv) > 3 else (36, 72, 500)
    de, dc = profiles(ke, kc)
    print(f"profiles KE={ke} KC={kc}: |dE|={len(de)}, |dC|={len(dc)}")
    fails = []
    worst = (9.0, None)
    by_arm = {}
    for n in range(150, nmax + 1):
        for i in range(0, n // 2 + 1):
            s = slack(n, i, witness(n, i, de, dc, ke, kc))
            by_arm[i] = min(by_arm.get(i, 9.0), s)
            if s < worst[0]:
                worst = (s, (n, i))
            if s <= 0:
                fails.append((n, i, s))
    print(f"cases n in [150,{nmax}]: {sum(n // 2 + 1 for n in range(150, nmax + 1))}, "
          f"failing {len(fails)}, worst slack {worst[0]:+.5f} at {worst[1]}")
    arms = sorted({i for _, i, _ in fails})
    print("failing left arms:", arms[:40], "..." if len(arms) > 40 else "")
    ns = sorted({n for n, _, _ in fails})
    print("failing lengths: min", min(ns) if ns else None, "max", max(ns) if ns else None)
    print("min slack by left arm (0..200 step 10):",
          " ".join(f"{a}:{by_arm[a]:+.3f}" for a in range(0, 201, 10) if a in by_arm))


if __name__ == "__main__":
    sys.exit(main())
