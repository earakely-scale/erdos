"""Float probe (not a certificate): centre-agnostic box witnesses.

A witness h (window space, v = -71..n) is optimised with no local term.  For a
centre i the local term only lowers the node residuals X_j = (1 - gamma (B^T h)_j)_+,
so the cost for centre i is

    cost_i = gamma |h|^2 + (1/d) sum_j (X_j - Z_j)_+^2,     Z_j = (25/4) w_{j-i},

computed here exactly in floats.  slack_i = n/12 - 2 - 1/50 - cost_i.

Run: python3 -B agnostic_probe.py [K]
"""

import sys

import numpy as np

from box_probe import GAMMA, D, SPAN, MARGIN, bt, local_term, optimise


def per_centre_slack(h, n, centres):
    x = np.maximum(1 - GAMMA * bt(h, n), 0)
    base = GAMMA * h @ h
    out = []
    for i in centres:
        z = local_term(n, [i])
        r = np.maximum(x - z, 0)
        out.append(n / 12 - 2 - MARGIN - (base + r @ r / D))
    return np.array(out)


def end_mask(n, k):
    v = np.arange(-SPAN + 1, n + 1)
    return (v <= k) | (v >= n - SPAN - k)


def main():
    k = int(sys.argv[1]) if len(sys.argv) > 1 else 144
    # bulk saving with h == 6 (X = 1/4 everywhere)
    t = np.arange(-SPAN + 1, SPAN)
    zt = 25.0 / 4 * (np.maximum(SPAN - abs(t), 0) + 1728.0 * (t == 0)) / 576
    s_bulk = np.sum(0.0625 - np.maximum(0.25 - zt, 0) ** 2) / D
    print(f"bulk saving of one centre with h == 6: {s_bulk:.6f} (needs 2.02 + end costs)")

    n = 1440
    h, c = optimise(n, np.zeros(n + 1), mask=end_mask(n, k))
    d_end = (n / 12 - c) / 2
    print(f"end profile on windows [-71,{k}]: cost = n/12 - 2*{d_end:.6f}")
    print(f"  interior slack 2*D_E + S_bulk - 2.02 = {2 * d_end + s_bulk - 2 - MARGIN:.6f}")
    sl = per_centre_slack(h, n, range(0, n // 2 + 1))
    worst = np.argsort(sl)[:5]
    print(f"  n={n}: min per-centre slack {sl.min():.5f} at centres {worst}; "
          f"slack at 0,10,50,100,200,400,720: {sl[[0,10,50,100,200,400,720]]}")

    # short lengths: full centre-agnostic optimum per n
    for n in (150, 160, 178, 200, 250, 300, 350, 400):
        h, c = optimise(n, np.zeros(n + 1))
        sl = per_centre_slack(h, n, range(0, n // 2 + 1))
        print(f"  n={n}: agnostic optimum, min per-centre slack {sl.min():+.5f} at centre "
              f"{int(np.argmin(sl))}; centre-adapted optimum at that centre: ", end="")
        i = int(np.argmin(sl))
        h2, c2 = optimise(n, local_term(n, [i]), h0=h)
        print(f"{n / 12 - 2 - MARGIN - c2:+.5f}")


if __name__ == "__main__":
    sys.exit(main())
