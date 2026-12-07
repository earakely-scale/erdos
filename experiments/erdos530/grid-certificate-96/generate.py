"""Generate the superposition certificate for the two-tent inequality (10) (24/25 plan, W5c).

Writes row.json: integer window profiles (deviations from the bulk height 6, scaled by C)
  dE      end profile on windows w = -71..0 (left end; the right end is its mirror),
  dC      centre profile on windows v - i = -71..0,
  LC[a]   merged end+centre profile on windows -71..a, for left arms a < A_SPECIAL.
The heights are optimised in floats (scipy L-BFGS-B) and then rounded; verify.py checks
the rounded integers exactly, so nothing here needs to be trusted.

Run: python3 -B generate.py      (about 1 s)
"""

import json
import sys

import numpy as np

from box_probe import GAMMA, D, SPAN, bt, local_term, optimise


def slack_of(h, n, i):
    r = np.maximum(1 - GAMMA * bt(h, n) - local_term(n, [i]), 0)
    return n / 12 - 2 - 1 / 50 - (GAMMA * h @ h + r @ r / D)

C = 2**12          # heights are H / C
T = 143            # stretching threshold (verify.py checks the cut conditions)
A_SPECIAL = 8      # left arms 0..A_SPECIAL-1 get their own merged profile


def main():
    # shared profiles from the long interior case
    n, i = 1440, 720
    v = np.arange(-SPAN + 1, n + 1)
    mask = (v <= 0) | (v >= n - SPAN) | ((v >= i - 71) & (v <= i))
    h, _ = optimise(n, local_term(n, [i]), mask=mask, h0=np.full(n + SPAN, 6.0))
    de = h[0:SPAN] - 6.0
    dc = h[i : i + SPAN] - 6.0                      # index i <-> v = i - 71
    dE = [int(round(C * x)) for x in de]
    dC = [int(round(C * x)) for x in dc]

    # merged profiles for short left arms, right end fixed to the mirror of dE.
    # Arm a uses windows -71..a+K[a]; its right cut needs b >= T + K[a], so the
    # cases b < T + K[a] are checked directly (verify.py).
    LC, K = {}, {}
    for a in range(A_SPECIAL):
        for k in (0, 6, 18, 36, 72):
            n = a + T + k
            v = np.arange(-SPAN + 1, n + 1)
            fixed = np.full(n + SPAN, 6.0)
            fixed[::-1][:SPAN] += np.array(dE) / C
            h, c = optimise(n, local_term(n, [a]), h0=fixed.copy(), mask=v <= a + k,
                            fixed=fixed)
            prof = h[: a + k + SPAN] - 6.0
            worst = n / 12 - 2 - 1 / 50 - c
            for b in range(max(a, 150 - a), T + k):   # direct cases with this profile
                m = a + b
                hh = np.full(m + SPAN, 6.0)
                hh[::-1][:SPAN] += np.array(dE) / C
                q = min(len(prof), m + SPAN)
                hh[:q] += prof[:q]
                worst = min(worst, slack_of(hh, m, a))
            if worst > 1e-3:
                break
        LC[str(a)] = [int(round(C * x)) for x in prof]
        K[str(a)] = k
        print(f"arm {a}: K={k}, least float slack {worst:+.6f}")

    row = {"C": C, "T": T, "dE": dE, "dC": dC, "LC": LC, "K": K}
    with open("row.json", "w") as f:
        json.dump(row, f, separators=(",", ":"))
        f.write("\n")
    size = len(json.dumps(row, separators=(",", ":"))) + 1
    print(f"row.json: {len(dE)} + {len(dC)} + {sum(len(x) for x in LC.values())} integers, "
          f"{size} bytes")


if __name__ == "__main__":
    sys.exit(main())
