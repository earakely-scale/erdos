"""Apply Theorem 1 (obstruct.py) and then Theorem 2 (project.py) to every
class g of missing pair, for k in [KMIN, KMAX].

Usage: python3 combine.py KMIN KMAX [WMAX] [BUDGET]
Projection searches run for divisors 1 < w <= WMAX of n, w < n, each
limited to BUDGET search nodes (exhausting it is reported as inconclusive, never as an
exclusion).  Output per k: EXCLUDED, or the open classes g.
"""
import sys

from sympy import divisors

from obstruct import certificates
from project import Budget, feasible


def main():
    kmin, kmax = int(sys.argv[1]), int(sys.argv[2])
    wmax = int(sys.argv[3]) if len(sys.argv) > 3 else 25
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
    n_excl = 0
    for k in range(kmin, kmax + 1):
        n = k * (k - 1) + 3
        parts, open_ = [], []
        for g in divisors(n)[:-1]:
            c = certificates(k, g, 200000)
            if c is not None:
                parts.append("g=%d:T1(w=%d,u=%d,p=%d,v=%d)" % ((g,) + c))
                continue
            found = None
            for w in divisors(n)[1:]:
                if w > wmax or w == n:
                    continue
                try:
                    sols = feasible(k, g, w, budget=budget)
                except Budget:
                    continue
                if not sols:
                    found = w
                    break
            if found:
                parts.append(f"g={g}:T2(w={found})")
            else:
                parts.append(f"g={g}:OPEN")
                open_.append(g)
        if not open_:
            n_excl += 1
        status = "EXCLUDED" if not open_ else "open_g=" + ",".join(map(str, open_))
        print(f"k={k} n={n} {status} | " + " ".join(parts), flush=True)
    print(f"# excluded {n_excl} of {kmax - kmin + 1} values of k in [{kmin},{kmax}]"
          f" (wmax={wmax}, node budget {budget} per projection search)")


if __name__ == "__main__":
    main()
