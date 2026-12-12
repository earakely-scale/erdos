"""Write plan-93 interval records (n:i:lo:hi[:cuts]) at the four-fifths gain 2721/10000.

Same generator as plan-93/batch.py (batch.cover: bisection intervals, combined decoder,
clipped lookup rows); only certificate.BETA, read by combined.limit, is raised, and every
arm pair a <= b <= 768 with a + b = n is a center.
Usage: python3 -B specs.py OUT.txt N:I0:I1 ...   (centers I0..I1 inclusive at length N)
"""

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "plan-93"))
import batch  # noqa: E402
import combined  # noqa: E402

combined.C.BETA = F(2721, 10000)


def main():
    out, specs = Path(sys.argv[1]), []
    for arg in sys.argv[2:]:
        n, i0, i1 = map(int, arg.split(":"))
        for i in range(i0, i1 + 1):
            assert i <= n - i <= batch.MAX_ARM
            for rec, cost, _ in batch.cover(n, i, batch.cuts_for(i, n - i)):
                assert cost <= combined.limit(n)
                specs.append(rec.spec())
    out.write_text("\n".join(specs) + "\n")
    print(f"{len(specs)} records")


if __name__ == "__main__":
    main()
