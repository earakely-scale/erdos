"""Profile the slope2 bisection: witnesses per (n, i) and which shifts split.

Usage: python3 -B profile.py N [N ...]
Imports experiments/erdos530/upper-slope2/certificate.py unchanged and wraps
check_centers one center at a time.
"""
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "upper-slope2"))
import certificate as C  # noqa: E402


def per_length(n):
    cap = C.CAP
    first, last = max(0, n - cap), n // 2
    rows = []
    if n >= cap:
        cuts = [first + cap // 2]
        if first == cap:
            cuts.append(first - cap // 2)
        w, cov = C.check_centers(n, [first], cuts)
        rows.append((n, first, 'cut', w, cov))
        first += 1
    if n % C.STRIDE == 0:
        for i in range(first, last + 1):
            w, cov = C.check_centers(n, [i])
            rows.append((n, i, 'base', w, cov))
    return rows


if __name__ == "__main__":
    for n in map(int, sys.argv[1:]):
        t = time.time()
        rows = per_length(n)
        tw = sum(r[3] for r in rows)
        tc = sum(r[4] for r in rows)
        dt = time.time() - t
        ws = [r[3] for r in rows]
        print(f"n={n} centers={len(rows)} witnesses={tw} cases={tc} "
              f"min/max per center={min(ws)}/{max(ws)} secs={dt:.1f}", flush=True)
        # witnesses by center depth bucket
        buckets = {}
        for (_, i, kind, w, _) in rows:
            d = min(i, n - i)
            b = 'cut' if kind == 'cut' else (d // 64) * 64
            buckets.setdefault(b, []).append(w)
        for b in sorted(buckets, key=lambda x: (isinstance(x, str), x)):
            v = buckets[b]
            print(f"   depth {b}: centers {len(v)} witnesses {sum(v)} avg {sum(v)/len(v):.1f}")
