"""Estimate the four-fifths certificate size from measure.tsv (exploration, not a proof).

Mean records per center at each measured length (gain 2721/10000, and 271/1000 for
comparison), interpolated linearly between measured lengths, times the number of centers
(arm pairs a <= b <= 768, a + b = n).  Stride 2: even n in [300, 1536] plus the capped
centers (b = 768) at odd n; stride 1: every n in [300, 1536].  Gap93 for comparison: the
same interpolation at gain 271/1000 over n in [288, 1536], 8 | n, plus capped centers.
"""

import csv
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

rows = list(csv.DictReader(open(Path(__file__).with_name("measure.tsv")), delimiter="\t"))
per = defaultdict(lambda: defaultdict(list))
for r in rows:
    per[r["gain"]][int(r["n"])].append(int(r["records"]))


def mean_table(gain):
    pts = sorted((n, sum(v) / len(v)) for n, v in per[gain].items())
    def at(n):
        if n <= pts[0][0]:
            return pts[0][1]
        for (n0, y0), (n1, y1) in zip(pts, pts[1:]):
            if n0 <= n <= n1:
                return y0 + (y1 - y0) * (n - n0) / (n1 - n0)
        return pts[-1][1]
    return at


def centers(n):
    return sum(1 for i in range(n // 2 + 1) if n - i <= 768)


def ms(n):
    """Kernel ms per record, PLAN-93's model t(n) = 10 + 0.013 n (14 ms at n = 300, as
    measured for KernelSample300.lean on an idle machine)."""
    return 10 + 0.013 * n


def total(gain, lengths, capped_odd):
    at = mean_table(gain)
    c = r = t = 0
    for n in lengths:
        k = centers(n)
        c += k
        r += k * at(n)
        t += k * at(n) * ms(n) / 1000
    for n in capped_odd:
        c += 1
        r += at(n)
        t += at(n) * ms(n) / 1000
    return c, r, t


new, old = "2721/10000", "271/1000"
cases = {
    "stride 2 (even n >= 300) + capped": (new, range(300, 1537, 2), range(769, 1536, 2)),
    "stride 1 (every n >= 300)": (new, range(300, 1537), ()),
    "Gap93 grid (8 | n >= 288) + capped, gain 271/1000": (
        old, range(288, 1537, 8), [n for n in range(768, 1537) if n % 8]),
}
for name, (gain, lengths, capped) in cases.items():
    c, r, t = total(gain, lengths, capped)
    print(f"{name}: {c:,} centers, ~{r:,.0f} records, ~{t / 3600:.1f} kernel-hours")
