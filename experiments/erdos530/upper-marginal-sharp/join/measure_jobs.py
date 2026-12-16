#!/usr/bin/env python3
"""Measure-first projection from an enum_fast.py jobs directory (§5f, §7). Standard library only.

Draws K of the N job ids without replacement with random.Random(SEED) (sorted), prints every drawn (job, seconds) pair
from job_<k>.json's "seconds" field, their sum, and the projection N * mean / 3600 worker-hours with one sampling SE,
N * stdev * sqrt((1 - K/N) / K) / 3600 (finite-population correction). If every job file 0..N-1 exists it also prints
the full total, the longest job and how far the full total is from the projection in SEs (that last figure is left
out when the SE is 0: K = N, or every drawn job took the same time).
Usage: python3 -B measure_jobs.py JOBS_DIR N [--k 20] [--seed 530]"""
import argparse, json, math, os, random, statistics, sys

if not __debug__: raise SystemExit('run without -O: the checks are asserts')
ap = argparse.ArgumentParser(usage=__doc__)
ap.add_argument('jobs'); ap.add_argument('n', type=int)
ap.add_argument('--k', type=int, default=20); ap.add_argument('--seed', type=int, default=530)
a = ap.parse_args()
assert 2 <= a.k <= a.n


def seconds(k):
    job = json.load(open(os.path.join(a.jobs, 'job_%05d.json' % k)))
    assert job['job'] == k, (k, job['job'])
    return job['seconds']


ids = sorted(random.Random(a.seed).sample(range(a.n), a.k))
t = [seconds(k) for k in ids]
print('sample: %d of %d jobs, random.Random(%d).sample, sorted' % (a.k, a.n, a.seed))
for k, s in zip(ids, t):
    print('job %5d  %8.1f s' % (k, s))
mean, sd = statistics.mean(t), statistics.stdev(t)
proj = a.n * mean / 3600
se = a.n * sd * math.sqrt((1 - a.k / a.n) / a.k) / 3600
print('sample sum %.1f s  mean %.2f s  stdev %.2f s' % (sum(t), mean, sd))
print('projection %.3f worker-h  one SE %.3f worker-h' % (proj, se))
if all(os.path.exists(os.path.join(a.jobs, 'job_%05d.json' % k)) for k in range(a.n)):
    full = [seconds(k) for k in range(a.n)]
    tot = sum(full)
    print('all %d jobs: %.1f worker-s = %.3f worker-h, longest %.1f s (job %d)'
          % (a.n, tot, tot / 3600, max(full), full.index(max(full)))
          + ('; full - projection = %+.2f SE' % ((tot / 3600 - proj) / se) if se > 0
             else '; SE is 0 (K = N or equal drawn times), so no standardized discrepancy'))
else:
    print('not every job file exists yet: no full total')
