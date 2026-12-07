"""Float search over multi-tent rows of upper-large-deficit/NOTES.md §2-§4 at inverse deficit R.

FLOAT EVIDENCE ONLY, NOT A CERTIFICATE.  Nelder-Mead over (s, beta_i, lambda_i <= R, c_i, a_i),
started from the published 25/2 row of upper-large-deficit/check.py (lengths scaled to R) plus
EXTRA additional tents. The objective is the minimum over cells t >= t0 of the normalized
squared margin (surplus^2 - vf*v)/s^2 when surplus > 0, with the penalty -1e6*abs(surplus)/s^2
at a cell where positivity fails. A positive objective means all sampled cells pass the float
test in rowfloat.py.

Usage: python3 -B search.py R T0 EXTRA SEED ROUNDS [MESH] [OUT.json]
Fixed seeds: the run is deterministic (numpy default_rng(SEED), scipy Nelder-Mead).
"""
import json
import sys

import numpy as np
from scipy.optimize import minimize

from rowfloat import margin

R = float(sys.argv[1])
T0 = float(sys.argv[2])
EXTRA = int(sys.argv[3])
SEED = int(sys.argv[4])
ROUNDS = int(sys.argv[5])
MESH = int(sys.argv[6]) if len(sys.argv) > 6 else 32
OUT = sys.argv[7] if len(sys.argv) > 7 else None

# start: published 25/2 row, lengths scaled to R
s0 = 2400.
b0 = np.array([.0026, .00001, .464, 48.3, .0471])
l0 = np.array([12.5, 12.5, 2.317, 7.007, 1.465]) * R / 12.5
w0 = np.array([2992, 128098, 292.2, 1222.1, 55380.])
a0 = np.array([.9752, .9755, .7622, .9146, .8051])
if EXTRA:
    b0 = np.concatenate([b0, np.full(EXTRA, .1)])
    l0 = np.concatenate([l0, R * np.linspace(.05, .8, EXTRA)])
    w0 = np.concatenate([w0, np.full(EXTRA, 50.)])
    a0 = np.concatenate([a0, np.full(EXTRA, .9)])
K = len(l0)


def unpack(x):
    s = np.exp(x[0])
    b = np.exp(x[1:1 + K])
    l = R / (1 + np.exp(-x[1 + K:1 + 2 * K]))
    w = np.exp(x[1 + 2 * K:1 + 3 * K])
    a = x[1 + 3 * K:1 + 4 * K]
    return s, b, l, w, a


def obj(x):
    s, b, l, w, a = unpack(x)
    m, sur, cell = margin(R, s, b, l, w, a, mesh=MESH, t0=T0)
    return -m / s**2


lfrac = np.clip(l0 / R, 1e-3, 1 - 1e-6)
x0 = np.concatenate([[np.log(s0)], np.log(b0), np.log(lfrac / (1 - lfrac)), np.log(w0), a0])
x0[1 + K:1 + 2 * K] = np.minimum(x0[1 + K:1 + 2 * K], 12.0)
rng = np.random.default_rng(SEED)
best = (obj(x0), x0)
print(f"R={R} t0={T0} tents={K} seed={SEED} rounds={ROUNDS} mesh={MESH}", flush=True)
print("start", -best[0], flush=True)
for rnd in range(ROUNDS):
    xs = best[1] + (rng.normal(0, 0.3, size=x0.shape) if rnd else 0)
    r = minimize(obj, xs, method='Nelder-Mead',
                 options={'maxiter': 4000, 'xatol': 1e-6, 'fatol': 1e-9, 'adaptive': True})
    if r.fun < best[0]:
        best = (r.fun, r.x)
    print(f"round {rnd}: {-r.fun:.6g} best {-best[0]:.6g}", flush=True)
s, b, l, w, a = unpack(best[1])
m32, sur32, cell32 = margin(R, s, b, l, w, a, mesh=MESH, t0=T0)
m128, sur128, cell128 = margin(R, s, b, l, w, a, mesh=128, t0=T0)
print("R", R, "t0", T0, "score", -best[0])
print("s", s); print("betas", b); print("lengths", l); print("weights", w); print("ramps", a)
print(f"mesh {MESH}: margin {m32:.6g} min surplus {sur32:.6g} worst cell t={cell32 / MESH}")
print(f"mesh 128: margin {m128:.6g} score {m128 / s**2:.6g} min surplus {sur128:.6g} worst cell t={cell128 / 128}")
if OUT:
    rec = dict(R=R, t0=T0, tents=K, seed=SEED, rounds=ROUNDS, mesh=MESH, score=float(-best[0]),
               score_mesh128=float(m128 / s**2), s=float(s), betas=b.tolist(), lengths=l.tolist(),
               weights=w.tolist(), ramps=a.tolist())
    with open(OUT, "w") as fh:
        json.dump(rec, fh, indent=1)
        fh.write("\n")
