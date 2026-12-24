"""Exact checks for ORBIT_REACH3.md (Erdős #530 BOUND P8o, t-8a0fd01072).

I-quad loads psi_I(x) of ORBIT_WINDOW's L = 6 middle sites against dense Bose-Chowla and Singer
targets (identity image and one random affine image c*S + v mod N each), for the five translates
of ORBIT_REACH2 §3.  Bose: I = lift of {log_t(t + g) : g in F_q} mod N = q^2 - 1.  Singer:
I = lift of {log(t + g) : g in F_q} u {log 1} mod N = q^2 + q + 1 (projective logs in F_{q^3}).
Lifts are r if r else N, as in reachdense3.part_a.  Discrete logs by vectorised Pohlig-Hellman.

psi_I(x) = #{a in I : x + a = b + c for some b != c in I}, the quantity of reachdense.ErdosTuran.psi.
The algebraic routine below is re-asserted against brute force (every x of a range) for small q,
its sets are re-asserted equal to reachdense3.primitive_field's Bose / Singer sets, and the brute
force itself is re-asserted against reachdense.ErdosTuran.psi.  Imports orbit_reach, reachdense,
reachdense3 and reach_fastrefine unchanged.
Run: python3 -B orbit_reach3.py  (in this directory)
"""

from math import gcd
from pathlib import Path
from multiprocessing import Pool
import random
import sys
import time

import numpy as np

if not __debug__:
    raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "upper-marginal-sharp" / "terminal"))

from orbit_reach import orbit_host  # noqa: E402
from reachdense import ErdosTuran  # noqa: E402
from reachdense3 import is_prime, primitive_field  # noqa: E402
from reach_fastrefine import thresholds  # noqa: E402


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


class Field:
    """F_q[t]/(t^d - red[d-1] t^{d-1} - ... - red[0]); elements are lists of d coefficients
    (Python ints or int64 numpy arrays, all entries reduced mod q < 2^21)."""

    def __init__(self, q, red):
        self.q, self.red, self.d = q, list(red), len(red)

    def mul(self, x, y):
        q, d = self.q, self.d
        r = [0] * (2 * d - 1)
        for i in range(d):
            for j in range(d):
                r[i + j] = (r[i + j] + x[i] * y[j] % q) % q
        for k in range(2 * d - 2, d - 1, -1):
            c = r[k]
            for i in range(d):
                r[k - d + i] = (r[k - d + i] + c * self.red[i] % q) % q
        return r[:d]

    def pow(self, x, e):
        if isinstance(x[0], np.ndarray):
            r = [np.ones_like(x[0])] + [np.zeros_like(x[0]) for _ in range(self.d - 1)]
        else:
            r = [1] + [0] * (self.d - 1)
        while e:
            if e & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            e >>= 1
        return r

    def key(self, x):
        k = 0
        for i in reversed(range(self.d)):
            k = k * self.q + x[i]
        return k


def is_one(x):
    return x[0] == 1 and all(c == 0 for c in x[1:])


def logs_mod(F, y, g, order):
    """Discrete logs mod `order` of the array element y (all in <g>, |<g>| = order) by Pohlig-Hellman."""
    res, mod = np.zeros(len(y[0]), dtype=np.int64), 1
    for p, e in sorted(factor(order).items()):
        pe = p**e
        E = order // pe
        h = F.pow(g, E)
        table, cur = {}, [1] + [0] * (F.d - 1)
        for j in range(pe):
            table[F.key(cur)] = j
            cur = F.mul(cur, h)
        assert is_one(cur)
        keys = np.array(sorted(table), dtype=np.int64)
        vals = np.array([table[k] for k in sorted(table)], dtype=np.int64)
        yk = F.key(F.pow(y, E))
        pos = np.searchsorted(keys, yk)
        assert (pos < len(keys)).all() and (keys[np.minimum(pos, len(keys) - 1)] == yk).all()
        lp = vals[pos]
        # CRT: res mod `mod`, lp mod pe
        t = ((lp - res) % pe) * pow(mod, -1, pe) % pe
        res = res + mod * t
        mod *= pe
    assert mod == order
    return res


class Target:
    """A lifted affine image I = {lift(c*s + v mod N) : s in S} of a Bose or Singer set S."""

    def __init__(self, kind, q, red, c, v):
        assert is_prime(q)
        self.kind, self.q = kind, q
        F = self.F = Field(q, red)
        d = F.d
        t = [0, 1] + [0] * (d - 2)
        gam = np.arange(q, dtype=np.int64)
        line = [gam, np.ones(q, dtype=np.int64)] + [np.zeros(q, dtype=np.int64)] * (d - 2)
        if kind == "bose":
            assert d == 2
            A, B = red[1], red[0]
            assert pow((A * A + 4 * B) % q, (q - 1) // 2, q) == q - 1  # t^2 - A t - B irreducible
            N = q * q - 1
            assert all(not is_one(F.pow(t, N // p)) for p in factor(N))  # t primitive
            self.L = logs_mod(F, line, t, N)
            self.npts = q
        else:
            assert kind == "singer" and d == 3
            # irreducible cubic = no root in F_q
            r0, r1, r2 = red
            fv = (gam * gam % q * gam - r2 * gam % q * gam - r1 * gam - r0) % q
            assert (fv != 0).all()
            N = q * q + q + 1
            g = F.pow(t, q - 1)
            assert all(not is_one(F.pow(g, N // p)) for p in factor(N))  # t generates F^*/F_q^*
            Lg = logs_mod(F, F.pow(line, q - 1), g, N)
            self.L = np.concatenate([Lg, np.zeros(1, dtype=np.int64)])  # index q: the point "1"
            self.npts = q + 1
        assert gcd(c, N) == 1
        self.N, self.c, self.v, self.u = N, c, v, pow(c, -1, N)
        # exact (Python-int) arithmetic: c * L overflows int64 when c is a random unit mod N
        r = np.array([(c * int(s) + v) % N for s in self.L.tolist()], dtype=np.int64)
        self.elems = np.where(r == 0, N, r)
        self.members = set(self.elems.tolist())
        assert len(self.members) == self.npts
        k = np.arange(q, dtype=np.int64)
        root = np.full(q, -1, dtype=np.int64)
        root[k * k % q] = k
        self.root = root
        inv = np.ones(q, dtype=np.int64)
        base, e = k.copy(), q - 2
        while e:
            if e & 1:
                inv = inv * base % q
            base = base * base % q
            e >>= 1
        self.inv = inv
        self.inv2 = (q + 1) // 2
        self.gam = gam

    def psi(self, x, modN=False):
        """psi_I(x) for x not in I; with modN, the count of a in I with x + a = b + c (mod N), b != c in I."""
        assert x not in self.members
        q, F, el = self.q, self.F, self.elems
        z = self.u * (x - self.v) % self.N
        tz = F.pow([0, 1] + [0] * (F.d - 2), z)
        gam = self.gam
        if self.kind == "bose":
            A, B = F.red[1], F.red[0]
            w0 = (tz[0] * gam + tz[1] * B) % q
            w1 = (tz[0] + tz[1] * ((gam + A) % q)) % q
            S, P = (w1 - A) % q, (w0 - B) % q
            disc = (S * S - 4 * P) % q
            s = self.root[disc]
            ok = s > 0
            i1, i2 = (S + s) * self.inv2 % q, (S - s) * self.inv2 % q
            a = el
        else:
            r0, r1, r2 = F.red
            z0, z1, z2 = tz
            # w = t^z (gamma + t), for every gamma, then the point "1": w = t^z
            w0 = np.concatenate([(gam * z0 + z2 * r0) % q, [z0]])
            w1 = np.concatenate([(gam * z1 + z0 + z2 * r1) % q, [z1]])
            w2 = np.concatenate([(gam * z2 + z1 + z2 * r2) % q, [z2]])
            iw = self.inv[w2]
            S, P = w1 * iw % q, w0 * iw % q
            disc = (S * S - 4 * P) % q
            s = self.root[disc]
            quad = (w2 != 0) & (s > 0)  # w ~ (t+g)(t+h), g != h
            lin = (w2 == 0) & (w1 != 0)  # w ~ (t+g) * 1
            g_lin = w0 * self.inv[w1] % q
            i1 = np.where(quad, (S + s) * self.inv2 % q, g_lin)
            i2 = np.where(quad, (S - s) * self.inv2 % q, q)
            ok = quad | lin
            a = el
        hit = ok & (x + a == el[i1] + el[i2])
        return (int(hit.sum()), int(ok.sum())) if modN else int(hit.sum())


def brute_psi(I, x):
    I = sorted(I)
    sums = {I[i] + I[j] for i in range(len(I)) for j in range(i + 1, len(I))}
    return sum(1 for a in I if x + a in sums)


def check_small():
    rng = random.Random(8)
    # the brute force agrees with reachdense.ErdosTuran.psi
    et = ErdosTuran(7)
    I = et.elems.tolist()
    for x in range(1, 2 * 49 + 21):
        if x not in I:
            assert brute_psi(I, x) == et.psi(x)
    for q in (5, 7, 11):
        f, pw = primitive_field(q, 2)
        red = [(-f[0]) % q, (-f[1]) % q]
        N = q * q - 1
        Bref = sorted(a for a in range(N) if pw[a][1] == 1)
        T = Target("bose", q, red, 1, 0)
        assert sorted(T.L.tolist()) == Bref
        for c, v in [(1, 0)] + [(rng.choice([c for c in range(1, N) if gcd(c, N) == 1]), rng.randrange(N)) for _ in range(3)]:
            T = Target("bose", q, red, c, v)
            I = T.elems.tolist()
            sums = [I[i] + I[j] for i in range(len(I)) for j in range(i, len(I))]
            assert len(sums) == len(set(sums))  # Sidon in Z
            for x in range(1, 3 * N + 3):
                if x not in T.members:
                    assert T.psi(x) == brute_psi(I, x), ("bose", q, c, v, x)
        if q <= 7:
            f, pw = primitive_field(q, 3)
            red = [(-f[0]) % q, (-f[1]) % q, (-f[2]) % q]
            N = q * q + q + 1
            Sref = sorted({e % N for e in range(q**3 - 1) if pw[e][2] == 0})
            T = Target("singer", q, red, 1, 0)
            assert sorted(T.L.tolist()) == Sref
            for c, v in [(1, 0)] + [(rng.choice([c for c in range(1, N) if gcd(c, N) == 1]), rng.randrange(N)) for _ in range(3)]:
                T = Target("singer", q, red, c, v)
                I = T.elems.tolist()
                sums = [I[i] + I[j] for i in range(len(I)) for j in range(i, len(I))]
                assert len(sums) == len(set(sums))
                for x in range(1, 3 * N + 3):
                    if x not in T.members:
                        assert T.psi(x) == brute_psi(I, x), ("singer", q, c, v, x)
    print("psi routine matches brute force for Bose q = 5, 7, 11 and Singer q = 5, 7 "
          "(identity + 3 random images each, every x in [1, 3N+2] off I); sets equal reachdense3.primitive_field's; "
          "brute force matches reachdense.ErdosTuran.psi at p = 7")


def find_red(kind, q):
    if kind == "bose":
        N = q * q - 1
        for A in range(1, 50):
            for B in range(1, 50):
                if pow((A * A + 4 * B) % q, (q - 1) // 2, q) != q - 1:
                    continue
                F = Field(q, [B, A])
                if all(not is_one(F.pow([0, 1], N // p)) for p in factor(N)):
                    return [B, A]
    else:
        N = q * q + q + 1
        gam = np.arange(q, dtype=np.int64)
        for r0 in range(1, 50):
            for r1 in range(0, 50):
                fv = (gam * gam % q * gam - r1 * gam - r0) % q
                if (fv == 0).any():
                    continue
                F = Field(q, [r0, r1, 0])
                g = F.pow([0, 1, 0], q - 1)
                if all(not is_one(F.pow(g, N // p)) for p in factor(N)):
                    return [r0, r1, 0]
    raise AssertionError


def run_job(job, ctx):
    kind, q, c, v, shifts = job
    m, M, T5o, T5f, padding, lower = ctx
    N = q * q - 1 if kind == "bose" else q * q + q + 1
    red = find_red(kind, q)
    fac = factor(N)
    T = Target(kind, q, red, c, v)
    out = [f"{kind} q={q} N={N}={'*'.join(f'{p}^{e}' if e > 1 else str(p) for p, e in sorted(fac.items()))} "
           f"red={red} image c={c} v={v}: |I|={T.npts} |I|/m={T.npts / m:.5f} max I={int(T.elems.max())}"]
    rows = []
    for t in shifts:
        mids = [x + t for x in padding]
        assert max(mids) <= M
        inside = [x for x in mids if x in T.members]
        both = sum(1 for a in lower if a + t in T.members and a + t + 1 in T.members)
        assert both <= 1  # Sidon: at most one unit pair inside I
        res = [T.psi(x, modN=True) for x in mids if x not in T.members]
        ps, pn = [r[0] for r in res], [r[1] for r in res]
        if kind == "bose":
            assert set(pn) <= {(q - 3) // 2, (q - 1) // 2, q - 1}  # ORBIT_REACH3 Lemma 1
        mean = sum(ps) / len(ps)
        rows.append((kind, c, v, t, len(inside), min(ps), max(ps), mean))
        out.append(f"  shift t={t}: middle sites in I={len(inside)}; psi over the other {len(ps)}: min={min(ps)} "
                   f"max={max(ps)} mean={mean:.1f} min/m={min(ps) / m:.4f}; above ordinary T5: "
                   f"{sum(1 for y in ps if y > T5o)}; above final T5: {sum(1 for y in ps if y > T5f)}; "
                   f"psi mod N in [{min(pn)}, {max(pn)}]; psi/psi_modN in [{min(a / b for a, b in res):.4f}, "
                   f"{max(a / b for a, b in res):.4f}]")
    return "\n".join(out) + "\n", rows


def main():
    t0 = time.time()
    check_small()
    level = 6
    m, host, target, lower, padding, marked, cutoff = orbit_host(level)
    M = m * m
    ell = level**2
    T5o = thresholds(ell, "ordinary")[4]
    T5f = thresholds(level, "final")[4]
    print(f"L={level} m={m} M={M} ell={ell} middle sites={len(padding)} P={len(lower)}; "
          f"ordinary T5={T5o}, final T5={T5f}")
    span_mid = max(padding) - min(padding)
    room = M - max(host)
    shifts = [0] + [room * k // 4 for k in range(1, 5)]
    print(f"middle band [{min(padding)}, {max(padding)}] width {span_mid} (width/M={span_mid / M:.5f})")
    rng = random.Random(530)
    jobs = []
    for kind, q in (("bose", 1679609), ("singer", 1679479)):
        N = q * q - 1 if kind == "bose" else q * q + q + 1
        assert N <= M and q >= -(-4 * m // 5)
        while True:
            c = rng.randrange(2, N)
            if gcd(c, N) == 1:
                break
        v = rng.randrange(N)
        jobs.append((kind, q, 1, 0, shifts))
        jobs.append((kind, q, c, v, shifts[:2]))
    ctx = (m, M, T5o, T5f, sorted(padding), lower)
    with Pool(min(4, len(jobs))) as pool:
        outs = pool.starmap(run_job, [(j, ctx) for j in jobs])
    rows = []
    for text, rws in outs:
        print(text, end="")
        rows += rws
    lo = min(r[5] for r in rows)
    print(f"overall min psi = {lo} = {lo / m:.4f} m over {len(rows)} (target, shift) rows")
    print(f"ALL CHECKS PASSED  ({time.time() - t0:.0f} s)", file=sys.stderr)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
