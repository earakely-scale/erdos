"""REACHIND5 (Erdos #530, BOUND P5i, t-b195715473): REACHIND3's criterion (2) on every F(a,b) final-table host
with L(a,b) <= 10, for both INDUCED_TERM2 placements (INDUCED_B; INDUCED5 with b >= 7), odd 5 <= a <= b.

Step 1 (completeness): a pair can have L(a,b) <= 10 only if, at some 4 <= L <= 10, the necessary conditions
  N1  R_lb < 16 L^2  and  (n-1) R_lb < 3072 L^3,
  N2  4 (B_lb * 2 h_lb + Lam) < A = L^16 // (4 * 5^(K-1)),
hold, where R_lb <= R is an explicit lower bound (REACHIND5.md sec. 2), B_lb = 4(n + Lam) + 1 <= B and
h_lb = 2 m_lb (m_lb - 1) + 1 <= h with m_lb = max(0, K * 16 L^2 - (n + 2)) <= m.  N1 bounds n, so the candidate set
is finite and enumerated in full.
Step 2 (exact): on every candidate we compute n, R (big-int products), x_c, single_c (edge labels of F(a,b) on
the placement, = INDUCED_TERM2's single_c), the pads' H exactly as induced_term2.plan places them, and the least
L <= 10 satisfying condition (1), or none.  Sanity: on every pair with n <= NCHK the result equals
induced_term2.level / plan (unchanged).
Step 3: criterion (2) at every level L(a,b) <= L <= 10:  R + 32 L^2 < L^4  and
(n-1)(R-2) + 6 Delta (16 L^2 + 1) < 3 L^6; also D_c = x_c + m_c vs L^4 (Q).
Run (from this directory):  python3 -B reachind5.py > reachind5.log
Imports induced_term2, reachind3, induced (and through them induced_b, induced5) unchanged; nothing copied.
Standard library (numpy/scipy load only through induced_term2's imports); deterministic; timings on stderr.
"""
import sys
import time
from array import array
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
from induced import family
import induced_term2 as it2
import reachind3

LMAX = 10
NCHK = 60


def lam_K(name, a, b):
    """Largest label value and number of labels, closed form (asserted against induced_term2.row)."""
    if name == "INDUCED_B":
        mp = (b - 1) // 2
        return (3 * mp + 2) * a + 2, 4
    return 13, 3


def R_lb(name, a, b):
    """INDUCED_B: r_s >= (b-3)/2 (pairs (i a, first_sum - i a)), r_d >= a (run high..high+a).
    INDUCED5: r_d >= n - 10 (same offset in consecutive layers), r_s >= s + 1 = (b-3)/2 (columns 0 and 5,
    layers -s..0, pairs (13j, 13j' + 5) with j + j' = -s)."""
    if name == "INDUCED_B":
        return (b - 3) // 2 + a
    return (a + b + 2) - 10 + (b - 3) // 2


def necessary(name, a, b, L):
    n = a + b + 2
    Lam, K = lam_K(name, a, b)
    T4, T5 = 16 * L * L, 1024 * L ** 3
    R = R_lb(name, a, b)
    if not (3 < L and R < T4 and (n - 1) * R < 3 * T5):
        return False
    m = max(0, K * T4 - (n + 2))
    h = 2 * m * (m - 1) + 1 if m >= 1 else 0
    A = L ** 16 // (4 * 5 ** (K - 1))
    return 4 * ((4 * (n + Lam) + 1) * 2 * h + Lam) < A


def digits(v, length):
    arr = array("H")
    arr.frombytes(v.to_bytes(2 * length, "little"))
    if sys.byteorder != "little":
        arr.byteswap()
    return arr


def mults(X):
    """(r_s, r_d) exactly: S[k] = 2 #{pairs with sum k} + [k/2 in X], so r_s = max S // 2."""
    W = max(X)
    assert min(X) >= 1 and len(X) < 2 ** 15
    bp, bq = bytearray(2 * W + 2), bytearray(2 * W + 2)
    for x in X:
        bp[2 * x] = 1
        bq[2 * (W - x)] = 1
    P, Q = int.from_bytes(bp, "little"), int.from_bytes(bq, "little")
    S = digits(P * P, 2 * W + 1)
    D = digits(P * Q, 2 * W + 1)
    return max(S) // 2, max(D[W + 1:])


def carried(u, v, labels):
    return [c for c in labels if (c[0] == "R" and u + v == c[1]) or (c[0] == "T" and abs(u - v) == c[1])]


def pads_H(single, labels, L, W, Lam):
    """m_c, m and H exactly as induced_term2.plan places the pads (indices assigned in label order)."""
    T4 = 16 * L * L
    need = [max(0, T4 - single[c]) for c in labels]
    m = sum(need)
    t = it2.indices(m)
    B = 4 * (W + Lam) + 1
    H, pos = W, 0
    for c, k in zip(labels, need):
        for u in t[pos:pos + k]:
            H = max(H, B * u + (c[1] if c[0] == "T" else 0), abs(c[1] - B * u))
        pos += k
    return need, m, H


def exact(name, a, b):
    sites, labels = it2.row(name, a, b)
    adj, _ = family(a, b)
    n = len(adj)
    assert len(sites) == n == a + b + 2 and len(set(sites)) == n
    Lam, K = lam_K(name, a, b)
    assert Lam == max(c[1] for c in labels) and K == len(labels)
    edges = []
    for i in range(n):
        v = adj[i] >> (i + 1)
        while v:
            low = v & -v
            edges.append((i, i + low.bit_length()))
            v ^= low
    assert len(edges) == n + 2
    deg = [x.bit_count() for x in adj]
    Delta = max(deg)
    assert Delta == 3
    x = {c: 0 for c in labels}
    single = {c: 0 for c in labels}
    for i, j in edges:
        cs = carried(sites[i], sites[j], labels)
        assert cs, "G[X] = F(a,b): every edge carries a label"
        for c in cs:
            x[c] += 1
        if len(cs) == 1:
            single[cs[0]] += 1
    rs, rd = mults(sites)
    R = rs + rd
    assert R >= R_lb(name, a, b) and R >= max(x.values()) + 1
    W = max(map(abs, sites))
    out = dict(n=n, R=R, rs=rs, rd=rd, Delta=Delta, x=[x[c] for c in labels], single=[single[c] for c in labels],
               W=W, Lam=Lam, K=K, L=None, labels=labels)
    for L in range(4, LMAX + 1):
        T1, T4, T5 = L, 16 * L * L, 1024 * L ** 3
        if not (Delta < T1 and R < T4 and (n - 1) * R < 3 * T5):
            continue
        need, m, H = pads_H(single, labels, L, W, Lam)
        A = L ** 16 // (4 * 5 ** (K - 1))
        if 4 * (H + Lam) < A:
            out.update(L=L, m=m, H=H, need=need)
            return out
    return out


def crit2(n, R, Delta, L):
    c1 = R + 32 * L * L
    c2 = (n - 1) * (R - 2) + 6 * Delta * (16 * L * L + 1)
    return c1 < L ** 4, c2 < 3 * L ** 6, c1, c2


def n1_at_10(name, a, b):
    n = a + b + 2
    R = R_lb(name, a, b)
    return R < 16 * LMAX ** 2 and (n - 1) * R < 3 * 1024 * LMAX ** 3


def candidates(name):
    """All odd 5 <= a <= b (INDUCED5: b >= 7) passing N1 and N2 at some L <= 10; N1 at L = 10 is monotone in b
    and in a (R_lb, n increase), which bounds the loops."""
    out, scanned = [], 0
    a = 5
    while n1_at_10(name, a, max(a, 7)):
        b = max(a, 7 if name == "INDUCED5" else 5)
        while n1_at_10(name, a, b):
            scanned += 1
            if any(necessary(name, a, b, L) for L in range(4, LMAX + 1)):
                out.append((a, b))
            b += 2
        a += 2
    return out, scanned


def main():
    t0 = time.time()
    print("# REACHIND5 (t-b195715473): criterion (2) on every F(a,b) final-table host with L(a,b) <= 10")
    total = total_bad = 0
    for name in ("INDUCED_B", "INDUCED5"):
        cand, scanned = candidates(name)
        print(f"{name}: N1 at L=10 leaves {scanned} odd pairs; N1+N2 at some L<=10 leave {len(cand)} candidates "
              f"(max a+b = {max(a + b for a, b in cand)})", flush=True)
        rows = []
        for a, b in cand:
            e = exact(name, a, b)
            if e["L"] is not None:
                assert necessary(name, a, b, e["L"]) and e["L"] <= it2.closed_form(a, b, "final")
                rows.append((a, b, e))
            if e["n"] <= NCHK:
                sites, labels = it2.row(name, a, b)
                L2, R2, P2 = it2.level(sorted(sites), labels, 3, "final")
                assert R2 == e["R"] and (L2 == e["L"] if L2 <= LMAX else e["L"] is None), (a, b, L2, e["L"])
                if L2 <= LMAX:
                    assert P2["H"] == e["H"] and [P2["need"][c] for c in labels] == e["need"]
        print(f"{name}: {len(rows)} pairs with L(a,b) <= {LMAX}", flush=True)
        # REACHIND3's two final-table rows are in the set, at the levels of its table (L = 9 and 7)
        got = {(a, b): e["L"] for a, b, e in rows}
        for (nm, a, b, table) in reachind3.LOGGED_C:
            if nm == name and table == "final":
                assert got[(a, b)] == {"INDUCED_B": 9, "INDUCED5": 7}[name]
        byL = {}
        for a, b, e in rows:
            byL.setdefault(e["L"], []).append((a, b, e))
        for L in sorted(byL):
            rs = byL[L]
            bad = []
            for a, b, e in rs:
                fails = [L2 for L2 in range(L, LMAX + 1) if not all(crit2(e["n"], e["R"], e["Delta"], L2)[:2])]
                if fails:
                    assert fails == list(range(L, fails[-1] + 1)), "criterion (2) is monotone in L"
                    bad.append((a, b, fails, e))
            print(f"  L(a,b)={L}: {len(rs)} pairs, a+b in [{min(a + b for a, b, _ in rs)}, "
                  f"{max(a + b for a, b, _ in rs)}], max (n-1)R {max((e['n'] - 1) * e['R'] for *_, e in rs)}; "
                  f"pairs failing (2) at L(a,b): {len(bad)}", flush=True)
            for a, b, fails, e in bad:
                L2 = fails[0]
                ok1, ok2, c1, c2 = crit2(e["n"], e["R"], e["Delta"], L2)
                Dc = [xc + mc for xc, mc in zip(e["x"], e["need"])]
                assert max(Dc) < L2 ** 4 and ok1 and not ok2
                print(f"    FAIL {name} F({a},{b}) n={e['n']} R={e['R']} fails clause 2 at L={fails}: "
                      f"{c2} >= {3 * L2 ** 6}; clause 1 ok ({c1} < {L2 ** 4}); D_c={Dc} < L^4; "
                      f"(2) holds at L={fails[-1] + 1}..{LMAX}")
            total_bad += len(bad)
            total += len(rs)
    print(f"SUMMARY: {total} (placement, pair) hosts with L(a,b) <= {LMAX}; criterion (2) holds at L(a,b) on "
          f"{total - total_bad}, fails (clause 2 only, Q empty) on {total_bad}")
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
