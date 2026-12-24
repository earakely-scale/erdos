"""REACHIND13 (Erdos #530, BOUND P5r, t-71d0d8ba18): REACHIND12 section 4 [open].

  1. s_c in closed form.  Under (H), (Z-free) and REACHIND_N2 (the recorded set is Sidon, so REACHIND8's (N2) is
     vacuous), every R-stray through rec(c_i) is REACHIND8's (N1) pattern: one core-or-pad site z from an explicit
     list Z_i of at most two values and one site of rec(c_{2i}).  So
         s_{c_i} = [2i <= K and c_{2i} not in Q*_{>c_i}] * |Z_i n (X u P)|      (in particular s_c <= 2).
     Checked here, for every core and every T in [l^2 - max mu - 1, l^2], against an exact enumeration of all
     four-sets through rec(c) (each four-set {f, g, y, w} found from y over C, w fixed by one of 3 partitions),
     and, via Theorem B's greedy Q*, against the exact s_c at c's turn.
  2. Theorem C's necessary condition: if Q* is mixed and (G2*) holds then single_c + mu_q - b_q + s_q >= R + sigma_P
     for all c not in Q*, q in Q*.  Gamma = max_{c != q} (single_c + mu_q + s^o_q) < R rules out every mixed Q* at every
     T; Corollary D: Gamma <= max_kind r + mu_max + 2.  Checked on both active rows, all 41 in-scope sweep cores and
     the reordered row; on every mixed (core, T) the exact greedy Q* is evaluated and P** - sigma_P >= l^2 asserted.
  3. The greedy Q* and the exact s_c at T = 675 match the refiner's queries recorded in reachind12.log (4 runs).

Imports induced_term, reachind, reachind10, reachind12 unchanged.  Deterministic; refuses to run without assertions.
"""
import re
import sys
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("run with assertions enabled")
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / "upper-marginal-sharp" / "terminal")]
import induced_term as it
from reachind import active_layout
from reachind10 import sweep
from reachind12 import classes, in_scope, down_closed, ELL, M, T4

L2 = ELL ** 2


def z_values(i, labels):
    """REACHIND8 (N1): the core values z (rho coordinates = true coordinates on X u P) for queried c_i, deep index 2i."""
    K = len(labels)
    if 2 * i > K:
        return []
    (ki, vi), (kj, vj) = labels[i - 1], labels[2 * i - 1]
    a, b = 7 ** i, 7 ** (2 * i)
    if ki == "R":
        out = [vi + 2 * a - b]
        out.append(vi + 2 * a - b + vj if kj == "T" else b + vj - 2 * a - vi)
    else:
        out = [b - 2 * a + vi]
        if kj == "T":
            out.append(b - 2 * a + vi - vj)
    return out


def analyse(tag, X, labels, T, logged=None):
    K = len(labels)
    cls, lab, x, single, mu = classes(X, labels)
    C, I, rec, pads, _, shift, dummy = active_layout(X, labels, T, M)
    Cs = set(C)
    owner = {v: c for c, p in rec.items() for v in p}
    idx = {c: i for i, c in enumerate(labels, 1)}
    m = {c: len(pads[c]) for c in labels}
    D = {c: x[c] + m[c] for c in labels}
    XP = set(X) | {v for c in labels for p in pads[c] for v in p}
    # exact four-sets through rec(c)
    strays = {}
    for c in labels:
        f, g = rec[c]
        found = set()
        for y in C:
            for w in (f + g - y, f + y - g, g + y - f):
                S = frozenset((f, g, y, w))
                if w in Cs and len(S) == 4:
                    found.add(S)
        st = [S for S in found if len({owner[v] for v in S if v in owner}) > 1]
        assert len(found) == D[c] + len(st), "rec(c) load = D_c + R-strays"
        strays[c] = st
        # closed form: every R-stray is an (N1) pattern with deep index 2i and one core/pad site in Z_i
        i = idx[c]
        Z = [z for z in z_values(i, labels) if z in XP]
        assert len(st) == len(Z), (tag, T, i, len(st), Z)
        for S in st:
            others = {idx[owner[v]] for v in S if v in owner} - {i}
            assert others == {2 * i} and len([v for v in S if v not in owner]) == 1, "pattern (N1), index 2i"
            assert next(v for v in S if v not in owner) in Z
    # Theorem B's greedy Q*, with the exact s_c and with the closed form
    Q, removed = [], set()
    s_exact, s_form, live = {}, {}, {}
    for c in labels[::-1]:
        b = sum(1 for e in cls[c] if any(d in Q for d in it.rels(*sorted(e), labels)))
        s_exact[c] = sum(1 for S in strays[c] if not S & removed)
        i = idx[c]
        s_form[c] = (len([z for z in z_values(i, labels) if z in XP])
                     if 2 * i <= K and labels[2 * i - 1] not in Q else 0)
        assert s_exact[c] == s_form[c] <= 2, "closed form for s_c"
        live[c] = D[c] - b + s_exact[c]
        if live[c] >= L2:
            Q.append(c)
            removed |= set(rec[c])
    Xl = sorted(X)
    rs = max(Counter(u + v for u, v in combinations(Xl, 2)).values())
    rd = max(Counter(v - u for u, v in combinations(Xl, 2)).values())
    R = rs + rd
    s0 = {c: len([z for z in z_values(idx[c], labels) if z in XP]) for c in labels}
    Gamma = max(single[c] + mu[q] + s0[q] for c in labels for q in labels if c != q)
    rk = max(rs if k == "R" else rd for k, _ in labels)
    assert all(single[c] <= (rs if c[0] == "R" else rd) for c in labels)
    assert Gamma <= rk + max(mu.values()) + 2, "Corollary D"
    mixed = 0 < len(Q) < K
    bQ = {c: sum(1 for e in cls[c] if any(d in Q for d in it.rels(*sorted(e), labels))) for c in labels}
    Pxx = max([2] + [D[c] - bQ[c] for c in labels if c not in Q] +
              [R - 2 + sum(m[c] + 1 for c in it.rels(u, v, labels) if c not in Q) for u, v in combinations(Xl, 2)])
    if mixed:
        k = L2 - T
        assert 1 <= min(x.values()) and max(x.values()) <= T, "(X-small)"
        for q in Q:
            assert live[q] >= L2 and k <= mu[q] + s_exact[q], "(C1)"
        assert Gamma < R and Pxx >= L2, "Theorem C: (G2*) fails for every mixed Q*"
    if logged is not None:
        assert [idx[c] for c in Q] == logged, ("refiner queries in reachind12.log", Q, logged)
    return dict(Q=[idx[c] for c in Q], mixed=mixed, R=R, rs=rs, rd=rd, Gamma=Gamma, Pxx=Pxx,
                sx=[s_exact[c] for c in labels], s0=[s0[c] for c in labels], strays=[len(strays[c]) for c in labels],
                single=[single[c] for c in labels], mu=[mu[c] for c in labels], live=[live[c] for c in labels])


def main():
    t0 = time.time()
    print("# REACHIND13 (t-71d0d8ba18): closed-form s_c and Theorem C on the in-scope cores, l = 26 (T4 = 676)")
    print("1. every core (2 rows, 41 sweep cores, reordered row), every T in [l^2 - max mu - 1, l^2]")
    log = (HERE / "reachind12.log").read_text().splitlines()
    logged = {}
    for j, line in enumerate(log):
        mm = re.match(r"  ((?:active |reordered )?\S+ F\(\d+,\d+\)) T=(\d+): .*", line)
        if mm and j + 1 < len(log):
            q = re.search(r"refiner queries \[([\d, ]*)\]", log[j + 1])
            logged[(mm.group(1), int(mm.group(2)))] = [int(t) for t in q.group(1).split(",")]
    assert len(logged) == 4, logged
    cores = [(f"active {n} F({a},{b})", sorted(s), l) for n, a, b, s, l in it.rows()]
    cores += [(tag, X, l) for tag, X, l in sweep() if in_scope(X, l)]
    assert len(cores) == 2 + 41
    n, a, b, s, l = next(it.rows())
    cores.append(("reordered INDUCED_B F(5,15)", sorted(s), [l[0], l[2], l[1], l[3]]))
    tally, nruns, nmixed, used = Counter(), 0, 0, set()
    margin, mixed_runs = [], []
    for tag, X, labels in cores:
        _, _, x, single, mu = classes(X, labels)
        for T in range(T4 - max(mu.values()) - 1, T4 + 1):
            key = (tag, T)
            r = analyse(tag, X, labels, T, logged.get(key))
            used |= {key} & set(logged)
            nruns += 1
            nmixed += r["mixed"]
            tally[(tuple(r["strays"]), tuple(r["sx"]))] += 1
            if r["mixed"]:
                margin.append(r["R"] - r["Gamma"])
            show = tag.startswith(("active", "reordered")) or tag.endswith(("F(5,5)", "F(7,7)"))
            if r["mixed"]:
                mixed_runs.append((tag, X, labels, T, r))
            if show:
                print(f"  {tag} T={T}: single={r['single']} mu={r['mu']} r_s={r['rs']} r_d={r['rd']} R={r['R']} "
                      f"R-strays through rec={r['strays']} |Z_i n (X u P)|={r['s0']} greedy Q*={r['Q']} "
                      f"exact s_c at its turn={r['sx']} (= closed form) live={r['live']} "
                      f"{'MIXED: Gamma=%d < R, P**-sigma_P=%d >= 676' % (r['Gamma'], r['Pxx']) if r['mixed'] else ''}"
                      f"{' [matches reachind12.log]' if key in logged else ''}")
    assert used == set(logged), "every reachind12.log run checked"
    print(f"  (core, T) runs: {nruns}; mixed Q*: {nmixed}; R - Gamma on mixed runs: min {min(margin)} max {max(margin)}")
    print(f"  (R-strays through rec, exact s_c at turn) tally: {dict(sorted(tally.items()))}")
    print("  all mixed-Q* runs (tag, T, Q(T) = {c : D_c >= l^2}, greedy Q*, R - Gamma):")
    for tag, X, labels, T, r in mixed_runs:
        _, _, x, single, mu = classes(X, labels)
        QT = [i for i, c in enumerate(labels, 1) if T + mu[c] >= T4]
        print(f"    {tag} T={T}: Q(T)={QT} Q*={r['Q']} s={r['sx']} R-Gamma={r['R'] - r['Gamma']}")
    new = [(tag, X, labels, T) for tag, X, labels, T, r in mixed_runs if not any(classes(X, labels)[4].values())]
    print(f"  mixed Q* with mu = 0 (Q(T) empty, lifted by an R-stray alone): {len(new)}")
    print("2. exact run of the first such case with the unchanged refiner (reachind12.exact)")
    from reachind12 import exact
    tag, X, labels, T = new[0]
    rr = exact(tag, X, labels, T)
    assert [labels.index(c) + 1 for c in rr["Qr"]] == analyse(tag, X, labels, T)["Q"] == [1]
    assert rr["bad"], "Q* = {c_1} violates (N1): an edge on a recorded site"
    print("3. exact run at the bottom endpoint T = l^2 - max mu - 1 = 674 of the active INDUCED_B row (Q(T) empty)")
    tag, X, labels, T, r = mixed_runs[0]
    assert tag == "active INDUCED_B F(5,15)" and T == T4 - 2 and r["Q"] == [1]
    rr = exact(tag, X, labels, T)
    assert [labels.index(c) + 1 for c in rr["Qr"]] == [1] and rr["bad"], "not idle: c_1 lifted by its 2 R-strays"
    print("ALL CHECKS PASSED")
    print(f"done in {time.time() - t0:.0f} s", file=sys.stderr)


if __name__ == "__main__":
    main()
