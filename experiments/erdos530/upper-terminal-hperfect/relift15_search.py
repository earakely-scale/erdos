"""Min-conflicts lift search for the re-lifting cases relift15.py leaves undecided (REACHDENSE15 §3).

Usage: python3 -B relift15_search.py Bfile image_index mark_index [passes] [walk_steps] [witness_out]
Starts from eps = 0 (identity lift) and repeatedly flips any free double residue whose flip lowers the number
of mod-N conflicts with y that hold in Z (first-improvement, fixed order, deterministic). Then deletes one
non-mark element of every remaining holding conflict (greedy hitting set). Reports the final |I| against
ceil(4m/5); a final count <= slack would be a 5-mark re-lifted witness. [heuristic search, not an optimum]
"""
import sys
from collections import Counter

import numpy as np

sys.path.insert(0, ".")
import reachmob  # noqa: E402
import relift15  # noqa: E402

if not __debug__:
    raise RuntimeError("run with assertions enabled")


def search(y, cons, free, xb, prot, slack, passes, walk, out_file=None):
    n = len(free)
    eps = np.zeros(n, np.int8)
    inc = [[] for _ in range(n)]
    for j, (coef, t) in enumerate(cons):
        for k in coef:
            if free[k]:
                inc[k].append(j)

    def holds(j):
        coef, t = cons[j]
        return sum(cf * int(eps[k]) for k, cf in coef.items()) == t

    h = np.array([holds(j) for j in range(len(cons))], bool)
    print(f"  y={y}: start holding {int(h.sum())}, slack {slack}")
    fr = np.flatnonzero(free).tolist()
    for it in range(passes):
        flips = 0
        for k in fr:
            js = inc[k]
            if not js:
                continue
            before = sum(h[j] for j in js)
            eps[k] ^= 1
            after = [holds(j) for j in js]
            if sum(after) < before:
                for j, a in zip(js, after):
                    h[j] = a
                flips += 1
            else:
                eps[k] ^= 1
        print(f"    pass {it + 1}: flips {flips}, holding {int(h.sum())}, lifted {int(eps.sum())}")
        if flips == 0:
            break
    # WalkSAT phase: pick a random holding conflict, flip its free element with the best net change
    # (noise 0.2: a random one), keep the best assignment seen. Seeded, deterministic.
    rng = np.random.default_rng(1)
    best, beps = int(h.sum()), eps.copy()
    cur = best
    holding = set(np.flatnonzero(h).tolist())
    for step in range(walk):
        if not holding:
            break
        j = list(holding)[rng.integers(len(holding))] if step % 1000 == 0 or len(holding) < 10 else holding.pop()
        holding.add(j)
        ks = [k for k in cons[j][0] if free[k]]
        if not ks:
            holding.discard(j)  # forced: cannot be broken by lifting
            continue
        scores = []
        for k in ks:
            eps[k] ^= 1
            after = [holds(i) for i in inc[k]]
            eps[k] ^= 1
            scores.append(sum(after) - sum(h[i] for i in inc[k]))
        k = ks[int(rng.integers(len(ks)))] if rng.random() < 0.2 else ks[int(np.argmin(scores))]
        eps[k] ^= 1
        for i in inc[k]:
            a = holds(i)
            cur += int(a) - int(h[i])
            h[i] = a
            if a:
                holding.add(i)
            else:
                holding.discard(i)
        if cur < best:
            best, beps = cur, eps.copy()
        if (step + 1) % 200000 == 0:
            print(f"    walk {step + 1}: holding {cur}, best {best}")
    eps[:] = beps
    h = np.array([holds(j) for j in range(len(cons))], bool)
    print(f"    after walk: holding {int(h.sum())}")
    hold = [cons[j][0] for j in np.flatnonzero(h)]
    freq = Counter(k for coef in hold for k in coef if xb[k] not in prot)
    removed = set()
    for coef in hold:
        if removed & set(coef):
            continue
        removed.add(max((k for k in coef if xb[k] not in prot), key=lambda k: freq[k]))
    q = len(free)
    size = q - len(removed) + 1
    if out_file and len(removed) <= slack:
        final = sorted([xb[k] + int(eps[k]) * (q * q - 1) for k in range(q) if k not in removed] + [y])
        assert len(set(final)) == len(final) == size
        import hashlib
        txt = "".join(f"{x}\n" for x in final)
        open(out_file, "w").write(txt)
        print(f"    wrote the witness: {len(final)} integers, max {final[-1]}, "
              f"sha256 {hashlib.sha256(txt.encode()).hexdigest()}")
    print(f"    greedy deletions {len(removed)} vs slack {slack}: |I| = {size} -> "
          f"{'WITNESS CANDIDATE' if len(removed) <= slack else 'no witness from this search'}")


def main():
    Bset = np.array([int(s) for s in open(sys.argv[1])], dtype=np.int64)
    i, a = int(sys.argv[2]), int(sys.argv[3])
    passes = int(sys.argv[4]) if len(sys.argv) > 4 else 20
    walk = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    q = relift15.Q
    _, I8, X, _, ell, _ = reachmob.make_row(3, True)
    m, M = ell**4, ell**8
    need = -(-4 * m // 5)
    marks = sorted(I8)
    beta = relift15.betas(Bset, q)
    c, v = relift15.IMAGES[i]
    relift15.run_image(c, v, Bset, beta, marks, X, M, need, q,
                       hook=lambda *z: search(*z, passes, walk, sys.argv[6] if len(sys.argv) > 6 else None), only=marks[a])


if __name__ == "__main__":
    main()
