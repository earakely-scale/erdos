"""Detection test for threshold mode (S7threshold.md): on cached graphs, a seeded
threshold T = (exact max) - 1 must report exactly the cached maximum, and T = max
must report no tail above it.

    python3 -IB s7_threshold_test.py BINARY [GRAPH6 ...]

The exact values come from logs/s7_graphs11.jsonl (which also holds the n <= 9
runs).  For every chunk j/k of every graph:
  * T = max - 1: the run reports above=1 iff the cached chunk maximum is the graph
    maximum, and then its `scaled` equals the cached value; the reported order is
    confirmed by the C `evaluate` mode (bsum * 2^|I| = scaled) and by the direct
    Python evaluation that survey uses;
  * T = max: the run reports above=0.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import s7_graphs as S  # noqa: E402

if not __debug__:
    raise SystemExit("This checker requires assertions")

# C5 (max B = 9/4), C7, two n = 9 graphs, and n = 11 graphs with 1 and 2 chunks.
DEFAULT = ["DLo", "F@Ue?", "H??HmRo", "H??GnRo", "J???W_`PSp?", "J??[@@@IIe?",
           "J??W?QQWrE?", "J???Wwkof_?"]


def decode(g6):
    n = ord(g6[0]) - 63
    bits = [((ord(c) - 63) >> (5 - b)) & 1 for c in g6[1:] for b in range(6)]
    adj, k = [0] * n, 0
    for j in range(1, n):
        for i in range(j):
            if bits[k]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            k += 1
    assert S.graph6(adj) == g6, (S.graph6(adj), g6)
    return adj


def evaluate_order(binary, adj, order, i):
    """bsum for I = i from the C evaluate mode, vertex order 0..n-1."""
    n = len(adj)
    data = " ".join(map(str, order)) + " " + " ".join(map(str, range(n))) + "\n"
    pairs = S.run(binary, "evaluate", adj, data).split()
    assert len(pairs) == 2 << n
    return int(pairs[2 * i + 1])


def main():
    binary = Path(sys.argv[1]).resolve()
    names = sys.argv[2:] or DEFAULT
    cache = {}
    for line in (HERE / "logs" / "s7_graphs11.jsonl").read_text().splitlines():
        record = json.loads(line)
        cache[record["key"]] = record["result"]
    maxima = set()
    for g6 in names:
        adj = decode(g6)
        n, m = len(adj), len(S.edges(adj))
        reps, _, _ = S.pattern_orbits(adj)
        k = min(S.chunks_for(m), len(reps))
        exact = [cache[f"{g6} {j}/{k}"] for j in range(k)]
        assert all(int(r["denom"]) == 1 << n for r in exact)
        top = max(int(r["scaled"]) for r in exact)
        maxima.add(Fraction(top, 1 << n))
        found = []
        for j in range(k):
            part = reps[j::k]
            low = S.run_chunk(binary, adj, part, None, None, top - 1)
            at = S.run_chunk(binary, adj, part, None, None, top)
            cached = int(exact[j]["scaled"])
            assert at["above"] == "0", (g6, j, at)
            assert low["above"] == ("1" if cached == top else "0"), (g6, j, low)
            if low["above"] == "1":
                assert int(low["scaled"]) == cached
                value, i, order, _ = S.check_witness(adj, n, low)
                bsum = evaluate_order(binary, adj, order, i)
                assert bsum << i.bit_count() == cached, (g6, j, bsum)
                found.append((j, i, order))
            print(f"  {g6} {j}/{k}: cached {cached}/{1 << n}; T={top - 1}: above="
                  f"{low['above']} scaled={low.get('scaled', '-')} nodes={low['nodes']};"
                  f" T={top}: above={at['above']} nodes={at['nodes']}"
                  f" (exact nodes {exact[j]['nodes']})", flush=True)
        assert found
        print(f"{g6} n={n} m={m} chunks={k}: max B = {Fraction(top, 1 << n)}"
              f" found at T = max - 1 in chunks {[j for j, _, _ in found]}"
              f" (evaluate confirms I={found[0][1]} order={list(found[0][2])});"
              f" none above at T = max. PASS", flush=True)
    assert len(names) >= 5 and maxima - {Fraction(2)}, maxima
    print(f"detection test: {len(names)} graphs, maxima {sorted(map(str, maxima))}, PASS")


if __name__ == "__main__":
    main()
