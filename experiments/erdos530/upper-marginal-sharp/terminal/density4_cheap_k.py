"""CHEAP versus RANDOM at RANDOM's first accepted P, L=6 ordinary, seed 1."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import density4_cheap as cheap
import density4_random as random_layout


def slot_bounds(H):
    """Finite lower and upper bounds from the two candidates in the paper."""
    S, w, k, P = (H[key] for key in ("S", "w", "k", "P"))
    c, size = H["cheap"]
    differences = [cheap.signed_differences(D) for D in H["labels"]]
    assert size == max(sum(e % c == 0 for e in E) for E in differences)
    positive = {e for E in differences for e in E if e > 0}
    assert len(positive) == 15 * k
    c0 = next(d for d in range(1, S + 2) if all(e % d for e in positive))
    def kth_prime(b):
        return cheap.noh6.primes_from(b, k)[-1]

    lower = max(2 * S + 1, c * kth_prime(w))
    upper = c0 * kth_prime(max(2 * w, (2 * S + c0) // c0))
    A = 31 * (k - 1) * (w - 1)
    if P > A:
        q = (P - 1) // A
        upper = min(upper, kth_prime(max(w, 2 * S + 1, (P + q - 1) // q)))
    slots = H["noh6"]["slots"]
    assert c <= c0 and lower <= max(slots) <= upper
    return c0, lower, upper


def replay_fixed(H):
    """Run RANDOM's search at this single candidate and its original seven replay orders."""
    exponent = (H["P"] // H["T"]).bit_length() - 1
    assert H["P"] == H["T"] << exponent
    with (patch.object(random_layout, "make_host", return_value=H),
          patch.object(random_layout, "HH_GRID", (H["hh"],)),
          patch.object(random_layout, "P_FIRST", exponent),
          patch.object(random_layout, "P_LAST", exponent + 1)):
        return random_layout.replay(6, "ordinary", H["k"])


def compare(k):
    reference = cheap.noh6.logged_random().get((6, k))
    if reference is None:
        # Larger k has no archived RANDOM row. Its own search determines both h and P.
        with patch.object(random_layout, "make_host", cheap.RANDOM_HOST):
            random_ratio = random_layout.replay(6, "ordinary", k)
        baseline = cheap.noh6.LAST["H"]
    else:
        baseline = cheap.RANDOM_HOST(6, "ordinary", k, 3, reference["P"], 1)
        random_ratio = replay_fixed(baseline)
        assert max(baseline["host"]) == reference["M"]
        assert len(baseline["rows"]) == reference["t"]
        assert round(random_ratio, 4) == reference["ratio"]

    H = cheap.make_host(6, "ordinary", k, baseline["hh"], baseline["P"], 1)
    assert H["labels"] == baseline["labels"]
    assert len(H["rows"]) == len(baseline["rows"]) == k * H["w"]
    pairs = cheap.check_host_pairs(H)
    c0, lower, upper = slot_bounds(H)
    slots = H["noh6"]["slots"]
    slot_ratio = Fraction(max(slots), H["S"] + H["w"])
    c, size = H["cheap"]
    print(f"CHEAP k={k} P={H['P']} S={H['S']} w={H['w']} c={c} m_c={size} c0={c0} "
          f"slots={slots} h6=0 on {pairs} wheel pairs", flush=True)
    print(f"  {lower} <= max_slot={max(slots)} <= {upper}; "
          f"max_slot/(S+w)={slot_ratio} ({float(slot_ratio):.6f})", flush=True)
    V = random_layout.thresholds(6, "ordinary")[4]
    cheap_ratio = len(H["rows"]) / (max(H["host"]) * V) ** (1 / 3)
    try:
        replay_ratio = replay_fixed(H)
    except RuntimeError as exc:
        if exc.args != ("no layout found",):
            raise
        ref = random_layout.BlockRefiner(H, 6, "ordinary")
        bad, _ = random_layout.initial_loads(ref, H)
        if bad:
            loads = Counter(load for pair, load in bad)
            verdict = f"rejected; {len(bad)} wrong initial loads {dict(sorted(loads.items()))}"
        else:
            lex = ref.run("lex")
            assert not random_layout.lex_ok(H, lex) or random_layout.end_stats(lex, 6, "ordinary")[1] >= V
            verdict = "rejected by lex replay"
    else:
        assert cheap_ratio == replay_ratio
        verdict = "accepted on all seven orders"
    print(f"FIXED-P k={k} CHEAP {verdict}; t={len(H['rows'])} "
          f"CHEAP M={max(H['host'])} ratio={cheap_ratio:.6f}; "
          f"RANDOM M={max(baseline['host'])} ratio={random_ratio:.6f}", flush=True)


if __name__ == "__main__":
    for pools in ([int(sys.argv[1])] if len(sys.argv) == 2 else (2, 4, 8)):
        compare(pools)
