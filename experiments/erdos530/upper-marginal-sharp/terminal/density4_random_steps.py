"""DENSITY4_RANDOM's k >= 2 replays under DENSITY4_STEPS's prime helper steps and DENSITY4_WR's
position-independent omega (Erdős #530, BOUND part P6y; see DENSITY4_RANDOM_STEPS.md).

density4_random.py, density4_wr.py, density4_steps.py and density4_random_wr.py are imported
unchanged. At runtime this script replaces density4_random.make_host / make_pool by adapters that
build, for every host, exactly DENSITY4_STEPS's layout:

  * each pool is first drawn by density4_wr.make_pool_fixed from make_host's random stream
    (so rulers and wheel positions are the WR / RANDOM ones);
  * its helper step is then the STEPS rule: the least prime > max(S_j, max B) not used by
    pools 0..j-1 (asserted equal to density4_steps.new_steps and to be distinct primes);
  * its record region is redrawn with that step from Random("density4_steps:logged L=.. .. k=..")
    and a fresh target-difference set per host, as density4_steps.restep does; omega and the
    reserved width follow WR's rule (omega = max(slot*(P-1)+S, rho) + rho + 1).

For every logged k >= 2 row of density4_random.log it
  1. builds the host at the logged (hh, P, seed=1) and asserts that every pool equals
     density4_steps.restep(density4_wr.layout_logged(...)) (step, A, region, omega, wheel, width)
     and that rulers and positions equal those of the RANDOM_WR (fixed omega) host;
  2. runs density4_random.replay unchanged (every assertion: initial loads, lex/revlex/5 seeded
     orders, component structure, edge origins, wheel certificates, end loads), with search patched
     to try the logged (hh, P) first and, if it fails there, P upward on DENSITY4_RANDOM's grid
     P = T*2^i (same hh), printing every failed P;
  3. prints old (density4_random_wr.log, RANDOM_WR) vs new t, M, t/(MV)^(1/3) computed from the
     integers, max initial loads per class, edge_free and max end vertex load.

Run: python3 -IB density4_random_steps.py > density4_random_steps.log   (times go to stderr)
"""
import contextlib
import io
from pathlib import Path
from random import Random
import re
import sys
import time
if not __debug__: raise RuntimeError("run with assertions enabled")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE)]
import density4_random as d4
import density4_wr as wr
import density4_steps as ds
import density4_random_wr as rwr
from density4_random import thresholds, draw_region, WHEEL_EDGES

ORIG_MAKE_HOST = d4.make_host
ORIG_MAKE_POOL = d4.make_pool
STATE = {}


def make_host_steps(level, table, k, hh, P, seed):
    """make_host with a fresh STEPS state (used primes, region stream, target differences)."""
    STATE.clear()
    STATE.update(primes=[], rng=Random(f"density4_steps:logged L={level} {table} k={k}"),
                 tused=set(), pools=[])
    d4.make_pool = make_pool_steps
    try:
        H = ORIG_MAKE_HOST(level, table, k, hh, P, seed)
    finally:
        d4.make_pool = ORIG_MAKE_POOL
    pools = STATE["pools"]
    assert len(pools) == k
    steps = [pl["step"] for pl in pools]
    assert steps == ds.new_steps(pools)
    assert len(set(steps)) == k and all(ds.is_prime(s) for s in steps)
    H["steps"] = steps
    H["pools_raw"] = pools
    return H


def make_pool_steps(rng, T, hh, P, S, used, tused):
    f = wr.make_pool_fixed(rng, T, hh, P, S, used, tused)     # main stream: ruler, positions
    D, S, slot, B, pos = f["D"], f["S"], f["slot"], f["B"], f["pos"]
    step = max(S, max(B)) + 1
    while not ds.is_prime(step) or step in STATE["primes"]:
        step += 1
    STATE["primes"].append(step)
    bw = S + 2 * step * max(B)
    Rr = 2 * bw + 1
    lengths = f["lengths"]
    assert lengths == [D[y] - D[x] for x, y in (tuple(sorted(e)) for e in WHEEL_EDGES)]
    A = draw_region(STATE["rng"], Rr, step * max(B), lengths, STATE["tused"])
    rho = Rr * max(A) + bw
    Wmax = slot * (P - 1) + S
    omega = max(Wmax, rho) + rho + 1
    c = step * max(B)
    marks, helpers, rows, kind, region = [], [], [], {}, []
    for e, d in enumerate(lengths):
        u = Rr * A[e] + c
        marks.append((u, u + d))
        kind[u] = kind[u + d] = ("record", e)
        region += [u - step * b for b in B] + [u + d + step * b for b in B]
        for j in range(1, hh + 1):
            pr = (u - step * B[j], u + d + step * B[j])
            helpers.append(pr)
            kind[pr[0]] = kind[pr[1]] = ("helper", e)
    wheel = []
    for p in pos:
        r = tuple(omega + slot * p + D[x] for x in range(6))
        rows.append(r)
        wheel += r
        for v in r:
            kind[v] = ("wheel", p)
    assert len(kind) == 2 * (len(marks) + len(helpers)) + 6 * len(rows)
    assert set(kind) == set(region) | set(wheel)
    assert max(region) <= rho < omega <= min(wheel)
    width = omega + Wmax
    assert max(kind) <= width
    STATE["pools"].append(dict(D=D, S=S, B=B, pos=pos, step=step, A=A, rho=rho, omega=omega,
                               region=region, wheel=wheel, width=width))
    return dict(D=D, S=S, pos=pos, marks=marks, helpers=helpers, rows=rows, kind=kind,
                width=width, w=f["w"])


def check_against_steps(level, table, k, hh, P, H):
    """The host's pools are density4_steps.restep of WR's logged layout, field by field."""
    old, _ = wr.layout_logged(level, table, k, hh, P)
    new = ds.restep(old, ds.new_steps(old), f"logged L={level} {table} k={k}")
    for a, b, o in zip(H["pools_raw"], new, old):
        for key in ("D", "S", "pos", "step", "A", "rho", "omega", "region", "wheel", "width"):
            assert a[key] == b[key], key
        assert a["D"] == o["D"] and a["pos"] == o["pos"]
    return [o["step"] for o in old]


def parse_wr_log():
    """RANDOM_WR (fixed omega, old steps) per row: P, t, M, max initial loads, lex edge_free/maxv."""
    out, cur = {}, None
    for line in (HERE / "density4_random_wr.log").read_text().splitlines():
        m = re.match(r"wr L=(\d+) table=(\w+) k=(\d+): logged hh=(\d+) P=(\d+)", line)
        if m:
            cur = (int(m.group(1)), m.group(2), int(m.group(3)))
            out[cur] = dict(hh=int(m.group(4)))
        elif "chosen:" in line:
            out[cur]["P"] = int(re.search(r" P=(\d+)", line).group(1))
        elif "max initial loads:" in line:
            out[cur]["mx"] = dict(x.split("=") for x in line.split("max initial loads:")[1].split(" (")[0].split())
        elif "order=lex:" in line:
            out[cur]["ef"] = re.search(r"edge_free=(\d+) max_end_vertex_load=(\d+)", line).groups()
        elif "RESULT" in line:
            m = re.search(r"RESULT .*?: t=(\d+) M=(\d+)", line)
            out[cur]["tM"] = (int(m.group(1)), int(m.group(2)))
    return out


def main():
    rows = rwr.parse_log()
    old_wr = parse_wr_log()
    summary = []
    d4.make_host = make_host_steps
    for (level, table, k), row in rows.items():
        if k < 2:
            continue
        t0 = time.time()
        T, V = thresholds(level, table)[3:]
        ch = row["chosen"]
        hh, P = int(ch["helpers/record"]), int(ch["P"])
        H = make_host_steps(level, table, k, hh, P, 1)
        old_steps = check_against_steps(level, table, k, hh, P, H)
        print(f"steps L={level} table={table} k={k}: logged hh={hh} P={P}; host = density4_steps.restep "
              f"of WR's layout (rulers, positions, steps, regions, omega, widths equal); "
              f"steps old (S+1)={old_steps} new (prime rule)={H['steps']}", flush=True)
        state = {}

        def search_steps(level_, table_, k_, seed_):
            Ps = [P] + [T << i for i in range(d4.P_FIRST, d4.P_LAST) if (T << i) > P]
            for P_ in Ps:
                H_ = d4.make_host(level_, table_, k_, hh, P_, seed_)
                ref = d4.BlockRefiner(H_, level_, table_)
                bad, mx = d4.initial_loads(ref, H_)
                if bad:
                    print(f"  steps hh={hh} P={P_}: {len(bad)} pairs with wrong initial load", flush=True)
                    continue
                res = ref.run("lex")
                ef, maxv, V_ = d4.end_stats(res, level_, table_)
                if maxv < V_ and d4.lex_ok(H_, res):
                    state["P"] = P_
                    state["steps"] = H_["steps"]
                    return H_, ref, mx, hh
                print(f"  steps hh={hh} P={P_}: lex replay fails (max end vertex load {maxv}, V={V_})", flush=True)
            raise RuntimeError("no P on the grid passes")

        d4.search = search_steps
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            d4.replay(level, table, k)
        text = buf.getvalue()
        sys.stdout.write("".join("  | " + ln + "\n" for ln in text.splitlines()))
        mx_new = dict(x.split("=") for x in re.search(r"max initial loads: (.*) \(<T", text).group(1).split())
        r = re.search(r"RESULT .*?: t=(\d+) M=(\d+)", text)
        t_new, M_new = int(r.group(1)), int(r.group(2))
        assert text.count("same_as_lex=True") == 7
        ef_new = re.search(r"order=lex: .*? edge_free=(\d+) max_end_vertex_load=(\d+)", text).groups()
        o = old_wr[(level, table, k)]
        assert o["hh"] == hh and o["P"] == P
        summary.append(((level, table, k, V), hh, P, state["P"], o["tM"], (t_new, M_new), o["mx"], mx_new,
                        o["ef"], ef_new, state["steps"]))
        print(f"time {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print()
    print("SUMMARY (old = density4_random_wr.log: WR omega, steps S+1; new = WR omega, STEPS prime steps; "
          "same seed and hh; ratio = t/(M*V)^(1/3) from the integers)")
    print("L  k  hh  P_old  P_new  | t_old t_new | M_old         M_new         M_new/M_old | ratio_old  ratio_new  "
          "| edge_free old->new | max_end_vertex_load old->new | max initial loads old -> new | orders same_as_lex")
    for (L, tb, k, V), hh, Po, Pn, (to, Mo), (tn, Mn), mxo, mxn, (efo, vo), (efn, vn), st in summary:
        keys = sorted(set(mxo) | set(mxn))
        ld = " ".join(f"{c}={mxo.get(c, '-')}->{mxn.get(c, '-')}" for c in keys)
        ro, rn = to / (Mo * V) ** (1 / 3), tn / (Mn * V) ** (1 / 3)
        print(f"{L:<2} {k:<2} {hh:<3} {Po:<6} {Pn:<6} | {to:<5} {tn:<5} | {Mo:<13} {Mn:<13} {Mn / Mo:<11.6f} | "
              f"{ro:<10.6f} {rn:<10.6f} | {efo}->{efn} | {vo}->{vn} | {ld} | 7/7")


if __name__ == "__main__":
    main()
