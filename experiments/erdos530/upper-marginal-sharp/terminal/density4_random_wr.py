"""DENSITY4_RANDOM's k >= 2 replays under DENSITY4_WR's position-independent omega
(Erdős #530, BOUND part P6u; see DENSITY4_RANDOM_WR.md).

density4_random.py and density4_wr.py are imported unchanged. At runtime this script sets
density4_random.make_pool to an adapter around density4_wr.make_pool_fixed (omega_j =
max(slot_j*(P-1) + S_j, rho_j) + rho_j + 1, pool width omega_j + slot_j*(P-1) + S_j), which returns
make_pool's dict (marks, helpers, rows, kind). The random stream is unchanged (omega is not drawn).

For every logged k >= 2 row of density4_random.log it
  1. rebuilds the old-omega host with the original make_pool at the logged (hh, P, seed=1) and
     asserts it reproduces the logged labels, S, R and max site M;
  2. builds the new-omega host and asserts the same rulers, positions and regions, every region
     site unchanged and every wheel site shifted by exactly omega_new - omega_old within its pool;
  3. runs density4_random.replay unchanged (every assertion: initial loads, lex/revlex/5 seeded
     orders, component structure, origins, wheel certificates, end loads), with search patched
     to try the logged (hh, P) first and to fall back to the original search if it fails there;
  4. prints old and new t, M, t/(MV)^(1/3), max initial loads and same_as_lex in a table.

Run: python3 -IB density4_random_wr.py > density4_random_wr.log   (times go to stderr)
"""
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
from density4_random import thresholds

ORIG_MAKE_POOL = d4.make_pool
ORIG_SEARCH = d4.search
ORIG_MAKE_HOST = d4.make_host


def make_pool_wr(rng, T, hh, P, S, used, tused):
    """make_pool's dict for density4_wr.make_pool_fixed's pool (same construction, fixed omega)."""
    f = wr.make_pool_fixed(rng, T, hh, P, S, used, tused)
    D, S, slot, step, B, Rr, A, c, om = f["D"], f["S"], f["slot"], f["step"], f["B"], f["Rr"], f["A"], f["c"], f["omega"]
    marks, helpers, rows, kind = [], [], [], {}
    for e, d in enumerate(f["lengths"]):
        u = Rr * A[e] + c
        marks.append((u, u + d))
        kind[u] = kind[u + d] = ("record", e)
        for j in range(1, hh + 1):
            pr = (u - step * B[j], u + d + step * B[j])
            helpers.append(pr)
            kind[pr[0]] = kind[pr[1]] = ("helper", e)
    for p in f["pos"]:
        r = tuple(om + slot * p + D[x] for x in range(6))
        rows.append(r)
        for v in r:
            kind[v] = ("wheel", p)
    assert len(kind) == 2 * (len(marks) + len(helpers)) + 6 * len(rows)
    assert set(kind) == set(f["region"]) | set(f["wheel"])
    assert max(kind) <= f["width"]
    return dict(D=D, S=S, pos=f["pos"], marks=marks, helpers=helpers, rows=rows, kind=kind,
                width=f["width"], w=f["w"], omega=om)


def parse_log():
    """Logged rows: (L, table, k) -> dict of chosen fields, labels, max loads, orders, RESULT."""
    out, cur = {}, None
    for line in (HERE / "density4_random.log").read_text().splitlines():
        s = line.strip()
        if line.startswith("random L="):
            f = dict(x.split("=") for x in line.split()[1:4])
            cur = (int(f["L"]), f["table"], int(f["k"]))
            out[cur] = dict(orders=[])
        elif s.startswith("chosen:"):
            out[cur]["chosen"] = dict(x.split("=") for x in s[8:].split())
        elif s.startswith("labels="):
            out[cur]["labels"] = s[7:]
        elif s.startswith("max initial loads:"):
            out[cur]["mx"] = dict(x.split("=") for x in s[18:].split(" (")[0].split())
        elif s.startswith("order="):
            out[cur]["orders"].append(s)
        elif s.startswith("RESULT"):
            m = re.search(r"t=(\d+) M=(\d+) t/\(MV\)\^\(1/3\)=([0-9.]+)", s)
            out[cur]["result"] = (int(m.group(1)), int(m.group(2)), m.group(3))
    return out


def compare_layouts(level, table, k, hh, P, row):
    d4.make_pool = ORIG_MAKE_POOL
    Ho = ORIG_MAKE_HOST(level, table, k, hh, P, 1)
    ch = row["chosen"]
    assert str(Ho["labels"]) == row["labels"]
    assert (Ho["S"], Ho["R"], max(Ho["host"])) == (int(ch["S"]), int(ch["R"]), int(ch["max_site_M"]))
    d4.make_pool = make_pool_wr
    Hn = d4.make_host(level, table, k, hh, P, 1)
    assert Hn["labels"] == Ho["labels"] and Hn["S"] == Ho["S"] and Hn["idx"] == Ho["idx"]
    shifts = []
    for b in range(k):
        sho, shn = 1 + Ho["R"] * Ho["idx"][b], 1 + Hn["R"] * Hn["idx"][b]
        ko = {x - sho: kd for x, kd in Ho["kind"].items() if kd[1] == b}
        kn = {x - shn: kd for x, kd in Hn["kind"].items() if kd[1] == b}
        reg_o = {x for x, kd in ko.items() if kd[0] != "wheel"}
        reg_n = {x for x, kd in kn.items() if kd[0] != "wheel"}
        assert reg_o == reg_n and all(ko[x] == kn[x] for x in reg_o)
        wo = sorted((x, kd) for x, kd in ko.items() if kd[0] == "wheel")
        wn = sorted((x, kd) for x, kd in kn.items() if kd[0] == "wheel")
        assert len(wo) == len(wn)
        sh = {xn - xo for (xo, ko_), (xn, kn_) in zip(wo, wn) if ko_ == kn_}
        assert len(sh) == 1 and all(a[1] == b_[1] for a, b_ in zip(wo, wn))
        shifts.append(sh.pop())
    return Ho, Hn, shifts


def main():
    log = parse_log()
    summary = []
    for (level, table, k), row in log.items():
        if k < 2:
            continue
        t0 = time.time()
        ch = row["chosen"]
        hh, P = int(ch["helpers/record"]), int(ch["P"])
        Ho, Hn, shifts = compare_layouts(level, table, k, hh, P, row)
        print(f"wr L={level} table={table} k={k}: logged hh={hh} P={P}; same rulers/positions/regions; "
              f"wheel shift omega_new-omega_old per pool={shifts}; R old={Ho['R']} new={Hn['R']}", flush=True)
        state = {}

        def search_logged(level_, table_, k_, seed_):
            H = d4.make_host(level_, table_, k_, hh, P, seed_)
            ref = d4.BlockRefiner(H, level_, table_)
            bad, mx = d4.initial_loads(ref, H)
            if not bad:
                res = ref.run("lex")
                ef, maxv, V = d4.end_stats(res, level_, table_)
                if maxv < V and d4.lex_ok(H, res):
                    state["P"] = P
                    return H, ref, mx, hh
                print(f"  logged hh={hh} P={P} fails the lex replay under fixed omega", flush=True)
            else:
                print(f"  logged hh={hh} P={P}: {len(bad)} pairs with wrong initial load under fixed omega", flush=True)
            out = ORIG_SEARCH(level_, table_, k_, seed_)
            state["P"] = out[0]["P"]
            return out

        d4.search = search_logged
        d4.make_pool = make_pool_wr
        import io, contextlib
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            ratio = d4.replay(level, table, k)
        text = buf.getvalue()
        sys.stdout.write("".join("  | " + ln + "\n" for ln in text.splitlines()))
        m = re.search(r"max initial loads: (.*) \(<T", text)
        mx_new = dict(x.split("=") for x in m.group(1).split())
        r = re.search(r"RESULT .*?: t=(\d+) M=(\d+) t/\(MV\)\^\(1/3\)=([0-9.]+)", text)
        t_new, M_new, ratio_new = int(r.group(1)), int(r.group(2)), r.group(3)
        n_same = text.count("same_as_lex=True")
        assert n_same == 7 == len(row["orders"])
        lexre = r"order=lex: .*? edge_free=(\d+) max_end_vertex_load=(\d+)"
        ef_o = re.search(lexre, row["orders"][0]).groups()
        ef_n = re.search(lexre, text).groups()
        summary.append(((level, table, k), hh, P, state["P"], row["result"], (t_new, M_new, ratio_new),
                        row["mx"], mx_new, ef_o, ef_n))
        print(f"time {time.time() - t0:.0f}s", file=sys.stderr, flush=True)
    print()
    print("SUMMARY (old = density4_random.log, new = fixed omega; same seed, same (hh, P) unless P_new says otherwise)")
    print("L  k  hh  P_old  P_new | t_old t_new | M_old         M_new         M_new/M_old | ratio_old ratio_new | edge_free old->new | max_end_vertex_load old->new | max initial loads old -> new | orders same_as_lex")
    for (L, tb, k), hh, Po, Pn, (to, Mo, ro), (tn, Mn, rn), mxo, mxn, (efo, vo), (efn, vn) in summary:
        keys = sorted(set(mxo) | set(mxn))
        ld = " ".join(f"{c}={mxo.get(c, '-')}->{mxn.get(c, '-')}" for c in keys)
        print(f"{L:<2} {k:<2} {hh:<3} {Po:<6} {Pn:<6} | {to:<5} {tn:<5} | {Mo:<13} {Mn:<13} {Mn / Mo:<11.4f} | "
              f"{ro:<9} {rn:<9} | {efo}->{efn} | {vo}->{vn} | {ld} | 7/7")


if __name__ == "__main__":
    main()
