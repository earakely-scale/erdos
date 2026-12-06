"""Regenerate the finite search tables, or compare a case against its recorded row."""

import argparse
import json
import lzma
from math import isqrt
from random import Random

from diagnostics import additive_stats, best_restriction, chart_count, symbol_count
from hosts import HERE, large_hosts, prior, search_primes, small_hosts
from lifts import search_lifts


def row(host, small):
    points = host.points
    n = len(points)
    assert tuple(sorted(set(points))) == points
    model = host.integer_model()
    hist, sumset = additive_stats(model)
    energy = n*n + 2*sum(r*r*d for r, d in hist.items())
    p = search_primes(n)[0]
    chart = chart_count(host, p)
    data = dict(name=host.name, n=n, parameters=host.parameters, energy=energy,
                sumset=sumset, gaps=sum(hist.values()),
                light=[sum(r*d for r, d in hist.items() if r*r <= k*k*n) for k in [1, 2, 4]],
                p=p, chart=chart)
    family = host.name.split("-")[0]
    if family in ("rigid", "axes", "resonant"):
        data["d"] = chart
    if family == "rows":
        k, length = host.parameters["k"], host.parameters["length"]
        assert energy == (2*k*k-k)*(2*length**3+length)//3
        data["d"] = k*min(p, length)
    if family == "bohr":
        assert sumset <= 32*n
    if small:
        with lzma.open(HERE/"certificates"/(host.name+".tree.xz"), "rb") as stream:
            bounds, optimal = json.loads(stream.readline())
        assert len(optimal) == bounds[0] and prior["is_sidon"]([points[i] for i in optimal])
        data.update(optimum=bounds[0], optimal_indices=optimal)
        assert prior["additive_energy"](points) == energy
        assert sumset == len({a+b for a in points for b in points})
        d, dimension = symbol_count(points, p)
        assert d == data.get("d", d) and d >= chart
        data.update(d=d, dimension=dimension)
        if n <= 18:
            chosen = best_restriction(points, p)
            achieved = len(chosen)
            data["restriction_exact"] = True
        else:
            rng = Random(95530)
            chosen, achieved = points, d
            # A Sidon witness is always symbol-injective. Grow it and eleven
            # random orders greedily, keeping only injective extensions.
            for trial in range(12):
                order = list(points)
                rng.shuffle(order)
                sample = [points[i] for i in optimal] if trial == 0 else []
                for a in order:
                    if a not in sample and symbol_count([*sample, a], p)[0] == len(sample)+1:
                        sample.append(a)
                if len(sample) > achieved:
                    chosen, achieved = sorted(sample), len(sample)
            assert symbol_count(chosen, p)[0] == achieved >= len(optimal)
            data["restriction_exact"] = False
        data.update(restriction=achieved, restriction_indices=[points.index(a) for a in chosen])
        assert 2*achieved > n
    else:
        best = search_lifts(host)
        winner = max(best, key=lambda key: len(best[key][1]))
        indices = {v: i for i, v in enumerate(points)}
        data.update(lifts={key: len(val[1]) for key, val in best.items()}, best=winner,
                    lift_parameters=best[winner][0], witness_indices=[indices[v] for v in best[winner][1]])
        if family == "resonant":
            w = host.parameters["width"]
            data["cyclic_cap"] = 2*((1 + isqrt(8*w-7))//2)
            assert data["lifts"]["cyclic"] <= data["cyclic_cap"]
            assert 27*data["cyclic_cap"]**2 < 4*n
    return data


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="print reproducible JSONL to stdout")
    parser.add_argument("--only", help="one host name to check")
    args = parser.parse_args()
    expected = {}
    if not args.write:
        with (HERE/"results.jsonl").open() as source:
            for line in source:
                record = json.loads(line)
                assert record["name"] not in expected
                expected[record["name"]] = record
    seen = set()
    for small, hosts in [(True, small_hosts()), (False, large_hosts())]:
        for host in hosts:
            if args.only is not None and args.only != host.name:
                continue
            assert host.name not in seen
            seen.add(host.name)
            result = json.dumps(row(host, small), separators=(",", ":"))
            if args.write:
                print(result, flush=True)
            else:
                assert json.loads(result) == expected[host.name], host.name
                print(host.name, "OK", flush=True)
            if args.only is not None:
                return
    if not seen:
        parser.error("unknown host")
    if not args.write and args.only is None:
        assert seen == set(expected)


if __name__ == "__main__":
    main()
