#!/usr/bin/env python3
"""Deletion check for the H5:m9#1 pilot (t-d937dafe84).

Deleting edge e of K5 - e (H5:m9#1) leaves an 8-edge graph isomorphic to H5:m8#1 or H5:m8#2. A generic positive
weight vector on the 9 edges restricts to a generic one on the 8 remaining edges, and its maximum-weight rule is
the restriction of the 9-edge rule to retained sets avoiding e. So the restriction of every 9-edge class must be a
class of the 8-edge list (up to Aut of the 8-edge graph).

  python3 -B deletion_m9.py maps          print the 9 deletions, their target graph and edge maps
  python3 -B deletion_m9.py check PILOTDIR OUTDIR [--m8-2 CATALOG] [--workers 4] [--ids ID ...]
  python3 -B deletion_m9.py corrupt ORBITFILE OUTCATALOG [--m8-2 CATALOG]   negative-control catalog

check reads every PILOTDIR/orbit_<id>.json written by pilot_m9.py. For each orbit it recomputes the 9-edge full
table of every class from its stored witness weights (integer argmax over all matchings of every retained set)
and asserts that the SHA-256 of these tables equals the orbit file's tables_sha256, i.e. the certified tables.
Each table is then restricted to the retained sets avoiding each deleted edge e and relabelled into the target
graph's catalog edge order. Each restricted 256-entry table is looked up in the accepted catalog of its target
(logs/m8_2_classes.jsonl.gz for the three H5:m8#2 deletions, logs/m8_1_classes.jsonl.gz for the six H5:m8#1
deletions) with the accepted reader m8_2_sample.ClassList: canonical form under the target's symmetries, key
membership, and full reconstruction of all 256 winners compared for equality. A target given an empty catalog
path is counted as pending. One OUTDIR/del_<id>.json per orbit (resumable); a miss is
reported with the class witness and deletion, and the exit status is 1 if any restriction is missing, else 0.
Each del_<id>.json records the SHA-256 of the orbit file it read and of both catalog files (empty for a pending
target). A rerun reuses a saved result only if all three digests equal the current inputs, and rechecks the orbit
otherwise, so an OUTDIR written against another witness file or catalog is never reused (review 44600).

corrupt restricts the first class of ORBITFILE to its first H5:m8#2 deletion, looks the result up, and writes a
copy of the catalog with exactly that class key removed from its orbit row; check with --m8-2 OUTCATALOG must
then report the miss and exit 1.
"""
import argparse
from array import array
from hashlib import sha256
from itertools import permutations
import json
from multiprocessing import get_context
import os
from pathlib import Path
import sys
import time

if not __debug__:
    raise RuntimeError("run without -O so that all checks execute")

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import enum_star as ES  # noqa: E402
from linegraph import lg_check as LGC  # noqa: E402

M9 = "H5:m9#1"
TARGETS = ("H5:m8#1", "H5:m8#2")


def deletion_maps():
    """For each deleted edge e: (e, target name, pos) with pos[j] = index in the target of the j-th kept edge."""
    E9 = ES.named_graphs()[M9]
    out = []
    for e in range(len(E9)):
        kept = [E9[i] for i in range(len(E9)) if i != e]
        found = None
        for name in TARGETS:
            index = {edge: k for k, edge in enumerate(ES.named_graphs()[name])}
            for p in permutations(range(5)):
                image = [tuple(sorted((p[u], p[v]))) for u, v in kept]
                if all(x in index for x in image):
                    found = (e, name, tuple(index[x] for x in image))
                    break
            if found:
                break
        assert found and sorted(found[2]) == list(range(8)), e
        out.append(found)
    return out


def restrict(weights, dmap):
    """Weights of the 8-edge target graph from a 9-edge weight vector."""
    e, name, pos = dmap
    kept = [w for i, w in enumerate(weights) if i != e]
    w8 = [0] * 8
    for j, k in enumerate(pos):
        w8[k] = kept[j]
    return w8


def restricted_class(weights, dmap, enumerators):
    """Canonical 8-edge table (enum_star's output convention) of the restricted rule."""
    e, name, pos = dmap
    g = enumerators[name]
    w8 = restrict(weights, dmap)
    sums = ES.subset_sums(w8)
    assert len(set(sums)) == len(sums)  # still generic
    table = LGC.rule(g.edges, g.closed, w8, False)
    return g.representative(tuple(table))


def restriction_maps(dmap):
    """(expand, compress): expand[y] = 9-edge mask of the 8-edge target mask y; compress[x] = target mask of a
    9-edge mask x avoiding e (None if x contains e)."""
    e, name, pos = dmap
    kept = [i for i in range(9) if i != e]
    to_target = {i: pos[j] for j, i in enumerate(kept)}

    def compress(x):
        assert not x >> e & 1
        return sum(1 << to_target[i] for i in kept if x >> i & 1)

    expand = [sum(1 << i for i in kept if y >> to_target[i] & 1) for y in range(256)]
    assert sorted(compress(x) for x in expand) == list(range(256))
    return expand, [None if x >> e & 1 else compress(x) for x in range(512)]


_STATE = {}


def _init(catalogs):
    """catalogs: {target name: catalog path or None}; a target without a catalog is counted as pending."""
    import m8_2_sample
    _STATE["cat"] = {}
    for name, path in catalogs.items():
        if path:
            cat = m8_2_sample.ClassList(path)
            assert tuple(getattr(cat, "edges", m8_2_sample.EDGES)) == ES.named_graphs()[name], name
            assert getattr(cat, "graph", "H5:m8#2") == name
            _STATE["cat"][name] = cat
    _STATE["g9"] = ES.StarEnumerator(M9)
    _STATE["maps"] = [(d, *restriction_maps(d)) for d in deletion_maps()]
    _STATE["memo"] = {}


def lookup(name, table):
    """ClassList.lookup of the target's catalog, with the full reconstruction memoized per (orbit, key)."""
    cat, memo = _STATE["cat"][name], _STATE["memo"]
    orbit, canonical = cat.canonical(table)
    _, pairs, keys = cat.rows[orbit]
    key = 0
    for j, (a, b) in enumerate(pairs):
        w = canonical[a | b]
        if w not in (a, b):
            raise ValueError("invalid local winner")
        if w == b:
            key |= 1 << j
    if key not in keys:
        raise ValueError("full table absent from catalog")
    if (name, orbit, key) not in memo:
        memo[name, orbit, key] = cat.reconstruct(orbit, key)
    if memo[name, orbit, key] != canonical:
        raise ValueError("full table absent from catalog")
    return orbit, key


def file_sha256(path):
    """SHA-256 of a file's bytes ('' for no file: a pending target)."""
    if not path:
        return ""
    h = sha256()
    with open(path, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def input_stamp(orbit_bytes, catalog_digests):
    return dict(orbit_file_sha256=sha256(orbit_bytes).hexdigest(), catalogs_sha256=dict(sorted(catalog_digests.items())))


def check_orbit(path, catalog_digests):
    t0 = time.process_time()
    g9, cats = _STATE["g9"], _STATE["cat"]
    raw = Path(path).read_bytes()
    stamp = input_stamp(raw, catalog_digests)
    data = json.loads(raw)
    assert data["graph"] == M9 and len(data["witnesses"]) == data["classes"]
    digest = sha256()
    hits = [set() for _ in range(9)]
    misses, pending, checked = [], [0] * 9, [0] * 9
    for weights in data["witnesses"]:
        sums = ES.subset_sums(weights)
        assert min(weights) > 0 and len(set(sums)) == len(sums)
        table = tuple(max(options, key=sums.__getitem__) for options in g9.options)
        digest.update(array("H", table).tobytes())
        for (e, name, _), expand, compress in _STATE["maps"]:
            t8 = tuple(compress[table[x]] for x in expand)
            if name in cats:
                checked[e] += 1
                try:
                    hits[e].add(lookup(name, t8))
                except (ValueError, KeyError) as err:
                    misses.append(dict(weights=list(weights), deleted_edge=e, target=name, error=str(err)))
            else:
                pending[e] += 1
    assert digest.hexdigest() == data["tables_sha256"], f"orbit {data['orbit']}: witnesses do not give the certified tables"
    union = {name: set() for name in TARGETS}
    for (e, name, _), _, _ in _STATE["maps"]:
        union[name] |= hits[e]
    return dict(orbit=data["orbit"], classes=data["classes"], tables_sha256_ok=True,
                checked={f"{e}:{n}": checked[e] for (e, n, _), _, _ in _STATE["maps"] if checked[e]},
                pending={f"{e}:{n}": pending[e] for (e, n, _), _, _ in _STATE["maps"] if pending[e]},
                distinct={f"{e}:{n}": len(hits[e]) for (e, n, _), _, _ in _STATE["maps"] if hits[e]},
                hits={name: sorted(h) for name, h in union.items() if h},
                misses=len(misses), miss_examples=misses[:5], cpu=round(time.process_time() - t0, 3), inputs=stamp)


def _job(args):
    path, outdir, catalog_digests = args
    res = check_orbit(path, catalog_digests)
    out = Path(outdir) / Path(path).name.replace("orbit_", "del_")
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps(res, sort_keys=True) + "\n")
    os.replace(tmp, out)
    return res


def cmd_check(args):
    outdir = Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    files = sorted(Path(args.pilotdir).glob("orbit_*.json"), key=lambda p: int(p.stem.split("_")[1]))
    if args.ids:
        files = [f for f in files if int(f.stem.split("_")[1]) in set(args.ids)]
        assert len(files) == len(set(args.ids)), "missing orbit files"
    catalogs = {"H5:m8#1": args.m8_1, "H5:m8#2": args.m8_2}
    digests = {name: file_sha256(path) for name, path in catalogs.items()}

    def saved(f):
        """The saved result for orbit file f if it was computed from exactly the current inputs, else None."""
        out = outdir / f.name.replace("orbit_", "del_")
        if not out.exists():
            return None
        res = json.loads(out.read_text())
        return res if res.get("inputs") == input_stamp(f.read_bytes(), digests) else None

    todo = [f for f in files if saved(f) is None]
    stale = sum((outdir / f.name.replace("orbit_", "del_")).exists() for f in todo)
    print(f"deletion check: {len(files)} orbit files, {len(todo)} to do ({stale} saved results with other inputs "
          f"rechecked), catalogs={catalogs}, catalog sha256={digests}", flush=True)
    with get_context("fork").Pool(args.workers, _init, (catalogs,)) as pool:
        for k, res in enumerate(pool.imap_unordered(_job, [(f, outdir, digests) for f in todo]), 1):
            print(f"orbit={res['orbit']} classes={res['classes']} misses={res['misses']} "
                  f"distinct={res['distinct']} cpu={res['cpu']} [{k}/{len(todo)}]", flush=True)
    results = [saved(f) for f in files]
    assert all(r is not None for r in results), "a result does not match the current witness file and catalogs"
    classes = sum(r["classes"] for r in results)
    misses = sum(r["misses"] for r in results)
    parts = []
    for name in TARGETS:
        checked = sum(v for r in results for k, v in r["checked"].items() if k.endswith(name))
        pending = sum(v for r in results for k, v in r["pending"].items() if k.endswith(name))
        union = {tuple(h) for r in results for h in r["hits"].get(name, [])}
        parts.append(f"{name}: restrictions_checked={checked} pending={pending} distinct_classes_hit={len(union)}")
    print(f"TOTAL orbits={len(results)} classes={classes} tables_sha256_ok={all(r['tables_sha256_ok'] for r in results)} "
          f"misses={misses} cpu={sum(r['cpu'] for r in results):.1f}", flush=True)
    for part in parts:
        print("TOTAL " + part, flush=True)
    for r in results:
        for m in r["miss_examples"]:
            print("MISS", r["orbit"], json.dumps(m), flush=True)
    return 1 if misses else 0


def cmd_corrupt(args):
    import gzip
    _init({"H5:m8#2": args.m8_2})
    data = json.loads(Path(args.pilotdir).read_text())
    weights = data["witnesses"][0]
    sums = ES.subset_sums(weights)
    table = tuple(max(options, key=sums.__getitem__) for options in _STATE["g9"].options)
    (e, name, _), expand, compress = next(m for m in _STATE["maps"] if m[0][1] == "H5:m8#2")
    orbit, key = lookup("H5:m8#2", tuple(compress[table[x]] for x in expand))
    removed = 0
    with gzip.open(args.m8_2, "rt") as src, gzip.open(args.outdir, "wt") as dst:
        dst.write(next(src))
        for line in src:
            i, layers, pairs, keys = json.loads(line)
            if i == orbit:
                assert key in keys and len(keys) > 1
                keys.remove(key)
                removed += 1
            dst.write(json.dumps([i, layers, pairs, keys], separators=(",", ":")) + "\n")
    assert removed == 1
    print(f"corrupted catalog {args.outdir}: removed class key {key} of m8#2 orbit {orbit}, hit by the first class "
          f"of orbit {data['orbit']} (weights {weights}) restricted to deletion of edge {e}")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["maps", "check", "corrupt"])
    ap.add_argument("pilotdir", nargs="?")
    ap.add_argument("outdir", nargs="?")
    ap.add_argument("--m8-2", dest="m8_2", default=str(HERE / "logs" / "m8_2_classes.jsonl.gz"))
    ap.add_argument("--m8-1", dest="m8_1", default=str(HERE / "logs" / "m8_1_classes.jsonl.gz"),
                    help="H5:m8#1 catalog; pass '' to mark the six H5:m8#1 deletions pending")
    ap.add_argument("--workers", type=int, default=4)
    ap.add_argument("--ids", type=int, nargs="*")
    args = ap.parse_args()
    if args.cmd == "check":
        if not (args.pilotdir and args.outdir):
            ap.error("check needs PILOTDIR OUTDIR")
        return cmd_check(args)
    if args.cmd == "corrupt":
        return cmd_corrupt(args)
    if args.cmd == "maps":
        maps = deletion_maps()
        for e, name, pos in maps:
            print(f"delete edge {e} {ES.named_graphs()[M9][e]} -> {name} edge map {pos}")
        counts = {t: sum(1 for _, n, _ in maps if n == t) for t in TARGETS}
        print("targets:", counts)
        assert counts == {"H5:m8#1": 6, "H5:m8#2": 3}
        return 0


if __name__ == "__main__":
    sys.exit(main())
