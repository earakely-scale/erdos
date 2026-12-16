#!/usr/bin/env python3
"""Audit the K5 minus one edge census and its eight-edge deletion catalogs."""

import argparse
from ast import literal_eval
from collections import Counter
import csv
from decimal import Decimal
import gzip
from hashlib import sha256
import json
from pathlib import Path
import random
import re
import sys
from tempfile import TemporaryDirectory


LOGS = Path(__file__).resolve().parent / "logs"
TARGETS = ("H5:m8#1", "H5:m8#2")
CATALOG_SIZES = (628330, 356406)
PARTS = ("pilot", "0", "1", "2", "3")
PILOT = set(random.Random(530).sample(range(5520), 300))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def orbit_rows(path):
    rows = {}
    with path.open() as source:
        header = source.readline()
        require(header.startswith("# H5:m9#1 ") and "bound=2;" in header, f"{path}: wrong census")
        for row in csv.DictReader(source, delimiter="\t"):
            orbit = int(row["orbit"])
            require(orbit not in rows, f"{path}: repeated orbit {orbit}")
            require(int(row["classes"]) > 0 and row["certified"] == row["classes"] and
                    row["failed"] == "0", f"{path}: incomplete certification at orbit {orbit}")
            rows[orbit] = row
    return rows


def catalog_hashes(logs):
    return {t: sha256((logs / f"m8_{i}_classes.jsonl.gz").read_bytes()).hexdigest()
            for i, t in enumerate(TARGETS, 1)}


def deletion_totals(path, orbits, classes, hashes):
    # The pilot log also contains a corrupt-catalog control and its one-orbit repair.
    # Select the block for the full part, including its two adjacent target totals.
    pattern = rf"^TOTAL orbits={orbits} classes={classes} tables_sha256_ok=True misses=0 cpu=([\d.]+)$"
    for target in TARGETS:
        pattern += rf"\n^TOTAL {re.escape(target)}: restrictions_checked=(\d+) pending=0 distinct_classes_hit=(\d+)$"
    log = path.read_text()
    matches = list(re.finditer(pattern, log, flags=re.MULTILINE))
    require(len(matches) == 1, f"{path}: expected one complete deletion summary")
    headers = [s for s in log[:matches[0].start()].splitlines() if s.startswith("deletion check:")]
    require(headers and "catalog sha256=" in headers[-1], f"{path}: missing deletion input hashes")
    require(literal_eval(headers[-1].split("catalog sha256=", 1)[1]) == hashes,
            f"{path}: deletion check used different catalogs")
    cpu, checked1, hit1, checked2, hit2 = matches[0].groups()
    require((int(checked1), int(checked2)) == (6 * classes, 3 * classes),
            f"{path}: wrong restriction counts")
    return Decimal(cpu), (int(checked1), int(checked2)), (int(hit1), int(hit2))


def catalog_rows(logs):
    # Each catalog key carries the bits of the parts in which it has been hit.
    catalogs = {}
    for i, (target, size) in enumerate(zip(TARGETS, CATALOG_SIZES), 1):
        orbits = {}
        with gzip.open(logs / f"m8_{i}_classes.jsonl.gz", "rt") as source:
            header = json.loads(source.readline())
            require(header["graph"] == target and header["bound"] == 2, f"{target}: wrong header")
            for orbit, _, _, keys in map(json.loads, source):
                require(orbit not in orbits and keys and keys == sorted(set(keys)),
                        f"{target}: invalid catalog row {orbit}")
                orbits[orbit] = dict.fromkeys(keys, 0)
        require(set(orbits) == set(range(header["orbits"])) and
                sum(map(len, orbits.values())) == size, f"{target}: incomplete catalog")
        catalogs[target] = orbits
    return catalogs


def hits(path):
    previous = None
    with gzip.open(path, "rt") as source:
        for line in source:
            target, orbit, key = line.rstrip("\n").split("\t")
            entry = (target, int(orbit), int(key))
            if previous is not None and previous >= entry:
                raise ValueError(f"{path}: unordered or duplicate hit {entry}")
            yield entry
            previous = entry


def merge(args):
    catalogs = catalog_rows(args.logs)
    hashes = catalog_hashes(args.logs)
    seen = set()
    total = Counter()
    omitted = set(args.omit_hits)
    file_hits = {}
    print("part orbits classes labelled certified failed enum_cpu_s cert_cpu_s deletion_cpu_s "
          "restrictions_m8#1 restrictions_m8#2")
    for index, part in enumerate(PARTS):
        stem = "m9_1_pilot" if part == "pilot" else f"m9_1_full_{part}"
        rows = orbit_rows(args.logs / f"{stem}_orbits.tsv")
        expected = PILOT if part == "pilot" else set(range(int(part), 5520, 4)) - PILOT
        require(set(rows) == expected and seen.isdisjoint(rows), f"{stem}: wrong orbit partition")
        seen.update(rows)
        run_log = (args.logs / f"{stem}.log").read_text()
        recorded = re.findall(r"^orbit=(\d+) classes=(\d+) labelled=(\d+) failed=(\d+) ", run_log, re.MULTILINE)
        fields = ("orbit", "classes", "labelled", "failed")
        require(sorted(recorded) == sorted(tuple(r[k] for k in fields) for r in rows.values()),
                f"{stem}: run log and orbit table disagree")
        counts = dict(orbits=len(rows))
        for field in ("classes", "labelled", "certified", "failed"):
            counts[field] = sum(int(r[field]) for r in rows.values())
        for field in ("enum_cpu", "cert_cpu"):
            counts[field] = sum(Decimal(r[field]) for r in rows.values())
        cpu, checked, distinct = deletion_totals(args.logs / f"{stem}_deletion.log", len(rows), counts["classes"], hashes)
        counts.update(deletion_cpu=cpu, checked1=checked[0], checked2=checked[1])
        print(part, *counts.values())
        total.update(counts)
        if part in omitted:
            continue
        hits_path = args.logs / f"{stem}_hits.tsv.gz"
        found = Counter()
        for target, orbit, key in hits(hits_path):
            try:
                catalogs[target][orbit][key] |= 1 << index
            except KeyError:
                raise ValueError(f"{hits_path}: hit outside the catalogs: {(target, orbit, key)}") from None
            found[target] += 1
        file_hits[part] = tuple(found[t] for t in TARGETS)
        require(file_hits[part] == distinct,
                f"{stem}: deletion log reports {distinct} distinct hits, file contains {file_hits[part]}")

    require(seen == set(range(5520)), "incomplete nine-edge orbit census")
    print("TOTAL", *total.values())
    print("orbit_ids=0..5519 missing=0 repeated=0 run_log_rows=5520")
    print("all five deletion summaries match both catalog SHA-256 digests")
    print("hits files omitted:", ", ".join(p for p in PARTS if p in omitted) or "none")
    print("hit_file distinct_m8#1 distinct_m8#2")
    for part, counts in file_hits.items():
        print(part, *counts)
    # A zero mask is a missing class. A one-bit mask identifies a class that
    # would disappear if that one remaining file were left out.
    frequencies = {}
    missing = []
    for target, orbits in catalogs.items():
        freq = Counter()
        for orbit, keys in sorted(orbits.items()):
            freq.update(keys.values())
            missing.extend((target, orbit, key) for key, mask in keys.items() if mask == 0)
        frequencies[target] = freq
        size = sum(freq.values())
        print(f"{target} catalog={size} hit={size - freq[0]} missing={freq[0]}")
        if not omitted:
            # Drop the pilot bit to measure redundancy within the four residue parts alone.
            residue_counts = Counter()
            for mask, count in freq.items():
                residue_counts[(mask >> 1).bit_count()] += count
            print(f"{target} minimum_residue_files_per_key={min(residue_counts)} "
                  f"keys_in_exactly_two_residue_files={residue_counts[2]}")
    if not omitted:
        print("single file omitted   missing_m8#1 missing_m8#2")
        for index, part in enumerate(PARTS):
            print(part, *(frequencies[t][0] + frequencies[t][1 << index] for t in TARGETS))
    if args.list_missing:
        with args.list_missing.open("w") as out:
            for target, orbit, key in missing:
                print(target, orbit, key, sep="\t", file=out)
    for entry in missing[:5]:
        print("missing class:", *entry)
    print("coverage:", "FAIL" if missing else "PASS")
    return int(bool(missing))


def check_pilot(args):
    """Compare replayed TSV rows and bind the deletion hits to their actual witness inputs."""
    reference = orbit_rows(args.logs / "m9_1_pilot_orbits.tsv")
    replay = orbit_rows(args.tsv)
    require(set(reference) == PILOT and replay and replay.keys() <= PILOT, "unexpected pilot IDs")
    full = replay.keys() == PILOT
    require(full or not args.write_hits, "writing the pilot hits requires all 300 pilot orbits")
    hashes = catalog_hashes(args.logs)
    union = set()
    for orbit, row in replay.items():
        original = reference[orbit]
        require(row.keys() == original.keys(), f"replayed TSV has different columns at orbit {orbit}")
        differences = [k for k in original if k not in ("enum_cpu", "cert_cpu") and row[k] != original[k]]
        require(not differences, f"replayed TSV differs at orbit {orbit} in {', '.join(differences)}")
        raw = (args.inputs / f"orbit_{orbit:04d}.json").read_bytes()
        witness = json.loads(raw)
        classes = int(row["classes"])
        require((witness["graph"], witness["orbit"], witness["tables_sha256"], witness["classes"],
                 len(witness["witnesses"])) == ("H5:m9#1", orbit, row["tables_sha256"], classes, classes),
                f"wrong witness input for orbit {orbit}")
        deletion = json.loads((args.deletions / f"del_{orbit:04d}.json").read_bytes())
        require(deletion["inputs"] == {"orbit_file_sha256": sha256(raw).hexdigest(),
                                       "catalogs_sha256": hashes},
                f"deletion checkpoint uses different inputs at orbit {orbit}")
        checked = {f"{edge}:{TARGETS[1] if edge in (0, 1, 4) else TARGETS[0]}": classes for edge in range(9)}
        require(deletion["orbit"] == orbit and deletion["classes"] == classes and
                deletion["tables_sha256_ok"] and deletion["misses"] == 0 and not deletion["pending"] and
                deletion["checked"] == checked and set(deletion["hits"]) == set(TARGETS),
                f"incomplete deletion check at orbit {orbit}")
        for target, pairs in deletion["hits"].items():
            union.update((target, o, k) for o, k in pairs)
    sizes = Counter(t for t, _, _ in union)
    classes = sum(int(r["classes"]) for r in replay.values())
    if full:
        _, _, expected = deletion_totals(args.logs / "m9_1_pilot_deletion.log", len(replay), classes, hashes)
        require(tuple(sizes[t] for t in TARGETS) == expected, "incomplete full-pilot deletion hits")
    print(f"pilot replay: orbits={len(replay)} classes={classes} "
          "all TSV columns match except measured CPU times")
    print(f"verified deletion inputs, zero misses and pending; distinct hits: "
          f"{TARGETS[0]}={sizes[TARGETS[0]]} {TARGETS[1]}={sizes[TARGETS[1]]}")
    if args.write_hits:
        # The four full parts use the same sorted numeric triples and reproducible gzip header.
        payload = "".join(f"{t}\t{o}\t{k}\n" for t, o, k in sorted(union)).encode()
        with TemporaryDirectory(dir=args.write_hits.parent) as directory:
            temporary = Path(directory) / "m9_1_pilot_hits.tsv.gz"
            with temporary.open("wb") as raw, gzip.GzipFile(fileobj=raw, mode="wb", mtime=0) as archive:
                archive.write(payload)
            temporary.replace(args.write_hits)
    else:
        size = len(union)
        count = 0
        for entry in hits(args.logs / "m9_1_pilot_hits.tsv.gz"):
            union.discard(entry)
            count += 1
        require(not union and (not full or count == size), f"pilot hit mismatch: {len(union)} outside archive")
        print("pilot hits:", "equal to archive" if full else "subset of archive")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, default=LOGS, help="directory containing the committed census files")
    commands = parser.add_subparsers(dest="command", required=True)
    audit = commands.add_parser("merge", help="check all nine-edge orbit IDs and the deletion union")
    audit.add_argument("--omit-hits", nargs="+", choices=PARTS, default=[], help="omit these hit files from the union")
    audit.add_argument("--list-missing", type=Path, help="write every missing target/orbit/key triple as TSV")
    pilot = commands.add_parser("pilot", help="check a pilot replay or regenerate the full pilot hits")
    pilot.add_argument("tsv", type=Path, help="orbit table exported by pilot_m9.py")
    pilot.add_argument("inputs", type=Path, help="orbit files passed to deletion_m9.py")
    pilot.add_argument("deletions", type=Path, help="deletion_m9.py result directory")
    pilot.add_argument("--write-hits", type=Path, help="write the sorted full pilot hit archive")
    args = parser.parse_args()
    try:
        return merge(args) if args.command == "merge" else check_pilot(args)
    except (OSError, ValueError, KeyError, SyntaxError) as error:
        parser.exit(2, f"invalid census input: {error}\n")


if __name__ == "__main__":
    sys.exit(main())
