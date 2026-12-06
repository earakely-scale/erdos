"""Generate or replay optimal Sidon witnesses and CaDiCaL upper certificates."""

import argparse
import json
import lzma
import shutil
import subprocess
import tempfile
from pathlib import Path
from runpy import run_path

from hosts import HERE, is_sidon, small_hosts


conflicts = run_path(str(HERE.parent / "hypergraph-deletion" / "check.py"))["sidon_conflicts"]


def cardinality_cnf(points, target):
    """The first n variables select points; z(i,j) certifies >= j in the prefix."""
    n = len(points)
    clauses = [tuple(-v for v in range(1, n + 1) if edge & (1 << (v - 1)))
               for edge in sorted(conflicts(points))]

    def z(i, j):
        return n + 1 + i * (target + 1) + j

    clauses.extend((z(i, 0),) for i in range(n + 1))
    clauses.extend((-z(0, j),) for j in range(1, target + 1))
    for i in range(1, n + 1):
        for j in range(1, target + 1):
            clauses.append((-z(i, j), z(i-1, j), i))
            clauses.append((-z(i, j), z(i-1, j), z(i-1, j-1)))
    clauses.append((z(n, target),))
    return z(n, target), clauses


def replay(clauses, proof):
    """Check positive LRAT hints by reverse unit propagation, through the empty clause."""
    database = dict(enumerate(clauses, 1))
    last_id = len(clauses)
    additions = 0
    for line in proof:
        fields = line.split()
        if fields[1] == b"d":
            assert fields[-1] == b"0"
            for key in fields[2:-1]:
                database.pop(int(key))
            continue
        key, *words = map(int, fields)
        assert key > last_id and words[-1] == 0
        split = words.index(0)
        clause, hints = words[:split], words[split + 1:-1]
        assert all(h > 0 for h in hints)
        # Each literal in 'false' is currently false. Negating the proposed
        # clause makes all its literals false; derive a contradiction.
        false = set(clause)
        assert not any(-v in false for v in clause)
        for hint in hints:
            remaining = [v for v in database[hint] if v not in false]
            if not remaining:
                break
            assert len(remaining) == 1 and -remaining[0] not in false
            false.add(-remaining[0])
        else:
            raise ValueError(f"no contradiction at clause {key}")
        additions += 1
        if not clause:
            return additions
        database[key] = clause
        last_id = key
    raise ValueError("proof ended before deriving the empty clause")


def verify(host, path):
    with lzma.open(path, "rb") as proof:
        marker, *entries = proof.readline().split()
        assert marker == b"w"
        witness = tuple(map(int, entries))
        assert len(set(witness)) == len(witness) and set(witness) <= set(host.points)
        assert is_sidon(witness)
        _, clauses = cardinality_cnf(host.points, len(witness) + 1)
        additions = replay(clauses, proof)
    print(f"{host.name} N={len(host.points)} s={len(witness)} "
          f"RUP={additions} witness={','.join(map(str, witness))}", flush=True)


def generate(host, path, tmp, seconds):
    with lzma.open(HERE/"certificates"/(host.name+".tree.xz"), "rb") as source:
        _, indices = json.loads(source.readline())
    witness = [host.points[i] for i in indices]
    assert len(set(witness)) == len(witness) and is_sidon(witness)
    variables, clauses = cardinality_cnf(host.points, len(witness) + 1)
    cnf, lrat = tmp/"upper.cnf", tmp/"upper.lrat"
    with cnf.open("w") as dest:
        print("p cnf", variables, len(clauses), file=dest)
        for clause in clauses:
            print(*clause, 0, file=dest)
    result = subprocess.run(["cadical", "--plain", "--lrat", "--no-binary", "-q",
                             str(cnf), str(lrat)], capture_output=True, timeout=seconds)
    if result.returncode != 20:
        raise RuntimeError((result.returncode, result.stdout, result.stderr))
    with lzma.open(path, "wb") as dest, lrat.open("rb") as src:
        dest.write(("w " + " ".join(map(str, witness)) + "\n").encode())
        shutil.copyfileobj(src, dest)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["generate", "verify"])
    parser.add_argument("--data", type=Path, help="directory of LRAT certificates")
    parser.add_argument("--only", help="one exact host name")
    parser.add_argument("--seconds", type=int, default=120, help="per solver call")
    args = parser.parse_args()
    if args.action == "generate" and args.data is None:
        parser.error("--data names the directory in which to save the proofs")
    hosts = [h for h in small_hosts() if args.only is None or h.name == args.only]
    if not hosts:
        parser.error("unknown host")
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp)
        if args.action == "generate":
            args.data.mkdir(parents=True, exist_ok=True)
        for host in hosts:
            filename = host.name + ".lrat.xz"
            path = (args.data or HERE/"certificates") / filename
            if args.data is None and not path.is_file():
                path = tmp / filename
            if args.action == "generate" or (args.data is None and path.parent == tmp):
                generate(host, path, tmp, args.seconds)
            verify(host, path)
            if path.parent == tmp:
                path.unlink()


if __name__ == "__main__":
    main()
