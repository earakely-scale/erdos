"""Portable upper certificates. Each leaf partitions candidates into incompatible groups."""

import argparse
import json
import lzma
from pathlib import Path
import subprocess
import tempfile

from certify import conflicts
from hosts import HERE, is_sidon, small_hosts


def group_cover(incompatible, limit):
    """Find a leaf certificate: every group is a clique of incompatible candidates."""
    order = sorted(range(len(incompatible)), key=lambda i: -incompatible[i].bit_count())
    masks, labels = [], [0] * len(order)
    for i in order:
        for j, mask in enumerate(masks):
            if mask & ~incompatible[i] == 0:
                masks[j] |= 1 << i
                labels[i] = j
                break
        else:
            if len(masks) == limit:
                return None
            labels[i] = len(masks)
            masks.append(1 << i)
    return bytes(labels)


def certify_bounds(points, bounds, stream, writing):
    """Prove successive suffix upper bounds. In replay only the supplied partitions are used."""
    n = len(points)
    assert len(bounds) == n + 1 and bounds[n] == 0
    difference = [[1 << (y-x) if y > x else 0 for y in points] for x in points]
    leaves = branches = 0

    def visit(size, used, candidates, limit):
        nonlocal leaves, branches
        if size > limit:
            raise ValueError("an extension exceeds the proposed bound")
        if size + len(candidates) <= limit:
            return
        # At most t candidate marks precede the suffix beginning at j.
        if any(size + t + bounds[j] <= limit for t, (j, gaps) in enumerate(candidates)):
            return

        incompatible = [0] * len(candidates)
        for a, (i, gi) in enumerate(candidates):
            for b in range(a + 1, len(candidates)):
                j, gj = candidates[b]
                if gi & gj or difference[i][j] & (used | gi | gj):
                    incompatible[a] |= 1 << b
                    incompatible[b] |= 1 << a

        if writing:
            labels = group_cover(incompatible, limit-size)
            if labels is None:
                stream.write(b"B")
            else:
                stream.write(b"C" + labels)
        else:
            action = stream.read(1)
            if action not in (b"B", b"C"):
                raise ValueError("missing certificate node")
            labels = stream.read(len(candidates)) if action == b"C" else None

        if labels is not None:
            assert len(labels) == len(candidates)
            masks = [0] * (limit-size)
            for a, label in enumerate(labels):
                assert label < len(masks) and masks[label] & ~incompatible[a] == 0
                masks[label] |= 1 << a
            leaves += 1
            return

        branches += 1
        for a, (i, gi) in enumerate(candidates):
            if size + len(candidates)-a <= limit:
                break
            tail = [(j, gj | difference[i][j])
                    for b, (j, gj) in enumerate(candidates[a+1:], a+1)
                    if not (incompatible[a] >> b) & 1]
            visit(size + 1, used | gi, tail, limit)

    for i in reversed(range(n)):
        assert bounds[i+1] <= bounds[i] <= bounds[i+1] + 1
        if bounds[i] == bounds[i+1]:
            visit(1, 0, [(j, difference[i][j]) for j in range(i+1, n)], bounds[i])
    return leaves, branches


def generate(host, path, solver):
    model = host.integer_model()
    bounds = []
    for i in range(len(model)):
        data = " ".join(map(str, (len(model)-i, *model[i:]))) + "\n"
        out = subprocess.run([solver], input=data, text=True, capture_output=True,
                             check=True, timeout=60)
        size, _, *marks = map(int, out.stdout.split())
        bounds.append(size)
        if i == 0:
            witness = [model.index(mark) for mark in marks]
    bounds.append(0)
    with lzma.open(path, "wb") as stream:
        stream.write((json.dumps([bounds, witness]) + "\n").encode())
        certify_bounds(model, bounds, stream, True)


def verify(host, path):
    model = host.integer_model()
    # The compact row encoding may have far smaller gaps. Check its entire
    # strict Sidon conflict hypergraph against the actual integer input.
    if model != host.points:
        assert conflicts(model) == conflicts(host.points)
    with lzma.open(path, "rb") as stream:
        bounds, indices = json.loads(stream.readline())
        assert len(indices) == len(set(indices)) == bounds[0]
        assert all(0 <= i < len(model) for i in indices)
        witness = [host.points[i] for i in indices]
        assert is_sidon(witness)
        leaves, branches = certify_bounds(model, bounds, stream, False)
        assert stream.read(1) == b""
    print(f"{host.name} N={len(model)} s={len(indices)} split={branches} cover={leaves} "
          f"witness={','.join(map(str, witness))}", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["generate", "verify"])
    parser.add_argument("--data", type=Path, default=HERE/"certificates")
    parser.add_argument("--only", help="one host name")
    args = parser.parse_args()
    hosts = [h for h in small_hosts() if args.only is None or h.name == args.only]
    if not hosts:
        parser.error("unknown host")
    with tempfile.TemporaryDirectory() as tmp:
        solver = Path(tmp)/"sidon_max"
        if args.action == "generate":
            args.data.mkdir(parents=True, exist_ok=True)
            subprocess.run(["cc", "-O2", str(HERE.parent/"other_side"/"sidon_max.c"),
                            "-o", str(solver)], check=True, timeout=60)
        for host in hosts:
            path = args.data/(host.name+".tree.xz")
            if args.action == "generate":
                generate(host, path, solver)
            verify(host, path)


if __name__ == "__main__":
    main()
