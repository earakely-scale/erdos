"""Independent directed-difference checks for the extension census."""

from itertools import combinations
from math import gcd
from pathlib import Path


HERE = Path(__file__).resolve().parent
SMALL_Q = (3, 4, 5, 7, 8, 9, 11)
# Singer sets found by taking exponents of the line spanned by 1 and X
# in a cubic field. Only the explicit residues are used by this verifier.
PERFECT_SEEDS = {
    11: (0, 23, 42, 47, 56, 64, 67, 68, 74, 102, 104, 117),
    13: (0, 11, 16, 25, 29, 55, 61, 108, 123, 135, 142, 143, 145, 166),
}


def fields(line):
    return dict(field.split("=", 1) for field in line.split())


def read_log(name):
    by_q = {}
    for line in (HERE / name).read_text().splitlines():
        row = fields(line)
        q = int(row["q"])
        assert q not in by_q
        by_q[q] = row
    return by_q


def directed_differences(marks, modulus):
    seen = set()
    for a, b in combinations(marks, 2):
        forward = (a - b) % modulus
        backward = (b - a) % modulus
        if not forward or forward == backward or forward in seen or backward in seen:
            return None
        seen.update((forward, backward))
    return seen


def completes(marks, modulus):
    return any(
        directed_differences((*marks, point), modulus) is not None
        for point in range(modulus)
        if point not in marks
    )


def brute(q):
    modulus = q * q + q + 1
    total = extendible = 0
    for tail in combinations(range(2, modulus), q - 2):
        marks = (0, 1, *tail)
        if directed_differences(marks, modulus) is not None:
            total += 1
            extendible += completes(marks, modulus)
    return total, extendible


def anchored_images(marks, modulus):
    images = set()
    for unit in range(1, modulus):
        if gcd(unit, modulus) != 1:
            continue
        for translate in range(modulus):
            image = {(unit * point + translate) % modulus for point in marks}
            if {0, 1} <= image:
                images.add(tuple(sorted(image)))
    return images


def from_one_perfect_set(q):
    modulus = q * q + q + 1
    seed = PERFECT_SEEDS[q]
    assert len(seed) == q + 1
    assert directed_differences(seed, modulus) == set(range(1, modulus))
    return {
        image[:index] + image[index + 1 :]
        for image in anchored_images(seed, modulus)
        for index in range(2, len(image))
    }


def counts(row):
    return int(row["anchored_total"]), int(row["anchored_extendible"])


def check_example(row):
    if "counterexample" not in row:
        assert counts(row)[0] == counts(row)[1]
        return
    assert counts(row)[0] > counts(row)[1]
    modulus = int(row["modulus"])
    marks = tuple(map(int, row["counterexample"].split(",")))
    assert len(marks) == int(row["q"]) and marks[:2] == (0, 1)
    assert tuple(sorted(set(marks))) == marks and marks[-1] < modulus
    assert directed_differences(marks, modulus) is not None
    assert not completes(marks, modulus)
    print(f'q={row["q"]} {row["mode"]} counterexample checked')


def check_largest():
    path = HERE / "canonical13.log"
    *leaves, summary = [fields(line) for line in path.read_text().splitlines()]
    q, modulus = int(summary["q"]), int(summary["modulus"])
    assert (q, modulus) == (13, 183)
    assert summary["mode"] == "canonical"
    assert len(leaves) == int(summary["leaves"])
    all_images = set()
    for leaf in leaves:
        marks = tuple(map(int, leaf["marks"].split(",")))
        added = int(leaf["extension"])
        assert len(marks) == q and 0 <= added < modulus and added not in marks
        assert directed_differences((*marks, added), modulus) == set(range(1, modulus))
        images = anchored_images(marks, modulus)
        assert len(images) == int(leaf["anchored_images"]) and marks == min(images)
        assert all_images.isdisjoint(images)
        all_images.update(images)
    assert counts(summary) == (len(all_images), len(all_images))
    assert all_images == from_one_perfect_set(q)
    anchored = read_log("anchored13.log")
    assert tuple(anchored) == (q,) and anchored[q]["mode"] == "anchored"
    assert counts(anchored[q]) == counts(summary)
    print(f"q={q} {len(leaves)} checked orbits, {len(all_images)} anchored Singer deletions")


def main():
    anchored = read_log("anchored.log")
    canonical = read_log("canonical-small.log")
    assert tuple(anchored) == tuple(canonical) == SMALL_Q
    for q in SMALL_Q:
        assert counts(anchored[q]) == counts(canonical[q])
        check_example(anchored[q])
        check_example(canonical[q])
    for q in (3, 4, 5, 7):
        observed = brute(q)
        assert observed == counts(anchored[q])
        print(f"q={q} directed brute force: {observed[1]}/{observed[0]}")
    q11_deletions = from_one_perfect_set(11)
    assert counts(canonical[11]) == (len(q11_deletions), len(q11_deletions))
    print(f"q=11 independently constructed anchored deletions: {len(q11_deletions)}")
    check_largest()


if __name__ == "__main__":
    main()
