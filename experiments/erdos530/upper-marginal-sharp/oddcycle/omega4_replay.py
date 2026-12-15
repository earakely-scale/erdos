"""Independently reconstruct the pattern counts and replay the recorded boundary cases."""

import argparse
import re
import sys
from collections import defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O, since this replay uses assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from omega4_window import Window


def digits(value, n):
    return tuple((value >> i) & 1 for i in range(n))


def encode(values):
    return sum(bit << i for i, bit in enumerate(values))


def no_triple(d, cycle):
    seq = d + d[:2] if cycle else d
    return all(seq[i:i+3] != (1, 1, 1) for i in range(len(seq) - 2))


def peak_mask(up, cycle):
    if cycle:
        return encode(up[i-1] and not up[i] for i in range(len(up)))
    return encode((0,) + tuple(up[i-1] and not up[i] for i in range(1, len(up))) + (0,))


def cyclic_masks(n):
    result = set()
    for bits in product((0, 1), repeat=n):
        if not no_triple(bits, True) or not any(
                (bits + bits[:3])[i:i+4] == (0, 0, 0, 0) for i in range(n)):
            continue
        result.add(min(encode(seq[i:] + seq[:i]) for i in range(n) for seq in (bits, bits[::-1])))
    return result


def children(parents, n, cycle):
    stages = set()
    for word, mask in parents:
        u, d = digits(word, n-1), digits(mask, n)
        for lo, hi in product((0, 1), repeat=2):
            if cycle:
                signs = u + (lo, hi)
                extensions = [d + (bit,) for bit in (0, 1)]
            else:
                signs = (lo,) + u + (hi,)
                extensions = [(a,) + d + (b,) for a, b in product((0, 1), repeat=2)]
            if cycle and len(set(signs)) == 1:
                continue
            peaks = peak_mask(signs, cycle)
            for double in extensions:
                mask = encode(double)
                if no_triple(double, cycle) and not (peaks & mask):
                    stages.add((encode(signs), mask))
    return stages


def read_log(path):
    bases, residuals, stages = defaultdict(dict), defaultdict(dict), {}
    header_masks = {}
    section = None
    lines = path.read_text().splitlines()
    assert lines[-2:] == ["$ sh run_all.sh omega4_census.log", "rc=0"]
    for line in lines[:-2]:
        if m := re.fullmatch(r"(cycle|path) n=(\d+) orientations=(\d+) pattern_representatives=(\d+)", line):
            kind, n, words, masks = m[1], int(m[2]), int(m[3]), int(m[4])
            section = (kind, n)
            assert section not in header_masks
            assert words == ((1 << n) - 2 if kind == "cycle" else 1 << (n - 1))
            header_masks[section] = masks
        elif m := re.fullmatch(r"D=(\d+) words=(\d+) failures=(\d+) min_margin=(-?\d+)/(\d+) first_word=(\d+)", line):
            d, words, failures, margin, denom, witness = map(int, m.groups())
            assert d not in bases[section] and failures == 0 and margin >= 0
            assert denom == 1 << (section[1] - d.bit_count())
            bases[section][d] = (words, margin, witness)
        elif m := re.fullmatch(r"extend (\d+) (\d+) (\d+) (-?\d+)", line):
            n, w, d, score = map(int, m.groups())
            assert (w, d) not in residuals[n] and score < 0
            residuals[n][w, d] = score
        elif m := re.fullmatch(r"(?:window|closure) n=(\d+) orientations=(\d+) masks=(\d+) cases=(\d+) uncertified=(\d+) min_numerator=(-?\d+)", line):
            n, *values = map(int, m.groups())
            assert n not in stages
            stages[n] = tuple(values)
        else:
            match = re.fullmatch(r"pattern_orientation_pairs=(\d+) uncertified=0", line)
            assert match and len(bases[section]) == header_masks[section], line
            assert int(match[1]) == sum(row[0] for row in bases[section].values())
    assert set(bases) == {("cycle", 13), ("cycle", 15), ("path", 14)}
    assert set(stages) == {14, 16, 17, 18}
    return bases, residuals, stages


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--log", type=Path, default=HERE / "logs/omega4_census.log")
    args = ap.parse_args()
    bases, residual, stages = read_log(args.log)
    for n in (13, 15):
        base = bases["cycle", n]
        assert set(base) == cyclic_masks(n)
        peaks = [peak_mask(digits(w, n), True) for w in range(1, (1 << n)-1)]
        model = Window(n, True)
        for d, (reported, margin, witness) in base.items():
            assert sum(not (p & d) for p in peaks) == reported
            assert 0 < witness < (1 << n)-1 and not (peaks[witness-1] & d)
            assert model.certificate(witness, d) == margin
        print(f"C{n}: {len(base)} dihedral representatives, all per-mask orientation counts "
              "and all minimum-margin witnesses reproduced", flush=True)

    path = Window(14, False)
    all_margins = [path.certificate(w, 0) for w in range(1 << 13)]
    want = (len(all_margins), min(all_margins), all_margins.index(min(all_margins)))
    assert bases["path", 14] == {0: want}
    print(f"All-one path: {want[0]} orientations independently evaluated, minimum {want[1]}/16384",
          flush=True)

    patterns = [encode(d) for d in product((0, 1), repeat=14)
                if no_triple(d, False) and not any(d[5:9])]
    peaks = [peak_mask(digits(w, 13), False) for w in range(1 << 13)]
    total = sum(not (p & d) for p in peaks for d in patterns)
    assert stages[14][:4] == (len(peaks), len(patterns), total, len(residual[14]))
    assert min(residual[14].values()) == stages[14][4]
    grouped = defaultdict(list)
    for (word, d), score in residual[14].items():
        assert d in patterns and not (peaks[word] & d)
        grouped[word].append((d, score))
    for word, records in grouped.items():
        _, forced = path.columns(word)
        for d, score in records:
            valid, cap = path.split_columns(forced, d)
            assert path.margin(valid.bit_count(), *path.upper_costs(d, valid, cap)) == score
    print(f"Mixed 14-window: {total} eligible pairs counted independently, "
          f"all {len(residual[14])} recorded negative margins reproduced", flush=True)

    for old, n in ((14, 16), (16, 17), (16, 18)):
        cycle = n == 17
        cases = children(residual[old], old, cycle)
        words_by_mask = defaultdict(list)
        for w, d in cases:
            words_by_mask[d].append(w)
        checked = {}
        smallest = None
        for d, words in words_by_mask.items():
            model = Window(n, cycle, d)
            for w in words:
                score = model.certificate(w, d)
                smallest = score if smallest is None else min(smallest, score)
                if score < 0:
                    checked[w, d] = score
        assert stages[n] == (len({w for w, d in cases}), len(words_by_mask), len(cases),
                             len(checked), smallest)
        assert checked == residual[n]
        print(f"{'Closure' if cycle else 'Window'} {n}: all {len(cases)} extensions generated "
              f"and rescored independently, {len(checked)} uncertified", flush=True)
    assert not residual[17] and not residual[18]
    print("ALL REPLAY CHECKS PASSED")


if __name__ == "__main__":
    main()
