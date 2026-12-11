"""Emit the Lean modules that replay the upper-grid lengths in two dependency chains."""

import argparse
from pathlib import Path

NAMESPACE = "ErdosSwarm.Erdos530Gap93.UpperGrid"
SPLIT = 1184


def bands():
    """Group complete lengths by the number of node positions in their center checks."""
    first = 1024
    positions = 0
    for n in range(first, 1537, 8):
        centers = n // 2 - (n - 768) + 1
        work = (n + 1) * centers
        if n == SPLIT or positions + work > 420_000:
            yield first, n - 8
            first, positions = n, 0
        positions += work
    yield first, 1536


def emit(directory):
    directory.mkdir(parents=True, exist_ok=True)
    groups = list(bands())
    for index, (first, last) in enumerate(groups):
        left = first < SPLIT
        outer = index == 0 or index == len(groups) - 1
        imported = "Check"
        result = f"through{last}" if left else f"from{first}"
        local = result if outer else f"band{first}"
        suffix = ""
        if not outer:
            previous = groups[index - 1 if left else index + 1]
            imported = f"L{previous[0]}"
            if left:
                statement = f"Band 128 {last // 8 + 1} := joinBands through{previous[1]} {local}"
            else:
                statement = f"Band {first // 8} 193 := joinBands {local} from{previous[0]}"
            suffix = f"\ntheorem {result} : {statement}\n"
        heading = f"length {first}" if first == last else f"lengths {first} through {last}"
        source = f"""import {NAMESPACE}.{imported}

/-!
# Kernel replay for {heading} of the upper progression
-/

namespace {NAMESPACE}

certify_upper_band {local} {first} {last}
{suffix}
end {NAMESPACE}
"""
        (directory / f"L{first}.lean").write_text(source)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    emit(parser.parse_args().directory)
