"""Render the experiment's selected scores and descriptive correlations."""

import argparse
from collections import defaultdict
import csv
import math
from pathlib import Path
import statistics


def ranks(values):
    sorted_indices = sorted(range(len(values)), key=values.__getitem__)
    result = [0.0] * len(values)
    left = 0
    while left < len(values):
        right = left + 1
        while right < len(values) and values[sorted_indices[left]] == values[sorted_indices[right]]:
            right += 1
        for i in sorted_indices[left:right]:
            result[i] = (left + right - 1) / 2
        left = right
    return result


def pearson(x, y):
    mx, my = statistics.mean(x), statistics.mean(y)
    numerator = sum((a - mx) * (b - my) for a, b in zip(x, y))
    denominator = math.sqrt(sum((a - mx)**2 for a in x) * sum((b - my)**2 for b in y))
    return numerator / denominator


def summarize(path):
    groups = defaultdict(list)
    with path.open(newline="") as f:
        for row in csv.DictReader(f):
            groups[(int(row["n"]), row["family"])].append(row)
    correlations = defaultdict(list)
    print("| N | Family | Best grid c | Proxy ± SE | Ruzsa p | Ruzsa score ± SE | "
          "Occupied at c=0.75 ± SE | Pair | Poisson |")
    print("|---:|:---|---:|---:|---:|---:|---:|---:|---:|")
    for (n, family), rows in sorted(groups.items()):
        best_grid = next(r for r in rows if r["best_grid"] == "1")
        best_ruzsa = next(r for r in rows if r["best_ruzsa"] == "1")
        pair = next(r for r in rows if int(r["m"]) == round(3 * n / 4))
        m_grid, m_ruzsa = int(best_grid["m"]), int(best_ruzsa["m"])
        prime = int(best_ruzsa["ruzsa_prime"])
        proxy_factor = 1 / math.sqrt(n * m_grid)
        ruzsa_factor = (prime - 1) / (m_ruzsa * math.sqrt(n))
        occupied = float(pair["validation_mean"])
        excess = (occupied - float(pair["pair_mean"])) / n
        correlations[n].append((int(pair["energy"]) / n**3, int(pair["ap3"]) / n**2, excess))
        print(f"| {n} | {family} | {float(best_grid['c']):.3f} | "
              f"{float(best_grid['validation_mean']) * proxy_factor:.5f} ± "
              f"{float(best_grid['validation_se']) * proxy_factor:.5f} | {prime} | "
              f"{float(best_ruzsa['validation_mean']) * ruzsa_factor:.5f} ± "
              f"{float(best_ruzsa['validation_se']) * ruzsa_factor:.5f} | "
              f"{occupied:.2f} ± {float(pair['validation_se']):.2f} | "
              f"{float(pair['pair_mean']):.2f} | {float(pair['poisson_mean']):.2f} |")
    print("\n| N | Pearson energy | Spearman energy | Pearson 3-AP | Spearman 3-AP |")
    print("|---:|---:|---:|---:|---:|")
    for n, triples in correlations.items():
        energy, ap3, excess = map(list, zip(*triples))
        print(f"| {n} | {pearson(energy, excess):.3f} | {pearson(ranks(energy), ranks(excess)):.3f} | "
              f"{pearson(ap3, excess):.3f} | {pearson(ranks(ap3), ranks(excess)):.3f} |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path, nargs="?", default=Path("occupancy.csv"))
    summarize(parser.parse_args().csv)
