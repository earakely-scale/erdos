"""Per-family range of best/(delta*sqrt m) and best/sqrt(delta*m) over the CSVs.
Usage: python3 summarize.py results_small.csv results_large.csv"""
import csv, re, sys
fam = {}
for p in sys.argv[1:]:
    for r in csv.DictReader(open(p)):
        if r["best"] == "TIMEOUT":
            fam.setdefault(re.sub(r"\d+$", "", r["family"]), []).append(None); continue
        fam.setdefault(re.sub(r"\d+$", "", r["family"]), []).append(
            (float(r["best/(delta*sqrt m)"]), float(r["best/sqrt(delta*m)"]), float(r["delta"])))
print("| family | solved | timeouts | F/(δ√m) | F/√(δm) |")
print("|---|---|---|---|---|")
for k, v in fam.items():
    s = [x for x in v if x]
    print(f"| {k} | {len(s)} | {len(v)-len(s)} | {min(x[0] for x in s):.2f}–{max(x[0] for x in s):.2f} "
          f"| {min(x[1] for x in s):.2f}–{max(x[1] for x in s):.2f} |")
dense = [x for v in fam.values() for x in v if x and x[2] >= 0.4]
print(f"\nall instances with δ ≥ 0.4: F/(δ√m) min {min(x[0] for x in dense):.2f}")
