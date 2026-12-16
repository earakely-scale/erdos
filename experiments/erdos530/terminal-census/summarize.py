"""Markdown table from census_<M>.log files (run_census.py output).  Usage: python3 -I summarize.py census_*.log"""
import json, sys
print("| M | target | \\|I\\| | h | \\|C1\\| | L1 | \\|F1\\| | \\|U1\\| | \\|C2\\| | stage, L | n | e | Δ | largest comp | holes (len: count) | odd antiholes | odd wheels | claws | atoms | h-perfect | delete lb/ub |")
print("|---:|---|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|---:|---:|---|---|---|---:|---|---|---|")
for f in sys.argv[1:]:
    for line in open(f):
        if line.startswith('#'): continue
        r = json.loads(line)
        st = f"{r['stage']}, L={r['L']}" + (" (chain)" if r.get('chainL') or r['stage'] == 'second' else "")
        print(f"| {r['M']} | {r['target']} | {r['I']} | {r['h']} | {r['C1']} | {r['L1']} | {r['F1']} | {r['U1']} | {r['C2']} | {st} | "
              f"{r['n']} | {r['e']} | {r['maxdeg']} | {r['bigcomp']} | {r['holes'] or '—'} | {r['antiholes'] or 0} | "
              f"{r['wheels_antiholes'] or 0} | {r['claws']} | {r['atoms_ok'] or '—'} | {r['certified']} | {r['delete_lb']}/{r['delete_ub']} |")
