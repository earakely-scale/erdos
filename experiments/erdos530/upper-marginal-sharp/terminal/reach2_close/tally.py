"""Updated totals over the final graphs. Atom verdicts come from this folder's logs (dd0.log, red.log, lift7.log and
any ddv2_<i>.log that finished); the graph status uses REACH2_OPEN's certificates (reach2_open.decided).
A graph is NOT if one of its atoms is NOT, h-perfect if all its open atoms are now h-perfect, else undecided.
Usage: python3 -IB tally.py"""
import sys, json, re
from pathlib import Path
HERE = Path(__file__).resolve().parent; T = HERE.parent
sys.path[:0] = [str(T), str(T.parents[1]/"terminal-census")]
import reach2_open as RO
dec = RO.decided(T/"reach2_open_sub14.log") | RO.decided(T/"reach2_open_clip15.log") | RO.decided(T/"reach2_open_subB14.log")
G = json.load(open(HERE/"open_graphs.json"))
verdict = {}
if "-> h-perfect" in (HERE/"dd0.log").read_text(): verdict[0] = ("h-perfect", "complete DD vertex enumeration [exact computation]")
for ln in (HERE/"red.log").read_text().splitlines():
    m = re.match(r"idx (\d+) .*fractional 0;", ln)
    if m: verdict[int(m[1])] = ("h-perfect", "chain lemma [paper proof] + DD of the reduced graph [exact computation]")
for ln in (HERE/"lift7.log").read_text().splitlines():
    m = re.match(r"idx (\d+) .*-> NOT h-perfect", ln)
    if m: verdict[int(m[1])] = ("NOT", "lifted fractional vertex, census.check_point [exact computation]")
for p in sorted(HERE.glob("ddv2_*.log")):
    i = int(p.stem.split("_")[1]); t = p.read_text()
    if "-> h-perfect" in t: verdict[i] = ("h-perfect", "complete DD vertex enumeration [exact computation]")
    elif "fractional vertex:" in t: verdict[i] = ("NOT?", "DD fractional vertex (needs check_point)")
atoms = {}
for i, g in enumerate(G):
    for key in g["keys"]:
        head = key.rsplit(" atom ", 1)[0]
        atoms.setdefault(head, []).append((key, i))
cnt = {"h-perfect": 0, "NOT": 0, "undecided": 0}
for head in sorted(atoms):
    if any(k.startswith(head + " atom ") for k in dec):
        print(f"{head}: already NOT by REACH2_OPEN (skipped)"); continue
    vs = [verdict.get(i, ("open", "")) for _, i in atoms[head]]
    st = "NOT" if any(v[0] == "NOT" for v in vs) else "h-perfect" if all(v[0] == "h-perfect" for v in vs) else "undecided"
    cnt[st] += 1
    print(f"{head}: atoms {[f'{G[i][chr(110)]}/{G[i][chr(109)]}' for _, i in atoms[head]]} -> {st}")
print("formerly undecided graphs (a)+(b):", sum(cnt.values()), cnt)
tot = sum(cnt.values())
print(f"NOTE: REACH2_OPEN.md counted 13 undecided graphs (9 from (a)); the logs give {tot} distinct undecided graph headers")
print(f"updated totals (REACH2_OPEN baseline 1430/57, plus this file): {1430 + cnt['h-perfect']} h-perfect, {57 + cnt['NOT']} NOT, {cnt['undecided']} undecided")
