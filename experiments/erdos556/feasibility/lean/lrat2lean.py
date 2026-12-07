"""DIMACS CNF + textual LRAT -> Lean file checking it by kernel `decide`."""
import sys
cnf_path, lrat_path, name = sys.argv[1:4]
cls = []
for line in open(cnf_path):
    if line.startswith(("p", "c")) or not line.strip():
        continue
    lits = [int(t) for t in line.split()][:-1]
    cls.append("[" + ",".join(f"({abs(l)-1},{'true' if l > 0 else 'false'})" for l in lits) + "]")
acts = []
for line in open(lrat_path):
    t = line.split()
    if not t:
        continue
    if t[1] == "d":
        acts.append(".del #[" + ",".join(t[2:-1]) + "]")
        continue
    i = int(t[0]); k = t.index("0", 1)
    lits = t[1:k]; hints = t[k + 1:-1]
    assert all(int(h) > 0 for h in hints), "RAT hints not supported"
    if lits:
        acts.append(f".addRup {i} #[{','.join(lits)}] #[{','.join(hints)}]")
    else:
        acts.append(f".addEmpty {i} #[{','.join(hints)}]")
print("import Std.Tactic.BVDecide")
print("open Std.Tactic.BVDecide Std.Sat")
print(f"def {name}_cnf : CNF Nat := ⟨#[{','.join(cls)}]⟩")
print(f"def {name}_proof : Array LRAT.IntAction := #[{','.join(acts)}]")
print(f"set_option maxRecDepth 100000 in")
print(f"theorem {name}_unsat : {name}_cnf.Unsat :=")
print(f"  LRAT.check_sound {name}_proof {name}_cnf (by decide +kernel)")
print(f"#print axioms {name}_unsat")
