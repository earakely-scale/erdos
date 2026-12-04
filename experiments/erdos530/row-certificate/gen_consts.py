# generates erdos/ErdosSwarm/Erdos530Gap428/RowConsts.lean: the six window tables with 96-bit digits
def wDir(f, m):
    if f: return 134*max(1344-m,0)+1342*max(672-m,0)+5080*max(336-m,0)+18696*max(168-m,0)+47376*max(84-m,0)+101600*max(42-m,0)+68064*max(14-m,0)+583145472*max(1-m,0)
    return 4*max(672-m,0)+1392*max(336-m,0)+1352*max(168-m,0)+11504*max(84-m,0)+77440*max(42-m,0)+36096*max(14-m,0)+538288128*max(1-m,0)
def tab(f, m):
    w = wDir(f, m)
    return min((2**20*3689*(134400*l*(l+1)+w)) // (13440000*(l+1)) for l in range(135))
p = [tab(True, m) if m >= 1 else 0 for m in range(1344)]
q = [tab(False, m) if m >= 1 else 0 for m in range(1344)]
pk = lambda v: hex(sum(x << (96*k) for k, x in enumerate(v)))
items = [
 ("winP0", "winP", "Forward window scores", pk(p)),
 ("winP1", "(fun m => m * winP m)", "Forward window scores times the distance", pk([m*p[m] for m in range(1344)])),
 ("winQ0", "winQ", "Reverse window scores", pk(q)),
 ("revP0", "revP", "Forward window scores, read backwards", pk([p[1343-t] for t in range(1344)])),
 ("revP1", "(fun t => t * revP t)", "Backward forward scores times the index", pk([t*p[1343-t] for t in range(1344)])),
 ("revQ0", "revQ", "Reverse window scores, read backwards", pk([q[1343-t] for t in range(1344)])),
]
print('''import ErdosSwarm.Erdos530Gap428.RowVector

/-!
# Window tables with 96-bit digits for the row certificate of Erdős #530

The six packed tables used by `ev_rightW` and `ev_leftW`, as literals. The kernel
rebuilds each of them from the score tables. The literals are produced by
`gen_consts.py` in `experiments/erdos530/row-certificate/`.
-/

namespace ErdosSwarm.Erdos530Gap428

open Packed
''')
for name, f, doc, lit in items:
    print(f'''/-- {doc}, 96 bits each. -/
def {name} : ℕ := {lit}

theorem {name}_eq : {name} = ev 96 {f} 1344 := by
  have h : evAcc 96 {f} 1344 0 = {name} := by decide +kernel
  rw [← h, evAcc_zero]
''')
print("end ErdosSwarm.Erdos530Gap428")
