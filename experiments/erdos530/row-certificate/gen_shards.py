# writes ErdosSwarm/Erdos530Gap428/RowData/C00.lean … C59.lean and RowCertificate.lean from A_all.npy
import sys, os, numpy as np
from multiprocessing import Pool
from model import level, n
from encode import encode, decode, B
OUT = sys.argv[1]            # .../ErdosSwarm/Erdos530Gap428
PER = 32; CELLS = 1891; UNIT = 134400*2**40
A = np.load("A_all.npy")
def work(i):
    a = A[:, i]
    for q in (8, 4, 2, 1):
        b, D, m, E = encode(a, q)
        c, sl = level(i, [q*x for x in b])
        if sl >= 3*UNIT or q == 1: break
    assert sl >= 0, (i, sl)
    assert decode(q, m, D, E) == sum((q*x) << (B*k) for k, x in enumerate(b)), i
    return i, q, c, sl / UNIT, D, m, E
if __name__ == "__main__":
    with Pool(4) as pool:
        res = pool.map(work, range(CELLS), chunksize=8)
    os.makedirs(os.path.join(OUT, "RowData"), exist_ok=True)
    shards = [(k, range(lo, min(CELLS, lo + PER))) for k, lo in enumerate(range(0, CELLS, PER))]
    for k, cells in shards:
        lo, hi = cells[0], cells[-1] + 1
        L = [f"import ErdosSwarm.Erdos530Gap428.RowDecode", "",
             f"/-! # Stored charges of cells {lo}, …, {hi-1} of the 1/135 row of Erdős #530", "",
             "Each cell has its 2-bit fields `d`, its corrections `e`, and the kernel's evaluation of",
             "`rowCheck` at the stated level. Produced by `gen_shards.py` in",
             "`experiments/erdos530/row-certificate/`. -/", "",
             "namespace ErdosSwarm.Erdos530Gap428.RowData", ""]
        for i in cells:
            _, q, c, mg, D, m, E = res[i]
            L += [f"def d{i} : ℕ := {hex(D)}", f"def e{i} : ℕ := {hex(E)}",
                  f"theorem cell{i} : rowCheck {i} {c} (decode {q} {m} d{i} e{i}) = true := by decide +kernel", ""]
        alts = " ∨ ".join(f"i = {i}" for i in cells)
        pats = " | ".join("rfl" for _ in cells)
        L += [f"theorem shard{k} (i : ℕ) (h₁ : {lo} ≤ i) (h₂ : i < {hi}) : ∃ c A, rowCheck i c A = true := by",
              f"  obtain {pats} : {alts} := by omega",
              "  exacts [" + ", ".join(f"⟨_, _, cell{i}⟩" for i in cells) + "]", "",
              "end ErdosSwarm.Erdos530Gap428.RowData", ""]
        open(os.path.join(OUT, "RowData", f"C{k:02d}.lean"), "w").write("\n".join(L))
    L = [f"import ErdosSwarm.Erdos530Gap428.RowData.C{k:02d}" for k, _ in shards]
    L += ["import ErdosSwarm.Erdos530Gap428.GridConvolution", "", '''/-!
# The row certificate for the 1/135 row of Erdős #530

For each of the 1,891 center cells there are natural charges at the 3,782 nodes
and a level `c` with the 3,782 nodal inequalities and the final inequality of
§§3–4 of `experiments/erdos530/upper-smaller-k/NOTES.md`. The charges are stored
in `RowData/`, sixty files of at most 32 cells. For every cell the kernel
evaluates `rowCheck` (`RowCheck.lean`): one multiplication of the packed charges
by the packed kernel gives all potentials, one bitwise test gives the nodal
inequalities, and the grid energy is computed exactly. `row_of_check` turns each
evaluation into the statement. The convolution hypothesis is not used.
`experiments/erdos530/row-certificate/` has the generators.
-/

namespace ErdosSwarm.Erdos530Gap428

open RowData

/-- Every cell passes the kernel's test with its stored charges. -/
theorem row_cells (i : ℕ) (hi : i < 1891) : ∃ c A, rowCheck i c A = true := by''']
    for k, cells in shards[:-1]:
        L += [f"  by_cases h{k} : i < {cells[-1]+1}", f"  · exact shard{k} i (by omega) h{k}"]
    k, cells = shards[-1]
    L += [f"  exact shard{k} i (by omega) hi", "", '''set_option linter.unusedVariables false in
theorem row_certificate (conv : type_of% @grid_convolution) (i : Cell) :
    ∃ (a : Node → ℤ) (c : ℚ), 0 < c ∧ (∀ j, c ≤ ordinate i j + gridPotential a j) ∧
      2 * s * (s + peak / 10000) <
        2 * 134 * c - gridEnergy a - 135 * area - centerWeight / 10 ^ 14 := by
  obtain ⟨c, A, h⟩ := row_cells i.val i.isLt
  exact row_of_check i.isLt h

end ErdosSwarm.Erdos530Gap428
''']
    open(os.path.join(OUT, "RowCertificate.lean"), "w").write("\n".join(L))
    qs = np.array([r[1] for r in res]); ms = np.array([r[5] for r in res]); mg = np.array([r[3] for r in res])
    print("cells", len(res), "quantum counts", {int(q): int((qs == q).sum()) for q in (1, 2, 4, 8)},
          "corrections mean", float(ms.mean()), "max", int(ms.max()), "min margin", float(mg.min()), "at cell", int(mg.argmin()))
    print("data hex chars", int(1891*len(res) + 8*ms.sum()))
