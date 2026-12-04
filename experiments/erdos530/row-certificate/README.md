# Generators for the Lean row certificate of the 1/135 row (Erdős #530, 427/428)

`ErdosSwarm/Erdos530Gap428/RowCertificate.lean` proves `row_certificate`: for each of
the 1,891 center cells there are integer charges at the 3,782 nodes and a level `c`
with the nodal inequalities and the final inequality of §§3–4 of
`../upper-smaller-k/NOTES.md`. This folder has the scripts that produced the data
files of that proof. Nothing here is trusted by Lean: the kernel evaluates the test
`rowCheck` on every cell.

## What is checked where

- **Lean-checked** (axioms `propext`, `Classical.choice`, `Quot.sound`): the statement
  `row_certificate`, that is all 7,151,762 nodal inequalities with the ordinates of
  `Data.lean` and the exact grid energy of the stored charges.
- **Computation only** (not used by the proof): the floating solve in `gen_w.py` and the
  Python model `model.py` of the Lean test, used to choose the level of each cell.

## Files

| Script | Output |
|---|---|
| `gen_tables.py` | `RowTables.lean`: forward and reverse scores at the 1,344 distances, rounded down at 2⁻²⁰ |
| `gen_consts.py` | `RowConsts.lean`: the six window tables with 96-bit digits |
| `gen_w.py` | `A_all.npy` (28 MB, not stored): charges of all cells in units 2⁻²⁰, from the active-set solver in `solver.py` (a copy of the independent verifier of the note) |
| `model.py`, `sim.py` | exact integer model of `rowCheck`: `level(i, a)` returns the level and the slack of the final inequality |
| `encode.py` | the storage format of `RowDecode.lean` and an exact model of `decode` |
| `gen_shards.py` | `RowData/C00.lean … C59.lean` and `RowCertificate.lean` |

To regenerate (Python 3.10+, NumPy; about 4 and 9 minutes on four cores):

    cd experiments/erdos530/row-certificate
    python3 gen_tables.py > ../../../ErdosSwarm/Erdos530Gap428/RowTables.lean
    python3 gen_consts.py > ../../../ErdosSwarm/Erdos530Gap428/RowConsts.lean
    python3 gen_w.py
    python3 gen_shards.py ../../../ErdosSwarm/Erdos530Gap428

## Storage format

The charges of a cell are multiples of a quantum `q` (8 for 1,890 cells, 4 for cell 0).
Their second differences divided by `q` are stored in 2-bit fields with values
−1, …, 2; the other second differences (72 per cell on average, near the center, in
the two boundary layers and at the kinks of the kernel) are additive corrections with
a 12-bit node and a 20-bit value. The data is 4.66 million hex digits.

## Margins

In the units of the final inequality (the bound to beat is 2s(s + peak/10⁴) ≈ 2722.7),
the stored charges leave a slack of at least 5.47 (cell 0, quantum 4); with unrounded
quantum-1 charges the slack of cell 0 is 12.95, which is 0.1755 after division by 2s.
The kernel needs about 0.25 s per cell.
