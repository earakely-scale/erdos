# Generator for the Lean grid certificate of the row R = 32 (Erdős #530, 102/103 plan, brief 7b)

`ErdosSwarm/Erdos530Gap103/GridCertificate.lean` proves `grid_lower`: on the 769 nodes
`0, …, 768` (coordinate `j/24`), every nonnegative mass vector of total mass at least
`31 − 10⁻⁵` makes the grid functional of §4 of `../upper-new-cover/NOTES.md` exceed
`32 + 2cs² + 14/1000`, at every centre, orientation and translate of the envelope. This folder
has the scripts that produced the data files of that proof. Nothing here is trusted by Lean:
the kernel evaluates the test `gridCheck` on each of the 385 centres.

## What is checked where

- **Lean-checked** (axioms `propext`, `Classical.choice`, `Quot.sound`): `grid_lower`, through
  `quadratic_lower`, `kernel_grid_psd`, `grid_lower_of_certificate` (`GridQuadratic.lean`),
  `facts_of_check` (`GridCheck.lean`), `certificate_of_check` (`GridBridge.lean`) and the 385
  evaluations in `GridData/`.
- **Computation only** (not used by the proof): the floating solve of
  `../upper-new-cover/check.py` (`rounded_charges`, NumPy/SciPy) that proposes the charges, and
  the integer model `model.py` of the Lean test, which chooses the level `L` and the overlap
  bound `OV` of each centre.

## Files

| Script | Role |
|---|---|
| `model.py` | imports `../upper-new-cover/check.py`, recomputes its charges for row R = 32 (multiples of 2⁻³², none negative), rounds them to units of 1/512000 and evaluates the Lean test in exact integers: `certificate(i, A, bits, crude)` returns `(L, EN, OV, margin)` |
| `consts.py` | the integer constants written in `gridCheck` (`S_HAT`, `S_HALF`, `C2`, and the final inequality multiplied by `M`) |
| `gen_shards.py` | `GridData/C00.lean … C12.lean` (32 centres each) and `GridCertificate.lean` |

To regenerate (Python 3.10+, NumPy, SciPy; under a minute):

    cd experiments/erdos530/grid-certificate
    python3 model.py                                   # margins of the variants tried (model.log)
    python3 consts.py                                  # the constants of gridCheck
    python3 gen_shards.py ../../../ErdosSwarm/Erdos530Gap103

`gen_shards.py` prints the least margin of the final inequality over the centres
(0.003770 at centre 12 with 12-bit charges; check.py's own figure with 32-bit charges is
0.004274 in this model).

## The test

Charges `A_j` are integers in units of 1/512000, stored in 16-bit fields and moved to 96-bit
digits by `expand`. With `kap` = 29400·W on the grid, `vInt` = 588000·vGrid and
`envN` = 12000·envelope:

- one product `A · kernelK` gives every potential `P_j = 29400·512000·(Ga)_j`
  (`kernelK = 17·ones(168)² + 225792·2^(96·167)`: the broad tent is the square of a repunit);
- two guard-bit tests give `L ≤ P_j + ŝ·kap(j − i)` and `L ≤ P_j + (ŝ/2)·kap(j − i) + C2` at all
  nodes, the two branches of `s·z = s·min(W, W/2 + c)`, `ŝ = 4991488 = s·512000`,
  `C2 = ⌊s·c·29400·512000⌋`;
- two guard-bit tests bound by `OV` every coefficient of `(A·vInt) · envN` and of
  `(A·vInt) · envR`: the correlation with every translate of the envelope, both orientations;
- the final inequality uses the exact energy `∑ A_j P_j` (`dotL`).

The cruder overlap bound with `vGrid` replaced by its cap `c` fails (margin −0.11), and 8-bit
charges fail (−0.004); 10 bits leave 0.0022, 12 bits 0.0038.
