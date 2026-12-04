"""Write ErdosSwarm/Erdos530Gap103/GridData/C00.lean ... and GridCertificate.lean.

Usage: python3 gen_shards.py <path to ErdosSwarm/Erdos530Gap103>

For each centre i = 0..384 of row R = 32 the charges of ../upper-new-cover/check.py are
rounded to units of 1/512000 (model.convert, 12 bits) and stored as one number with 16-bit
fields; the level L and the overlap bound OV are the exact values of the integer model
(model.certificate). The Lean kernel evaluates `gridCheck i L OV (expand ...)` on every centre,
so nothing here is trusted by the proof.
"""
import os
import sys

import consts
import model

SHARD = 32
CENTRES = 385


def main(out):
    raw = model.float_charges()
    assert len(raw) == CENTRES
    cells = []
    worst = None
    for i, r in enumerate(raw):
        A = model.convert(r, consts.BITS)
        assert all(0 <= a < 2**16 for a in A)
        L, EN, OV, margin = model.certificate(i, A, consts.BITS, False)
        I = consts.INT
        assert I["T0"] + EN * I["EN"] + OV * I["OV"] < L * I["L"] + model.node(i) * I["PSI"]
        assert margin > 0
        if worst is None or margin < worst[0]:
            worst = (margin, i)
        cells.append((i, L, OV, sum(a << (16 * j) for j, a in enumerate(A))))
    print(f"least margin {float(worst[0]):.6f} at centre {worst[1]}")
    os.makedirs(os.path.join(out, "GridData"), exist_ok=True)
    shards = [cells[k:k + SHARD] for k in range(0, CENTRES, SHARD)]
    for s, shard in enumerate(shards):
        lo, hi = shard[0][0], shard[-1][0] + 1
        lines = [
            "import ErdosSwarm.Erdos530Gap103.GridCheck", "",
            f"/-! # Stored charges of the centres {lo}, …, {hi - 1} of the `R = 32` grid certificate",
            "of Erdős #530", "",
            "Each centre has its level, its overlap bound, its charges in 16-bit fields (unit",
            "`1/512000`), and the kernel's evaluation of `gridCheck`. Produced by `gen_shards.py` in",
            "`experiments/erdos530/grid-certificate/`. -/", "",
            "namespace ErdosSwarm.Erdos530Gap103.GridData", ""]
        for i, L, OV, packed in shard:
            lines.append(f"theorem cell{i} : gridCheck {i} {L} {OV} (expand {hex(packed)}) = true := by")
            lines.append("  decide +kernel")
            lines.append("")
        alts = " ∨ ".join(f"i = {i}" for i, *_ in shard)
        pats = " | ".join("rfl" for _ in shard)
        wits = ", ".join(f"⟨_, _, _, cell{i}⟩" for i, *_ in shard)
        lines.append(f"theorem shard{s} (i : ℕ) (h₁ : {lo} ≤ i) (h₂ : i < {hi}) :")
        lines.append("    ∃ L OV A, gridCheck i L OV A = true := by")
        lines.append(f"  obtain {pats} : {alts} := by omega")
        lines.append(f"  exacts [{wits}]")
        lines.append("")
        lines.append("end ErdosSwarm.Erdos530Gap103.GridData")
        with open(os.path.join(out, "GridData", f"C{s:02d}.lean"), "w") as f:
            f.write("\n".join(lines) + "\n")
    top = [f"import ErdosSwarm.Erdos530Gap103.GridData.C{s:02d}" for s in range(len(shards))]
    top += ["import ErdosSwarm.Erdos530Gap103.GridBridge", "", HEADER, "",
            "namespace ErdosSwarm.Erdos530Gap103", "", "open Finset GridData", "",
            "/-- Every centre passes the kernel's test with its stored charges. -/",
            "theorem grid_cells (i : ℕ) (hi : i < 385) : ∃ L OV A, gridCheck i L OV A = true := by"]
    for s, shard in enumerate(shards[:-1]):
        top.append(f"  by_cases h{s} : i < {shard[-1][0] + 1}")
        top.append(f"  · exact shard{s} i (by omega) h{s}")
    top.append(f"  exact shard{len(shards) - 1} i (by omega) hi")
    top.append(FOOTER)
    with open(os.path.join(out, "GridCertificate.lean"), "w") as f:
        f.write("\n".join(top))


HEADER = '''/-!
# The grid certificate for the row `R = 32` of Erdős #530 (102/103 plan, brief 7b)

For each of the 385 centres `i ≤ 384` there are charges at the 769 nodes and a level with the
nodal inequalities and the final inequality of §4 of
`experiments/erdos530/upper-new-cover/NOTES.md`, for every orientation and translate of the
envelope. The charges are stored in `GridData/`, files of at most 32 centres. For every centre
the kernel evaluates `gridCheck` (`GridCheck.lean`); `certificate_of_check` (`GridBridge.lean`)
turns each evaluation into the statement, and `grid_lower_of_certificate`
(`GridQuadratic.lean`) gives `grid_lower`. `experiments/erdos530/grid-certificate/` has the
generator.
-/'''

FOOTER = '''
/-- The finite certificate: every centre `i ≤ 384` has charges and a level that beat the target
at every orientation and translate of the envelope. -/
theorem grid_certificate : GridCertificate := by
  intro i hi
  rw [mem_Icc] at hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  have hn : n ≤ 384 := by omega
  obtain ⟨L, OV, A, h⟩ := grid_cells n (by omega)
  exact certificate_of_check hn h

/-- The `R = 32` grid inequality of §4 on the 769 nodes: for every nonnegative mass vector of
total mass at least `31 − 10⁻⁵`, every centre, orientation and translate, the grid functional
exceeds `32 + 2cs² + 14/1000`. -/
theorem grid_lower {u : ℤ → ℝ} (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    {i : ℤ} (hi : i ∈ Icc (0 : ℤ) 768) (right : Bool) (k : ℤ) :
    32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 <
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
          u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
          u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
            vGrid (j - i) * envelope (if right then j - k else k - j)) +
        2 * cCharge * sCoef ^ 2 * psi ((i : ℝ) / 24) :=
  grid_lower_of_certificate grid_certificate hu hmass hi right k

end ErdosSwarm.Erdos530Gap103
'''

if __name__ == "__main__":
    main(sys.argv[1])
