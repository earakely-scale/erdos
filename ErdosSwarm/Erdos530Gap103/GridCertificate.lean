import ErdosSwarm.Erdos530Gap103.GridData.C00
import ErdosSwarm.Erdos530Gap103.GridData.C01
import ErdosSwarm.Erdos530Gap103.GridData.C02
import ErdosSwarm.Erdos530Gap103.GridData.C03
import ErdosSwarm.Erdos530Gap103.GridData.C04
import ErdosSwarm.Erdos530Gap103.GridData.C05
import ErdosSwarm.Erdos530Gap103.GridData.C06
import ErdosSwarm.Erdos530Gap103.GridData.C07
import ErdosSwarm.Erdos530Gap103.GridData.C08
import ErdosSwarm.Erdos530Gap103.GridData.C09
import ErdosSwarm.Erdos530Gap103.GridData.C10
import ErdosSwarm.Erdos530Gap103.GridData.C11
import ErdosSwarm.Erdos530Gap103.GridData.C12
import ErdosSwarm.Erdos530Gap103.GridBridge

/-!
# The grid certificate for the row `R = 32` of Erdős #530 (102/103 plan, brief 7b)

For each of the 385 centres `i ≤ 384` there are charges at the 769 nodes and a level with the
nodal inequalities and the final inequality of §4 of
`experiments/erdos530/upper-new-cover/NOTES.md`, for every orientation and translate of the
envelope. The charges are stored in `GridData/`, files of at most 32 centres. For every centre
the kernel evaluates `gridCheck` (`GridCheck.lean`); `certificate_of_check` (`GridBridge.lean`)
turns each evaluation into the statement, and `grid_lower_of_certificate`
(`GridQuadratic.lean`) gives `grid_lower`. `experiments/erdos530/grid-certificate/` has the
generator.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset GridData

/-- Every centre passes the kernel's test with its stored charges. -/
theorem grid_cells (i : ℕ) (hi : i < 385) : ∃ L OV A, gridCheck i L OV A = true := by
  by_cases h0 : i < 32
  · exact shard0 i (by omega) h0
  by_cases h1 : i < 64
  · exact shard1 i (by omega) h1
  by_cases h2 : i < 96
  · exact shard2 i (by omega) h2
  by_cases h3 : i < 128
  · exact shard3 i (by omega) h3
  by_cases h4 : i < 160
  · exact shard4 i (by omega) h4
  by_cases h5 : i < 192
  · exact shard5 i (by omega) h5
  by_cases h6 : i < 224
  · exact shard6 i (by omega) h6
  by_cases h7 : i < 256
  · exact shard7 i (by omega) h7
  by_cases h8 : i < 288
  · exact shard8 i (by omega) h8
  by_cases h9 : i < 320
  · exact shard9 i (by omega) h9
  by_cases h10 : i < 352
  · exact shard10 i (by omega) h10
  by_cases h11 : i < 384
  · exact shard11 i (by omega) h11
  exact shard12 i (by omega) hi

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
