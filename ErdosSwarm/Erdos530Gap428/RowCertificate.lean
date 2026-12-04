import ErdosSwarm.Erdos530Gap428.RowData.C00
import ErdosSwarm.Erdos530Gap428.RowData.C01
import ErdosSwarm.Erdos530Gap428.RowData.C02
import ErdosSwarm.Erdos530Gap428.RowData.C03
import ErdosSwarm.Erdos530Gap428.RowData.C04
import ErdosSwarm.Erdos530Gap428.RowData.C05
import ErdosSwarm.Erdos530Gap428.RowData.C06
import ErdosSwarm.Erdos530Gap428.RowData.C07
import ErdosSwarm.Erdos530Gap428.RowData.C08
import ErdosSwarm.Erdos530Gap428.RowData.C09
import ErdosSwarm.Erdos530Gap428.RowData.C10
import ErdosSwarm.Erdos530Gap428.RowData.C11
import ErdosSwarm.Erdos530Gap428.RowData.C12
import ErdosSwarm.Erdos530Gap428.RowData.C13
import ErdosSwarm.Erdos530Gap428.RowData.C14
import ErdosSwarm.Erdos530Gap428.RowData.C15
import ErdosSwarm.Erdos530Gap428.RowData.C16
import ErdosSwarm.Erdos530Gap428.RowData.C17
import ErdosSwarm.Erdos530Gap428.RowData.C18
import ErdosSwarm.Erdos530Gap428.RowData.C19
import ErdosSwarm.Erdos530Gap428.RowData.C20
import ErdosSwarm.Erdos530Gap428.RowData.C21
import ErdosSwarm.Erdos530Gap428.RowData.C22
import ErdosSwarm.Erdos530Gap428.RowData.C23
import ErdosSwarm.Erdos530Gap428.RowData.C24
import ErdosSwarm.Erdos530Gap428.RowData.C25
import ErdosSwarm.Erdos530Gap428.RowData.C26
import ErdosSwarm.Erdos530Gap428.RowData.C27
import ErdosSwarm.Erdos530Gap428.RowData.C28
import ErdosSwarm.Erdos530Gap428.RowData.C29
import ErdosSwarm.Erdos530Gap428.RowData.C30
import ErdosSwarm.Erdos530Gap428.RowData.C31
import ErdosSwarm.Erdos530Gap428.RowData.C32
import ErdosSwarm.Erdos530Gap428.RowData.C33
import ErdosSwarm.Erdos530Gap428.RowData.C34
import ErdosSwarm.Erdos530Gap428.RowData.C35
import ErdosSwarm.Erdos530Gap428.RowData.C36
import ErdosSwarm.Erdos530Gap428.RowData.C37
import ErdosSwarm.Erdos530Gap428.RowData.C38
import ErdosSwarm.Erdos530Gap428.RowData.C39
import ErdosSwarm.Erdos530Gap428.RowData.C40
import ErdosSwarm.Erdos530Gap428.RowData.C41
import ErdosSwarm.Erdos530Gap428.RowData.C42
import ErdosSwarm.Erdos530Gap428.RowData.C43
import ErdosSwarm.Erdos530Gap428.RowData.C44
import ErdosSwarm.Erdos530Gap428.RowData.C45
import ErdosSwarm.Erdos530Gap428.RowData.C46
import ErdosSwarm.Erdos530Gap428.RowData.C47
import ErdosSwarm.Erdos530Gap428.RowData.C48
import ErdosSwarm.Erdos530Gap428.RowData.C49
import ErdosSwarm.Erdos530Gap428.RowData.C50
import ErdosSwarm.Erdos530Gap428.RowData.C51
import ErdosSwarm.Erdos530Gap428.RowData.C52
import ErdosSwarm.Erdos530Gap428.RowData.C53
import ErdosSwarm.Erdos530Gap428.RowData.C54
import ErdosSwarm.Erdos530Gap428.RowData.C55
import ErdosSwarm.Erdos530Gap428.RowData.C56
import ErdosSwarm.Erdos530Gap428.RowData.C57
import ErdosSwarm.Erdos530Gap428.RowData.C58
import ErdosSwarm.Erdos530Gap428.RowData.C59
import ErdosSwarm.Erdos530Gap428.GridConvolution

/-!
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
theorem row_cells (i : ℕ) (hi : i < 1891) : ∃ c A, rowCheck i c A = true := by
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
  by_cases h12 : i < 416
  · exact shard12 i (by omega) h12
  by_cases h13 : i < 448
  · exact shard13 i (by omega) h13
  by_cases h14 : i < 480
  · exact shard14 i (by omega) h14
  by_cases h15 : i < 512
  · exact shard15 i (by omega) h15
  by_cases h16 : i < 544
  · exact shard16 i (by omega) h16
  by_cases h17 : i < 576
  · exact shard17 i (by omega) h17
  by_cases h18 : i < 608
  · exact shard18 i (by omega) h18
  by_cases h19 : i < 640
  · exact shard19 i (by omega) h19
  by_cases h20 : i < 672
  · exact shard20 i (by omega) h20
  by_cases h21 : i < 704
  · exact shard21 i (by omega) h21
  by_cases h22 : i < 736
  · exact shard22 i (by omega) h22
  by_cases h23 : i < 768
  · exact shard23 i (by omega) h23
  by_cases h24 : i < 800
  · exact shard24 i (by omega) h24
  by_cases h25 : i < 832
  · exact shard25 i (by omega) h25
  by_cases h26 : i < 864
  · exact shard26 i (by omega) h26
  by_cases h27 : i < 896
  · exact shard27 i (by omega) h27
  by_cases h28 : i < 928
  · exact shard28 i (by omega) h28
  by_cases h29 : i < 960
  · exact shard29 i (by omega) h29
  by_cases h30 : i < 992
  · exact shard30 i (by omega) h30
  by_cases h31 : i < 1024
  · exact shard31 i (by omega) h31
  by_cases h32 : i < 1056
  · exact shard32 i (by omega) h32
  by_cases h33 : i < 1088
  · exact shard33 i (by omega) h33
  by_cases h34 : i < 1120
  · exact shard34 i (by omega) h34
  by_cases h35 : i < 1152
  · exact shard35 i (by omega) h35
  by_cases h36 : i < 1184
  · exact shard36 i (by omega) h36
  by_cases h37 : i < 1216
  · exact shard37 i (by omega) h37
  by_cases h38 : i < 1248
  · exact shard38 i (by omega) h38
  by_cases h39 : i < 1280
  · exact shard39 i (by omega) h39
  by_cases h40 : i < 1312
  · exact shard40 i (by omega) h40
  by_cases h41 : i < 1344
  · exact shard41 i (by omega) h41
  by_cases h42 : i < 1376
  · exact shard42 i (by omega) h42
  by_cases h43 : i < 1408
  · exact shard43 i (by omega) h43
  by_cases h44 : i < 1440
  · exact shard44 i (by omega) h44
  by_cases h45 : i < 1472
  · exact shard45 i (by omega) h45
  by_cases h46 : i < 1504
  · exact shard46 i (by omega) h46
  by_cases h47 : i < 1536
  · exact shard47 i (by omega) h47
  by_cases h48 : i < 1568
  · exact shard48 i (by omega) h48
  by_cases h49 : i < 1600
  · exact shard49 i (by omega) h49
  by_cases h50 : i < 1632
  · exact shard50 i (by omega) h50
  by_cases h51 : i < 1664
  · exact shard51 i (by omega) h51
  by_cases h52 : i < 1696
  · exact shard52 i (by omega) h52
  by_cases h53 : i < 1728
  · exact shard53 i (by omega) h53
  by_cases h54 : i < 1760
  · exact shard54 i (by omega) h54
  by_cases h55 : i < 1792
  · exact shard55 i (by omega) h55
  by_cases h56 : i < 1824
  · exact shard56 i (by omega) h56
  by_cases h57 : i < 1856
  · exact shard57 i (by omega) h57
  by_cases h58 : i < 1888
  · exact shard58 i (by omega) h58
  exact shard59 i (by omega) hi

set_option linter.unusedVariables false in
theorem row_certificate (conv : type_of% @grid_convolution) (i : Cell) :
    ∃ (a : Node → ℤ) (c : ℚ), 0 < c ∧ (∀ j, c ≤ ordinate i j + gridPotential a j) ∧
      2 * s * (s + peak / 10000) <
        2 * 134 * c - gridEnergy a - 135 * area - centerWeight / 10 ^ 14 := by
  obtain ⟨c, A, h⟩ := row_cells i.val i.isLt
  exact row_of_check i.isLt h

end ErdosSwarm.Erdos530Gap428
