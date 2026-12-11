import ErdosSwarm.Erdos530Gap93.Mid.L696
import ErdosSwarm.Erdos530Gap93.Mid.L704
import ErdosSwarm.Erdos530Gap93.Mid.L712
import ErdosSwarm.Erdos530Gap93.Mid.L720
import ErdosSwarm.Erdos530Gap93.Mid.L728
import ErdosSwarm.Erdos530Gap93.Mid.L736
import ErdosSwarm.Erdos530Gap93.Mid.L744
import ErdosSwarm.Erdos530Gap93.Mid.L752
import ErdosSwarm.Erdos530Gap93.Mid.L760
import ErdosSwarm.Erdos530Gap93.Mid.L768
import ErdosSwarm.Erdos530Gap93.Mid.L776
import ErdosSwarm.Erdos530Gap93.Mid.L784
import ErdosSwarm.Erdos530Gap93.Mid.L792
import ErdosSwarm.Erdos530Gap93.Mid.L800
import ErdosSwarm.Erdos530Gap93.Mid.L808
import ErdosSwarm.Erdos530Gap93.Mid.L816
import ErdosSwarm.Erdos530Gap93.Mid.L824
import ErdosSwarm.Erdos530Gap93.Mid.L832
import ErdosSwarm.Erdos530Gap93.Mid.L840
import ErdosSwarm.Erdos530Gap93.Mid.L848
import ErdosSwarm.Erdos530Gap93.Mid.L856
import ErdosSwarm.Erdos530Gap93.Mid.L864
import ErdosSwarm.Erdos530Gap93.Mid.L872
import ErdosSwarm.Erdos530Gap93.Mid.L880
import ErdosSwarm.Erdos530Gap93.Mid.L888
import ErdosSwarm.Erdos530Gap93.Mid.L896
import ErdosSwarm.Erdos530Gap93.Mid.L904
import ErdosSwarm.Erdos530Gap93.Mid.L912
import ErdosSwarm.Erdos530Gap93.Mid.L920
import ErdosSwarm.Erdos530Gap93.Mid.L928
import ErdosSwarm.Erdos530Gap93.Mid.L936
import ErdosSwarm.Erdos530Gap93.Mid.L944
import ErdosSwarm.Erdos530Gap93.Mid.L952
import ErdosSwarm.Erdos530Gap93.Mid.L960
import ErdosSwarm.Erdos530Gap93.Mid.L968
import ErdosSwarm.Erdos530Gap93.Mid.L976
import ErdosSwarm.Erdos530Gap93.Mid.L984
import ErdosSwarm.Erdos530Gap93.Mid.L992
import ErdosSwarm.Erdos530Gap93.Mid.L1000
import ErdosSwarm.Erdos530Gap93.Mid.L1008
import ErdosSwarm.Erdos530Gap93.Mid.L1016

/-!
# Edge rows at the progression lengths 696 through 1016 for Erdős #530

Every multiple of eight from 696 through 1016 has its own module `Mid.L<n>`, which replays the
endpoint lists of `experiments/erdos530/plan-93/mid-ends.txt` in the kernel, one center at a
time. This module collects the 41 lengths into one statement.
-/

namespace ErdosSwarm.Erdos530Gap93.LengthsMid

/-- Every center of every length `n` with `696 ≤ n ≤ 1016` and `8 ∣ n` has rows at all its
edge shifts. -/
theorem lengthRows {n : ℕ} (h₀ : 696 ≤ n) (h₁ : n ≤ 1016) (h₈ : 8 ∣ n) :
    EdgeCenters.LengthRows n := by
  obtain ⟨m, rfl⟩ := h₈
  have hm₀ : 87 ≤ m := by omega
  have hm₁ : m ≤ 127 := by omega
  interval_cases m
  exacts [Mid.L696.lengthRows,
    Mid.L704.lengthRows,
    Mid.L712.lengthRows,
    Mid.L720.lengthRows,
    Mid.L728.lengthRows,
    Mid.L736.lengthRows,
    Mid.L744.lengthRows,
    Mid.L752.lengthRows,
    Mid.L760.lengthRows,
    Mid.L768.lengthRows,
    Mid.L776.lengthRows,
    Mid.L784.lengthRows,
    Mid.L792.lengthRows,
    Mid.L800.lengthRows,
    Mid.L808.lengthRows,
    Mid.L816.lengthRows,
    Mid.L824.lengthRows,
    Mid.L832.lengthRows,
    Mid.L840.lengthRows,
    Mid.L848.lengthRows,
    Mid.L856.lengthRows,
    Mid.L864.lengthRows,
    Mid.L872.lengthRows,
    Mid.L880.lengthRows,
    Mid.L888.lengthRows,
    Mid.L896.lengthRows,
    Mid.L904.lengthRows,
    Mid.L912.lengthRows,
    Mid.L920.lengthRows,
    Mid.L928.lengthRows,
    Mid.L936.lengthRows,
    Mid.L944.lengthRows,
    Mid.L952.lengthRows,
    Mid.L960.lengthRows,
    Mid.L968.lengthRows,
    Mid.L976.lengthRows,
    Mid.L984.lengthRows,
    Mid.L992.lengthRows,
    Mid.L1000.lengthRows,
    Mid.L1008.lengthRows,
    Mid.L1016.lengthRows]

end ErdosSwarm.Erdos530Gap93.LengthsMid
