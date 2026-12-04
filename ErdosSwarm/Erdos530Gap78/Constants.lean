import ErdosSwarm.Erdos530Gap78.Data

/-!
# Constants of stage 2 of the 77/78 plan (`upper-smaller-k2/NOTES.md` §3)

`eta` and `host78`, moved verbatim from `Plan.lean` so that the assembly
(`Assembly.lean`, brief B5) can use them from a sorry-free module. `refinedLog`, `delta`,
`tilt` and `level532` are in `Data.lean`.
-/

namespace ErdosSwarm.Erdos530Gap78

noncomputable section

/-- `η = 10⁻⁹`: the slack of the host size, as in the 102/103 row. -/
def eta : ℝ := 1 / 10 ^ 9

/-- `M = ⌊N/(1 − δ − η)⌋`. -/
def host78 (N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (delta : ℝ) - eta)⌋₊

end

end ErdosSwarm.Erdos530Gap78
