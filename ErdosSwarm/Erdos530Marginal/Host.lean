import ErdosSwarm.Erdos530Gap9295.Probability

/-!
# The exact-size host for the squared-marginal bound on Erdős #530

On the host of `64N` points with retention `1/64`, the survivor count has a mode at `N`.
The general binomial estimate `Erdos530Gap9295.exact_size_mass_of_lt_one` bounds its mass.
-/

namespace ErdosSwarm.Erdos530Marginal

open ErdosSwarm.Erdos530Gap
open scoped Classical

noncomputable section

/-- Deletion probability `63/64`, so the retention is `q = 1/64`. -/
def delta : unitInterval := ⟨63 / 64, by constructor <;> norm_num⟩
def q : ℝ := 1 - (delta : ℝ)

def survivors (M : ℕ) (ω : Mask (host M)) := host M \ deleted (host M) ω
/-- The host `[1, ⌊N/q⌋] = [1, 64N]`. -/
def hostM (N : ℕ) : ℕ := ⌊(N : ℝ) / q⌋₊

/-- H1. The probability that exactly `N` points survive is at least `1 / (hostM N + 1)`. -/
theorem exact_size_mass (N : ℕ) :
    let M := hostM N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} :=
  Erdos530Gap9295.exact_size_mass_of_lt_one delta (by norm_num [delta]) N

end

end ErdosSwarm.Erdos530Marginal
