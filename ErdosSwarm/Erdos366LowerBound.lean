import ErdosSwarm.Erdos366Small

/-!
# A lower bound for Erdős Problem 366

`erdos_366_le_1000000` rules out every candidate through one million. Here we express
that result as a lower bound on any solution.
-/

namespace ErdosSwarm.Erdos366Small

/-- Any `n > 0` with `n` 2-full and `n + 1` 3-full exceeds `10⁶`. -/
theorem lt_of_full {n : ℕ} (hn : 0 < n) (h2 : (2).Full n) (h3 : (3).Full (n + 1)) :
    1000000 < n :=
  lt_of_not_ge fun hle => erdos_366_le_1000000 ⟨n, hn, hle, h2, h3⟩

end ErdosSwarm.Erdos366Small
