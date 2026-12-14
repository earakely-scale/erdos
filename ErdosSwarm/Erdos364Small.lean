import FormalConjectures.ErdosProblems.«364»
import ErdosSwarm.Erdos364BlocksA
import ErdosSwarm.Erdos364BlocksB

/-!
# Erdős Problem 364 for small `n`

FC `erdos_364` (research open) says that no three consecutive integers are all powerful.
`erdos_364_le_1000000` proves it for `n ≤ 1000000`.

By `Erdos364Check.mod_36`, a powerful triple `n, n + 1, n + 2` has `n = 36 q + r` with
`r ∈ {7, 27, 35}`; then `q ≤ 27777`, and the ten kernel blocks in `Erdos364BlocksA/B` cover
`q < 27780`. For each such `n`, `good` finds a prime dividing `n`, `n + 1` or `n + 2` exactly once.
-/

namespace ErdosSwarm.Erdos364Small

open Nat ErdosSwarm.Erdos364Check ErdosSwarm.Erdos364BlocksA ErdosSwarm.Erdos364BlocksB

theorem good36_lt {q : ℕ} (hq : q < 27780) : good36 q = true := by
  by_cases h : q < 2778
  · exact of_block block0 (by omega) (by omega)
  by_cases h : q < 5556
  · exact of_block block1 (by omega) (by omega)
  by_cases h : q < 8334
  · exact of_block block2 (by omega) (by omega)
  by_cases h : q < 11112
  · exact of_block block3 (by omega) (by omega)
  by_cases h : q < 13890
  · exact of_block block4 (by omega) (by omega)
  by_cases h : q < 16668
  · exact of_block block5 (by omega) (by omega)
  by_cases h : q < 19446
  · exact of_block block6 (by omega) (by omega)
  by_cases h : q < 22224
  · exact of_block block7 (by omega) (by omega)
  by_cases h : q < 25002
  · exact of_block block8 (by omega) (by omega)
  exact of_block block9 (by omega) (by omega)

/-- FC `erdos_364` (research open) for `n ≤ 1000000`: no `n ≤ 10⁶` has `n`, `n + 1` and `n + 2`
all powerful. -/
theorem erdos_364_le_1000000 :
    ¬ ∃ (n : ℕ), n ≤ 1000000 ∧ Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  rintro ⟨n, hn, h⟩
  have hq : n / 36 < 27780 := by omega
  have hg := good36_lt hq
  simp only [good36, Bool.and_eq_true] at hg
  obtain ⟨⟨h7, h27⟩, h35⟩ := hg
  have hn36 : n = 36 * (n / 36) + n % 36 := (Nat.div_add_mod n 36).symm
  rcases mod_36 h with hr | hr | hr
  · rw [hr] at hn36
    rw [hn36] at h
    exact good_sound h7 h
  · rw [hr] at hn36
    rw [hn36] at h
    exact good_sound h27 h
  · rw [hr] at hn36
    rw [hn36] at h
    exact good_sound h35 h

end ErdosSwarm.Erdos364Small
