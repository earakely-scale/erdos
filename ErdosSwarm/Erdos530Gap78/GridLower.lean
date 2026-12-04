import ErdosSwarm.Erdos530Gap78.GridCells
import ErdosSwarm.Erdos530Gap78.GridBridge
import ErdosSwarm.Erdos530Gap78.SeedLower

/-!
# The grid inequality from the certificate (77/78 plan, brief A3b-4)

`GridBridge78` is the statement that the kernel's test is sound: on a centre interval where
`gridCheck78` evaluates to `true`, inequality (3) of §2 of
`experiments/erdos530/upper-smaller-k2/NOTES.md` holds at every centre of the interval, for
every admissible peak and every nonnegative grid mass of total at least `31 − 10⁻⁵`
(formula (1) of `experiments/erdos530/grid-certificate-78/NOTES.md`). It is
`grid_bridge78`, a restatement of `grid_lower_of_check78` (`GridBridge.lean`, brief A3b-2).

With `grid_cells78` (`GridCells.lean`, brief A3b-3: every centre `i ≤ 384` lies in an
interval on which the kernel evaluated `gridCheck78` to `true`) this gives the grid
inequality at the centres `i ≤ 384`, and the reflection `j ↦ 768 − j` of `SeedLower.lean`
gives it at the other centres: `grid_lower`, the statement of the plan.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

/-- Soundness of `gridCheck78` (brief A3b-2): a centre interval that passes the test satisfies
the grid inequality at each of its centres. -/
def GridBridge78 : Prop :=
  ∀ (first last : ℕ) (ws left right : List (ℕ × ℕ)),
    gridCheck78 first last ws left right = true →
    ∀ (u : ℤ → ℝ), (∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j) →
      31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j →
      ∀ (i : ℕ), first ≤ i → i ≤ last →
        ∀ {peak : Option (Bool × ℤ)}, Admissible (i : ℤ) peak →
          32 + 15 / 1000 ≤
            ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k) +
              2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore (i : ℤ) peak j

/-- The grid inequality at the centres `i ≤ 384`: each lies in a checked interval. -/
theorem grid_lower_half_of_bridge (hb : GridBridge78) : GridLowerUpTo 384 := by
  intro u hu hmass i hi peak hpeak
  rw [mem_Icc] at hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  obtain ⟨first, last, ws, left, right, h1, h2, hc⟩ := grid_cells78 n (by omega)
  exact hb first last ws left right hc u hu hmass n h1 h2 hpeak

/-- The grid inequality at all 769 centres. -/
theorem grid_lower_of_bridge (hb : GridBridge78) : GridLowerUpTo 768 :=
  grid_lower_of_half (grid_lower_half_of_bridge hb)

/-- The kernel's test is sound (brief A3b-2, `grid_lower_of_check78`). -/
theorem grid_bridge78 : GridBridge78 :=
  fun _ _ _ _ _ hc u hu hmass _ h1 h2 _ hpeak =>
    (grid_lower_of_check78 hc h1 h2 hpeak u hu hmass).le

/-- **Brief A3b (grid certificate).** For every centre, every admissible peak (all
translates and both orientations, and the zero-profile row), every nonnegative grid mass of
total at least `31 − 10⁻⁵` has `uᵀGu + 2 s Zᵀu ≥ 32 + 15/1000`: inequality (3), from the
soundness of the test (`grid_bridge78`), the checked intervals `grid_cells78` (113 intervals
for the centres `i ≤ 384`) and the reflection `j ↦ 768 − j`. -/
theorem grid_lower (u : ℤ → ℝ) (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    {i : ℤ} (hi : i ∈ Icc (0 : ℤ) 768) {peak : Option (Bool × ℤ)} (hpeak : Admissible i peak) :
    32 + 15 / 1000 ≤
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j :=
  grid_lower_of_bridge grid_bridge78 u hu hmass hi hpeak

end

end ErdosSwarm.Erdos530Gap78
