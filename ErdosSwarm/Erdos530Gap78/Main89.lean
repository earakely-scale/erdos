import ErdosSwarm.Erdos530Gap78.GridLower

/-!
# Erdős #530: `ℓ(N) < (88/89)·√N` for `N ≥ 2^720` (stage 1 of the 77/78 plan)

`ℓ(N)` is the Formal Conjectures function `Erdos530FC.ell` (the function of
`Erdos530Gap103.visible_gap_103`): the largest `ℓ` such that every `N`-element set of reals
contains a Sidon subset of size `ℓ`.

Source: `experiments/erdos530/upper-smaller-k2/NOTES.md`, the `R = 32` row with the `K = 7`
cover and the canonical deletion. The parts, all proved:

* `second_occurrence` (`Charging.lean`), `missing_energy` (`Energy.lean`);
* `seed_lower` (here), from `rounding` (`Rounding.lean`) and `grid_lower`
  (`GridLower.lean`: the kernel-checked box-witness certificate `GridData78/`, the soundness
  of its test in `GridBridge.lean`, and the reflection in `SeedLower.lean`);
* `cover_7_of_inputs` (`Cover.lean`) and `visible_gap_89_of_cover` (`Host.lean`).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset

noncomputable section

/-- **Brief A3c.** §2: the reverse strict inequality of (2) at every centre, from
`rounding` and `grid_lower` (`seed_lower_of_grid` in `SeedLower.lean`, as
`Erdos530Gap103.seed_lower` from its two parts). -/
theorem seed_lower {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
    (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    32 + 14 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a)) :=
  seed_lower_of_grid @grid_lower S y hw hy hmass ht neg r hgt

/-- The three inputs of the `K = 7` cover. -/
theorem coverInputs : CoverInputs where
  charging := @second_occurrence
  energy := @missing_energy
  lower := @seed_lower

set_option exponentiation.threshold 1024 in
/-- **The stage-1 bound.** `ℓ(N) < (88/89)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_89 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (88 / 89) * Real.sqrt N :=
  fun N hN => visible_gap_89_of_cover (fun hm => cover_7_of_inputs coverInputs hm) N hN

end

end ErdosSwarm.Erdos530Gap78
