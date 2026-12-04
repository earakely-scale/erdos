import ErdosSwarm.Erdos530Gap75.Data
import ErdosSwarm.Erdos530Gap78.Main78

/-!
# Plan for `ℓ(N) < (74/75)·√N` in Erdős #530 (the `K = 5.998` cover)

This file is a **plan**: it is not imported from `ErdosSwarm.lean`, and every `sorry` in it
is one of the new lemmas listed in `PLAN.md` (same folder). The wiring theorems
`cover75`, `visible_gap_75_720`, `cover75At512` and `visible_gap_75` have no `sorry` of
their own, so the file shows that the lemmas imply the targets. Check it with
`lake env lean ErdosSwarm/Erdos530Gap75/Plan.lean` after `lake build`.

Paper proof: `experiments/erdos530/upper-smaller-k3/NOTES.md` (Theorem 1 at `R = 32`,
`K = 2999/500`; Theorem 2 gives `0.986629 < 74/75` for `N ≥ 2^512`). The formalization keeps
the whole second stage of the 77/78 proof (`Erdos530Gap78`): the refined pairs, the size
bound `graph_size_96` and the exponential moment are used unchanged. Three things are new:

* the kernel (1) of the note and the **coupled-shift score**: the share of a repeated
  distance is read from an allocation table chosen by the overlap of the two rounded hosts
  (§2 of the note), and the continuous score is its average over the rounding shift;
* the grid inequality for that table (§3, the `R = 32` certificate);
* the deletion parameters (`δ = 0.03596`), and for `2^512` the three-pass outer cover of
  `experiments/erdos530/upper-threshold-k7/NOTES.md` §1 in place of the two-stage cover.

Targets: `visible_gap_75_720` (milestone, `N ≥ 2^720`, the cover of `Erdos530Gap103`) and
`visible_gap_75` (`N ≥ 2^512`).
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset
open ErdosSwarm.Erdos530Gap103 (iso isoInv)
open ErdosSwarm.Erdos530Gap78 (IndepTail RefinedCount RefinedLeaf GraphSize96
  indepTail_holds refined_count refined_leaf graphSize96_holds)

noncomputable section

set_option exponentiation.threshold 1024

/- ## Stage 1: the cover with `K = 5.998` -/

/-- **A1a** (starter). (5) of the note: at a repeated distance the two shares add to one,
for every table. The inverse incidence has outsider `T(j)` and seed point `T(i)`. -/
theorem share_add_share (P : Allocation) (g : Bool × ℤ) {i j : ℤ}
    (hi : i ∈ Icc (0 : ℤ) 512) (hj : j ∈ Icc (0 : ℤ) 512)
    (hgi : iso g i ∈ Icc (0 : ℤ) 512) (hgj : iso g j ∈ Icc (0 : ℤ) 512) :
    share P g i j + share P (isoInv g) (iso g j) (iso g i) = 1 := by
  sorry

/-- **A1b.** The charging lemma (§1 property 1, §2 last paragraph): the coupled shifts
`v' = {σv − 16r}` give the two occurrences of a distance the same rounded weight, their
shares add to one by `share_add_share`, and `E w_{r_v(y) − r_v(t)} = W(y − t)`. -/
theorem charging (P : Allocation) : Charging P := by
  sorry

/-- **A2** (starter). The display before (3): from the accepted
`Erdos530Gap78.missing_energy_of_kernel` and the right-endpoint sum of the eight tents. -/
theorem missing_energy : MissingEnergy := by
  sorry

/-- **A3b.** The `R = 32` certificate of §3 for the published table
(`upper-smaller-k3/allocations-32.json`), brought into Lean by `decide +kernel` on a
compact witness format (briefs A3b-0 … A3b-4 of `PLAN.md`). -/
theorem grid_lower : ∃ P : Allocation, GridLower P := by
  sorry

/-- **A3a + A3c.** §2–§3: for each shift the rounded masses satisfy the grid inequality;
the grid energy has expectation `E_W(ν)` (knots on the mesh) and the rounded score has
expectation `score` by definition. -/
theorem seed_lower_of_grid {P : Allocation} (hgrid : GridLower P) : SeedLower P := by
  sorry

/-- **A4.** §1: the outsider bound `|U ∖ S| < (s + ε)τm` from (3) against (2), then
`Erdos530Gap103.cover_of_outsider_bound`. A copy of `Erdos530Gap78/Cover.lean` with
`W(0) = 2929/700`, the error `1024·W(0)·367/2^30 < 2/1000` and `s + ε − 1 + 32/m < K`. -/
theorem cover_of_inputs {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75 := by
  sorry

/-- The `K = 5.998` cover, from the lemmas above. -/
theorem cover75 : Cover75 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact cover_of_inputs (charging P) missing_energy (seed_lower_of_grid hP)

/- ## Stage 2: `74/75` for `N ≥ 2^720` -/

/-- **B4′.** The pair tail at `m ≥ 2^360`: `Erdos530Gap78/Parameters.lean` with new
numerals (`upper-smaller-k3/tail75_check.py`: worst vertex plus counts `−6.6·10⁻⁹·m`). -/
theorem pair_tail_75 : PairTail75 := by
  sorry

/-- **B5′.** The assembly: `Erdos530Gap78/Assembly.lean` with the cover width `1 + Kτ`,
`δ = 0.03596`, `M = ⌊N/(1 − δ − η)⌋` and `(31/32)² < (1 − δ − η)(74/75)²`. -/
theorem visible_gap_75_720_of_parts (hcover : Cover75) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96) (hest : PairTail75)
    (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  sorry

/-- **Milestone.** `ℓ(N) < (74/75)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_75_720 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_720_of_parts cover75 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75 N hN

/- ## Stage 3: the threshold `2^512` -/

/-- **C1–C6.** The three-pass cover: fingerprints, the heavy-map packing lemma and the
transcript count of `upper-threshold/NOTES.md` §§1–4 (not in Lean yet), with the final pass
closed by the same three inputs as `cover_of_inputs`. Split in `PLAN.md`. -/
theorem three_pass_cover {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 := by
  sorry

/-- **C7.** The pair tail at `m ≥ 2^256` (`tail75_check.py`, second table: worst vertex plus
`outerRate` plus the refined count is `−4.1·10⁻⁹·m`). -/
theorem pair_tail_75_512 : PairTail75At512 := by
  sorry

/-- **C8.** The assembly at `N ≥ 2^512`: as `visible_gap_75_720_of_parts`, with the host
bounds and the short-host probability at the smaller threshold. -/
theorem visible_gap_75_of_parts (hcover : Cover75At512) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96)
    (hest : PairTail75At512) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  sorry

/-- The three-pass cover, from the lemmas above. -/
theorem cover75At512 : Cover75At512 := by
  obtain ⟨P, hP⟩ := grid_lower
  exact three_pass_cover (charging P) missing_energy (seed_lower_of_grid hP)

/-- **Target.** `ℓ(N) < (74/75)·√N` for every `N ≥ 2^512`. -/
theorem visible_gap_75 :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N :=
  fun N hN =>
    visible_gap_75_of_parts cover75At512 indepTail_holds @refined_count @refined_leaf
      graphSize96_holds pair_tail_75_512 N hN

end

end ErdosSwarm.Erdos530Gap75
