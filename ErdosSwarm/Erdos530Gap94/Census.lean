import ErdosSwarm.Erdos530Gap.RefinementPath
import ErdosSwarm.Erdos530Gap103.Census
import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap96.LeafDegree
import ErdosSwarm.Erdos530Gap96.Progressions

/-!
# Terminal graph counts for the 47/50 bound in Erdős #530

Section 1 of `experiments/erdos530/upper-slope/NOTES.md` uses the same counts
at two refinement levels. The cap bounds the input container and may exceed
its actual size. The progression estimate uses ordered adjacent pairs.
The five-rule refinement is described in
`experiments/erdos530/upper-canonical-deletion/NOTES.md` §1. The original
Sidon container construction appears in
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap Refinement Refinement.Accounting
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples leaves leaf_census)
open ErdosSwarm.Erdos530Gap96 (live_degree_le_of_bounded progCount progCount_sq_le)

/-- Count the three-term progressions by their midpoints. The cap absorbs the
edge-free contribution, while completing ordered edges costs at most
`3 * cap ^ 2 * L` additive quadruples. -/
private theorem progCount_sq_le_cap {M L : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ} {cap : ℝ}
    (hU : U ⊆ host M) (hn : (U.card : ℝ) ≤ cap) (hL : 1 ≤ (L : ℝ))
    (hscale : 16 * (L : ℝ) ^ 2 ≤ cap)
    (he : ((adjacentPairs G U).card : ℝ) ≤ cap * L)
    (hq : ((edgeFreeQuadruples G U).card : ℝ) ≤ cap * (L : ℝ) ^ 3) :
    (progCount U : ℝ) ^ 2 ≤ 39 * cap ^ 3 * L := by
  have hcap : 0 ≤ cap := (Nat.cast_nonneg _).trans hn
  have hall : ((additiveQuadruples U).card : ℝ) ≤
      cap * (L : ℝ) ^ 3 + 3 * (cap * L * cap) := calc
    _ ≤ (edgeFreeQuadruples G U).card + 3 * ((adjacentPairs G U).card * (U.card : ℝ)) := by
      exact_mod_cast Erdos530Gap78.card_additiveQuadruples_le_edgeFree_add G U
    _ ≤ _ := by gcongr
  -- 4 + 12 L³ ≤ 16 L³ ≤ cap L, and cap ≤ cap L.
  have hbudget : 2 * cap + 4 + 12 * (L : ℝ) ^ 3 ≤ 3 * (cap * L) := by
    nlinarith only [one_le_pow₀ hL (n := 3), le_mul_of_one_le_right hcap hL,
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg L)]
  calc
    (progCount U : ℝ) ^ 2 ≤ (U.card : ℝ) *
        (2 * (U.card : ℝ) ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card) := by
      exact_mod_cast progCount_sq_le hU
    _ ≤ cap * (2 * cap ^ 2 + 4 * cap + 12 * (cap * (L : ℝ) ^ 3 + 3 * (cap * L * cap))) := by
      gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hbudget (sq_nonneg cap)]

/-- Containment, maximum live degree, edge-free quadruples and ordered
progressions on every terminal leaf of the 47/50 plan. -/
theorem terminal_census : Census := by
  classical
  intro M L C cap hC hcap hL hscale P hP
  simp only [leaves, mem_image, mem_filter, mem_powerset] at hP
  obtain ⟨I, ⟨hIC, hSidon⟩, rfl⟩ := hP
  let s := (follow C L I).1
  have h3 : 3 ≤ L := by omega
  obtain ⟨_, _, _, hinside, _, _⟩ := refinement_path C I L h3 hIC hSidon
  obtain ⟨hinv, hlive, hstop, _⟩ := follow_terminal_bounds C I L h3
  obtain ⟨hedges, hquads⟩ := leaf_census C I L h3 hIC hSidon
  have he : ((adjacentPairs s.leaf.graph s.live).card : ℝ) ≤ cap * L := calc
    _ ≤ (C.card : ℝ) * L := by exact_mod_cast hedges
    _ ≤ _ := by gcongr
  have hfree : ((edgeFreeQuadruples s.leaf.graph s.live).card : ℝ) ≤ cap * (L : ℝ) ^ 3 := calc
    _ ≤ (C.card : ℝ) * (L : ℝ) ^ 3 := by
      have hcoeff : L ^ 3 + 8 * L ^ 2 ≤ 4 * L ^ 3 := by
        nlinarith only [Nat.mul_le_mul_right (L ^ 2) (show 8 ≤ 3 * L by omega)]
      have hfour := hquads.trans (Nat.mul_le_mul_left C.card hcoeff)
      exact_mod_cast (show (edgeFreeQuadruples s.leaf.graph s.live).card ≤ C.card * L ^ 3 by
        nlinarith only [hfour])
    _ ≤ _ := by gcongr
  refine ⟨hinside, fun x _ => live_degree_le_of_bounded s (edge_degree_of_query_eq_none hinv hstop) x,
    hfree, ?_⟩
  have hn : (s.live.card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hlive
  exact progCount_sq_le_cap (hlive.trans hC) (hn.trans hcap)
    (by exact_mod_cast (show 1 ≤ L by omega)) hscale he hfree

end ErdosSwarm.Erdos530Gap94
