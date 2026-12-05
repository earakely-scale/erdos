import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Tactic.Ring

/-!
# Residue counts in a full row for Erdős problem 530

The identity for full rows in Theorem 2 of
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2, is Lean-checked here.
The estimates (2)–(4) of that theorem remain paper proofs.
-/

namespace ErdosSwarm.Erdos530RowResidues

/-- The scaled sum of squared residue counts for the offsets of a full row of length `L`. -/
theorem full_row_residue_sq_sum (L g : ℕ) (hg : 0 < g) :
    g * ∑ r ∈ Finset.range g, ((Finset.range L).filter (fun j => j % g = r)).card ^ 2 =
      L ^ 2 + (L % g) * (g - L % g) := by
  let a := L / g
  let v := L % g
  have hv : v < g := Nat.mod_lt L hg
  have hfilter : (Finset.range g).filter (fun r => r < v) = Finset.range v := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun hr => hr.trans hv
  calc
    _ = g * ∑ r ∈ Finset.range g, (a ^ 2 + if r < v then 2 * a + 1 else 0) := by
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hcount : ((Finset.range L).filter (fun j => j % g = r)).card =
          a + if r < v then 1 else 0 := by
        simpa only [Nat.count_eq_card_filter_range, Nat.ModEq,
          Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] using Nat.count_modEq_card L hg r
      rw [hcount]
      by_cases h : r < v
      · simp only [if_pos h]
        ring
      · simp [h]
    _ = g * (g * a ^ 2 + v * (2 * a + 1)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter]
      simp [nsmul_eq_mul]
    _ = (g * a + v) ^ 2 + v * (g - v) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv.le
      rw [hd, Nat.add_sub_cancel_left]
      ring
    _ = _ := by rw [show g * a + v = L from Nat.div_add_mod L g]

end ErdosSwarm.Erdos530RowResidues
