import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap93.CombinedDecoder
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Scalar soundness of the 93/100 grid certificate for Erdős #530

The integer charges use a scale of 65536. Each of the five tents contributes a floored potential.
The upper rounding error controls the energy term. The lower rounding bound and
a lower bound for the local row control the squared shortfall in §3 of
`experiments/erdos530/upper-slope2/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset

/-- The integer potential at node `j`, with a separate division for each tent. -/
def scalarPotential {n : ℕ} (c : Nodes n → ℕ) (j : Nodes n) : ℕ :=
  (tents.map fun t =>
    t.2 * (∑ k, (t.1 - Nat.dist j.val k.val) * c k) / (1024 * t.1 ^ 2)).sum

/-- The cost tested by the final five-tent calculation. Natural subtraction takes
the positive part of the shortfall, including when the local term alone exceeds 65536. -/
def scalarRowCost {n : ℕ} (c loc : Nodes n → ℕ) : ℕ :=
  ∑ j, let p := scalarPotential c j
       287 * c j * (p + 5) + 1024 * (65536 - 8 * loc j - p) ^ 2

/-- The sum of the five floors encloses the broad potential to within five charge units. -/
theorem scalarPotential_bounds {n : ℕ} (c : Nodes n → ℕ) (j : Nodes n) :
    (scalarPotential c j : ℝ) ≤ ∑ k, broad (Nat.dist j.val k.val) * c k ∧
    (∑ k, broad (Nat.dist j.val k.val) * c k) < (scalarPotential c j : ℝ) + 5 := by
  let num (t : ℕ × ℕ) := t.2 * ∑ k, (t.1 - Nat.dist j.val k.val) * c k
  let den (t : ℕ × ℕ) := 1024 * t.1 ^ 2
  have hexact : (∑ k, broad (Nat.dist j.val k.val) * c k) =
      ∑ a : Fin tents.length, (num tents[a.val] : ℝ) / den tents[a.val] := by
    simp_rw [broad, ← Fin.sum_univ_fun_getElem, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [num, den, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat,
      Finset.mul_sum, Finset.sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [hexact, scalarPotential, ← Fin.sum_univ_fun_getElem, Nat.cast_sum]
  change (∑ a : Fin tents.length, ((num tents[a.val] / den tents[a.val] : ℕ) : ℝ)) ≤ _ ∧
    _ < (∑ a : Fin tents.length, ((num tents[a.val] / den tents[a.val] : ℕ) : ℝ)) + 5
  refine ⟨sum_le_sum fun a _ => Nat.cast_div_le, ?_⟩
  calc
    _ < ∑ a : Fin tents.length, (((num tents[a.val] / den tents[a.val] : ℕ) : ℝ) + 1) := by
      apply sum_lt_sum_of_nonempty ⟨(0 : Fin 5), mem_univ _⟩
      intro a _
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact Nat.lt_floor_add_one _
    _ = _ := by rw [sum_add_distrib]; norm_num [tents]

private theorem scalar_node_le {n i s : ℕ} (c loc : Nodes n → ℕ) (j : Nodes n)
    (hloc : (loc j : ℝ) / 4096 ≤ localRow n i s j) :
    let v := ∑ k, broad (Nat.dist j.val k.val) * ((c k : ℝ) / 65536)
    let p := scalarPotential c j
    (c j : ℝ) / 65536 * v + 1024 / 287 * (max 0 (1 - localRow n i s j / 2 - v)) ^ 2 ≤
      ((287 * c j * (p + 5) + 1024 * (65536 - 8 * loc j - p) ^ 2 : ℕ) : ℝ) /
        (287 * 65536 ^ 2) := by
  intro v p
  have hv : v = (∑ k, broad (Nat.dist j.val k.val) * c k) / 65536 := by
    simp only [v, ← mul_div_assoc, ← Finset.sum_div]
  obtain ⟨hlo, hhi⟩ := scalarPotential_bounds c j
  have lower : (p : ℝ) / 65536 ≤ v := by
    rw [hv]
    exact div_le_div_of_nonneg_right hlo (by norm_num)
  have upper : v ≤ ((p : ℝ) + 5) / 65536 := by
    rw [hv]
    exact div_le_div_of_nonneg_right hhi.le (by norm_num)
  let short := 65536 - 8 * loc j - p
  have hnat : 65536 ≤ 8 * loc j + p + short := by dsimp [short]; omega
  have hreal : (65536 : ℝ) ≤ 8 * (loc j : ℝ) + p + short := by exact_mod_cast hnat
  have hshort : max 0 (1 - localRow n i s j / 2 - v) ≤ (short : ℝ) / 65536 := by
    exact max_le (by positivity) (by linarith only [hloc, lower, hreal])
  have energy := mul_le_mul_of_nonneg_left upper (by positivity : 0 ≤ (c j : ℝ) / 65536)
  have penalty := (sq_le_sq₀ (le_max_left _ _) (by positivity)).2 hshort
  change _ ≤ ((287 * c j * (p + 5) + 1024 * short ^ 2 : ℕ) : ℝ) / _
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  linarith only [energy, penalty]

/-- The natural-number cost test implies the plan's real row inequality at every
shift whose local weights dominate the entries `loc / 4096`. -/
theorem rowOK_of_scalarRowCost {n i s : ℕ} (hn : 288 ≤ n) (c loc : Nodes n → ℕ)
    (hloc : ∀ j, (loc j : ℝ) / 4096 ≤ localRow n i s j)
    (hcost : scalarRowCost c loc ≤ CombinedDecoder.limit n) :
    RowOK n i s (fun k => (c k : ℝ) / 65536) := by
  have hrow : rowCost n i s (fun k => (c k : ℝ) / 65536) ≤
      (scalarRowCost c loc : ℝ) / (287 * 65536 ^ 2) := by
    unfold rowCost scalarRowCost
    dsimp only
    rw [Nat.cast_sum, Finset.sum_div, Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => scalar_node_le c loc j (hloc j)
  have htrunc : 240 * 271 ≤ 1000 * n := by omega
  have hlim : (scalarRowCost c loc : ℝ) ≤
      ((1000 * n - 240 * 271) * 287 * 65536 ^ 2 : ℕ) / (1000 : ℝ) :=
    (show (scalarRowCost c loc : ℝ) ≤
      (((1000 * n - 240 * 271) * 287 * 65536 ^ 2 / 1000 : ℕ) : ℝ) by
      exact Nat.cast_le.mpr hcost).trans Nat.cast_div_le
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub htrunc, Nat.cast_ofNat] at hlim
  apply hrow.trans
  unfold beta
  linarith only [hlim]

end ErdosSwarm.Erdos530Gap93
