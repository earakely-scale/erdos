import ErdosSwarm.Erdos530Gap428.Data

/-!
# Integer form of the row certificate for the 1/135 row of Erdős #530

At the nodes `k / 28` the kernel `W` is `wHat / 134400` for an integer tent sum
`wHat`. With natural charges `a`, the grid potential at node `j` is
`pot a j / (134400 · 2²⁰)` and the grid energy is
`(∑ j, a j · pot a j) / (134400 · 2⁴⁰)`. `row_of_facts` turns integer nodal
inequalities, an integer bound for the energy and one rational inequality into
the statement of `row_certificate` for one cell. The ordinate enters through
any natural number `num j` below `5432 · 2²⁰` times the ordinate before its
last rounding.
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset

/-- `134400 · W (m / 28)`. -/
def wHat (m : ℕ) : ℕ :=
  134 * (1344 - m) + 1346 * (672 - m) + 6472 * (336 - m) + 20048 * (168 - m) +
    58880 * (84 - m) + 179040 * (42 - m) + 104160 * (14 - m) + 1121433600 * (1 - m)

/-- The distance of two indices. -/
def gapN (j k : ℕ) : ℕ := (j - k) + (k - j)

/-- `134400 · 2²⁰` times the grid potential of the charges `a` at node `j`. -/
def pot (a : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range 3782, a k * wHat (gapN j k)

private theorem tent_nat (d m : ℕ) (hd : 0 < d) :
    max (1 - (m : ℚ) / d) 0 = ((d - m : ℕ) : ℚ) / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  rcases Nat.le_total m d with h | h
  · rw [Nat.cast_sub h, max_eq_left, sub_div, div_self hd'.ne']
    rw [sub_nonneg, div_le_one hd']
    exact_mod_cast h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div, max_eq_right]
    rw [sub_nonpos, one_le_div hd']
    exact_mod_cast h

private theorem W_eq (v : ℚ) :
    W v = (windows.map fun w : ℕ × ℚ × ℚ =>
      (w.2.1 + w.2.2) * max (1 - 28 * |v| / (w.1 : ℚ)) 0).sum := by
  simp only [W, weight, ← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun w _ => ?_
  obtain ⟨d, p, n⟩ := w
  simp only [if_true, Bool.false_eq_true, if_false, Rat.cast_id]
  ring

private theorem windows_pos : ∀ w ∈ windows, 0 < w.1 := by
  simp [windows]

/-- The kernel at a difference of two nodes. -/
theorem W_nodes (j k : ℕ) :
    W ((j : ℚ) / 28 - (k : ℚ) / 28) = (wHat (gapN j k) : ℚ) / 134400 := by
  have habs : 28 * |(j : ℚ) / 28 - (k : ℚ) / 28| = (gapN j k : ℚ) := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 28),
      mul_div_cancel₀ _ (by norm_num : (28 : ℚ) ≠ 0)]
    rcases Nat.le_total j k with h | h
    · rw [show gapN j k = k - j by unfold gapN; omega, Nat.cast_sub h, abs_of_nonpos]
      · ring
      · rw [sub_nonpos]
        exact_mod_cast h
    · rw [show gapN j k = j - k by unfold gapN; omega, Nat.cast_sub h, abs_of_nonneg]
      rw [sub_nonneg]
      exact_mod_cast h
  have step : (windows.map fun w : ℕ × ℚ × ℚ => (w.2.1 + w.2.2) *
      max (1 - 28 * |(j : ℚ) / 28 - (k : ℚ) / 28| / (w.1 : ℚ)) 0) =
      windows.map fun w : ℕ × ℚ × ℚ =>
        (w.2.1 + w.2.2) * (((w.1 - gapN j k : ℕ) : ℚ) / w.1) :=
    List.map_congr_left fun w hw => by rw [habs, tent_nat _ _ (windows_pos w hw)]
  rw [W_eq, step]
  simp only [windows, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wHat]
  push_cast
  ring

/-- Natural charges as the integer charges of the certificate. -/
def toCharge (a : ℕ → ℕ) (j : Node) : ℤ := (a j.val : ℤ)

theorem gridPotential_toCharge (a : ℕ → ℕ) (j : Node) :
    gridPotential (toCharge a) j = (pot a j.val : ℚ) / (134400 * 2 ^ 20) := by
  simp only [gridPotential, charge, node, toCharge, W_nodes, pot]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((a k : ℤ) : ℚ) / 2 ^ 20 * ((wHat (gapN j.val k) : ℚ) / 134400)) 3782]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem gridEnergy_toCharge (a : ℕ → ℕ) :
    gridEnergy (toCharge a) =
      ((∑ j ∈ range 3782, a j * pot a j : ℕ) : ℚ) / (134400 * 2 ^ 40) := by
  simp only [gridEnergy, gridPotential_toCharge, charge, toCharge]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => ((a j : ℤ) : ℚ) / 2 ^ 20 * ((pot a j : ℚ) / (134400 * 2 ^ 20))) 3782]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The ordinate before its last rounding. -/
noncomputable def preOrdinate (i : Cell) (j : Node) : ℚ :=
  let t := (i.val : ℚ) / 28
  let y := node j
  let p := roundDown (s * g true (y - t))
  let n := roundDown (s * g false (y - t))
  let low := cdf (t - 1/28)
  let high := cdf t
  let right := (1 - (high + cdf (y + 1/28)) / 2) * p + low * n
  let left := (low + cdf (y - 2/28)) / 2 * p + (1 - high) * n
  if i.val < j.val then right else if j.val < i.val then left else min left right

theorem ordinate_eq (i : Cell) (j : Node) : ordinate i j = roundDown (preOrdinate i j) := rfl

theorem le_roundDown {x : ℚ} {z : ℤ} (h : (z : ℚ) ≤ 2 ^ 20 * x) :
    (z : ℚ) / 2 ^ 20 ≤ roundDown x := by
  unfold roundDown
  have : z ≤ ⌊(2 ^ 20 : ℚ) * x⌋ := Int.le_floor.mpr h
  have h' : (z : ℚ) ≤ (⌊(2 ^ 20 : ℚ) * x⌋ : ℤ) := by exact_mod_cast this
  exact div_le_div_of_nonneg_right h' (by positivity)

/-- Integer nodal inequalities, an energy bound and the final inequality give the
certificate of one cell. -/
theorem row_of_facts (i : Cell) (a : ℕ → ℕ) (c E : ℕ) (num : ℕ → ℕ) (hc : 0 < c)
    (hnum : ∀ j : Node, (num j.val : ℚ) ≤ 5432 * 2 ^ 20 * preOrdinate i j)
    (hnode : ∀ j < 3782, 134400 * (5432 * c + 5431) ≤ 134400 * num j + 5432 * pot a j)
    (hE : ∑ j ∈ range 3782, a j * pot a j ≤ E)
    (hfin : 2 * s * (s + peak / 10000) <
      2 * 134 * ((c : ℚ) / 2 ^ 20) - (E : ℚ) / (134400 * 2 ^ 40) - 135 * area -
        centerWeight / 10 ^ 14) :
    ∃ (a : Node → ℤ) (c : ℚ), 0 < c ∧ (∀ j, c ≤ ordinate i j + gridPotential a j) ∧
      2 * s * (s + peak / 10000) <
        2 * 134 * c - gridEnergy a - 135 * area - centerWeight / 10 ^ 14 := by
  refine ⟨toCharge a, (c : ℚ) / 2 ^ 20, by positivity, fun j => ?_, ?_⟩
  · have hq : ((num j.val / 5432 : ℕ) : ℚ) / 2 ^ 20 ≤ ordinate i j := by
      rw [ordinate_eq]
      have h₁ : ((num j.val / 5432 : ℕ) : ℚ) ≤ (num j.val : ℚ) / 5432 := Nat.cast_div_le
      have h₂ : (num j.val : ℚ) / 5432 ≤ 2 ^ 20 * preOrdinate i j := by
        rw [div_le_iff₀ (by norm_num)]
        linarith [hnum j]
      have hz : (((num j.val / 5432 : ℕ) : ℤ) : ℚ) = ((num j.val / 5432 : ℕ) : ℚ) :=
        Int.cast_natCast _
      have := le_roundDown (x := preOrdinate i j) (z := ((num j.val / 5432 : ℕ) : ℤ))
        (by rw [hz]; linarith)
      rwa [hz] at this
    have hn := hnode j.val j.isLt
    have hnat : 134400 * c ≤ 134400 * (num j.val / 5432) + pot a j.val := by omega
    have hrat : (134400 : ℚ) * c ≤ 134400 * ((num j.val / 5432 : ℕ) : ℚ) + pot a j.val := by
      exact_mod_cast hnat
    rw [gridPotential_toCharge]
    have e : (c : ℚ) / 2 ^ 20 = (134400 * c : ℚ) / (134400 * 2 ^ 20) := by
      field_simp
    have e' : ((num j.val / 5432 : ℕ) : ℚ) / 2 ^ 20 =
        (134400 * ((num j.val / 5432 : ℕ) : ℚ)) / (134400 * 2 ^ 20) := by
      field_simp
    calc (c : ℚ) / 2 ^ 20 = (134400 * c : ℚ) / (134400 * 2 ^ 20) := e
      _ ≤ (134400 * ((num j.val / 5432 : ℕ) : ℚ) + pot a j.val) / (134400 * 2 ^ 20) :=
        div_le_div_of_nonneg_right hrat (by positivity)
      _ = ((num j.val / 5432 : ℕ) : ℚ) / 2 ^ 20 + (pot a j.val : ℚ) / (134400 * 2 ^ 20) := by
        rw [add_div, ← e']
      _ ≤ ordinate i j + (pot a j.val : ℚ) / (134400 * 2 ^ 20) := by linarith
  · rw [gridEnergy_toCharge]
    have hE' : ((∑ j ∈ range 3782, a j * pot a j : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast hE
    have : ((∑ j ∈ range 3782, a j * pot a j : ℕ) : ℚ) / (134400 * 2 ^ 40) ≤
        (E : ℚ) / (134400 * 2 ^ 40) := div_le_div_of_nonneg_right hE' (by positivity)
    linarith

end ErdosSwarm.Erdos530Gap428
