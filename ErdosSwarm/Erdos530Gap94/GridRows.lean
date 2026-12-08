import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap96.Charge
import ErdosSwarm.Erdos530Gap103.GridQuadratic

/-!
# Integer witnesses and the rounded grid inequality for Erdős #530

Briefs G2 and G4 of `Erdos530Gap94/PLAN.md` use the two charge tests in
`experiments/erdos530/upper-slope/NOTES.md`, §3. The integer energy and shift
price have different denominators. Both endpoint pulses use the same shift.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset

private theorem envelope_eq_zero_outside {n : ℕ} (hn : 320 ≤ n) {u : ℤ}
    (hu : u < -2 ∨ (n : ℤ) < u) : envelope n u = 0 := by
  have hleft : ¬ (-2 ≤ u ∧ u < 82) := by omega
  have hright : ¬ (-2 ≤ (n : ℤ) - u - 2 ∧ (n : ℤ) - u - 2 < 82) := by omega
  simp only [envelope, pulse, if_neg hleft, if_neg hright, add_zero]

/-- G2. Decode the integer energy and price at scale `D`. Outside the tested
translation interval the envelope vanishes at every node. -/
theorem row_of_integer {n i D : ℕ} {c : Nodes n → ℕ} (hn : 320 ≤ n) (hD : 0 < D)
    (hr : IntegerRow n i D c) : RowOK n i (fun j => (c j : ℝ) / D) := by
  let Kc (j : Nodes n) := ∑ k, kn (Nat.dist j.val k.val) * c k
  let energy := ∑ j, c j * Kc j
  let weight (l : ℤ) (j : Nodes n) := bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + l)
  let price (l : ℤ) := ∑ j, (pDen * weight l j * c j + 256 * D * (weight l j) ^ 2)
  let eDen := 320 * kernelDen * D ^ 2
  let sDen := D * pDen ^ 2
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hk : (0 : ℝ) < kernelDen := Nat.cast_pos.mpr (by decide)
  have hp : (0 : ℝ) < pDen := Nat.cast_pos.mpr (by decide)
  have hpot (j : Nodes n) :
      pot (fun k => (c k : ℝ) / D) j = (Kc j : ℝ) / ((kernelDen : ℝ) * D) := by
    simp only [pot, kg, Kc, Nat.cast_sum, Nat.cast_mul, sum_div]
    exact sum_congr rfl fun k _ => div_mul_div_comm _ _ _ _
  have henergy : (∑ j, (c j : ℝ) / D * pot (fun k => (c k : ℝ) / D) j) / 320 =
      (energy : ℝ) / eDen := by
    simp only [hpot, energy, eDen, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      sum_div]
    refine sum_congr rfl fun j _ => ?_
    ring
  have hweight (l : ℤ) (j : Nodes n) : shiftWeight i j l = (weight l j : ℝ) / pDen := by
    rw [shiftWeight, bg]
    change _ = ((bn (Nat.dist j.val i) * envelope n ((j.val : ℤ) + l) : ℕ) : ℝ) /
      ((kernelDen * 82 ^ 2 : ℕ) : ℝ)
    push_cast
    ring
  have hprice (l : ℤ) :
      (∑ j, (shiftWeight i j l * ((c j : ℝ) / D) + 256 * (shiftWeight i j l) ^ 2)) =
        (price l : ℝ) / sDen := by
    simp only [hweight, price, sDen, Nat.cast_sum, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, sum_div]
    refine sum_congr rfl fun j _ => ?_
    field_simp
  refine ⟨fun j => by positivity, fun j => ?_, fun l => ?_⟩
  · have h : 2 * 82 ^ 2 * (kernelDen : ℝ) * D ≤ 2 * 82 ^ 2 * (Kc j : ℝ) +
        320 * D * (82 ^ 2 * (kn (Nat.dist j.val i) : ℝ) +
          ((81 - i : ℕ) : ℝ) ^ 2 * (bn (Nat.dist j.val i) : ℝ)) := by
      exact_mod_cast hr.1 j
    rw [hpot]
    unfold kg bg centerWeight
    field_simp
    linarith only [h]
  · -- The verifier indexes translations by s = n + 2 + l.
    have checked (s : ℕ) (hs : s ≤ 2 * n + 2) :
        (1000 * energy + 243 * eDen) * sDen + 1000 * eDen * price ((s : ℤ) - n - 2) ≤
          1000 * n * kernelDen * D ^ 2 * sDen := by
      simpa only [energy, Kc, eDen, sDen, price, weight, add_sub_assoc] using hr.2 s hs
    have allShifts :
        (1000 * energy + 243 * eDen) * sDen + 1000 * eDen * price l ≤
          1000 * n * kernelDen * D ^ 2 * sDen := by
      by_cases hin : -(n : ℤ) - 2 ≤ l ∧ l ≤ (n : ℤ)
      · let s := ((n : ℤ) + 2 + l).toNat
        have hs : s ≤ 2 * n + 2 := by dsimp [s]; omega
        have hl : (s : ℤ) - n - 2 = l := by dsimp [s]; omega
        rw [← hl]
        exact checked s hs
      · have hw (j : Nodes n) : weight l j = 0 := by
          have hj := j.isLt
          simp only [weight, envelope_eq_zero_outside hn (show (j.val : ℤ) + l < -2 ∨
            (n : ℤ) < (j.val : ℤ) + l by omega), mul_zero]
        have hz : price l = 0 := by simp [price, hw]
        rw [hz, mul_zero, add_zero]
        exact (Nat.le_add_right _ _).trans (checked 0 (by omega))
    have h : (1000 * (energy : ℝ) + 243 * eDen) * sDen + 1000 * eDen * (price l : ℝ) ≤
        1000 * n * (kernelDen : ℝ) * (D : ℝ) ^ 2 * sDen := by exact_mod_cast allShifts
    have he : (0 : ℝ) < eDen := Nat.cast_pos.mpr <|
      Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (pow_pos hD _)
    have hs : (0 : ℝ) < sDen := Nat.cast_pos.mpr <|
      Nat.mul_pos hD (pow_pos (by decide : 0 < pDen) _)
    rw [henergy, hprice]
    unfold beta
    field_simp
    simp only [eDen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
    linarith only [h]

private theorem sum_integer_nodes (n : ℕ) (f : ℤ → ℝ) :
    (∑ j ∈ Icc (0 : ℤ) n, f j) = ∑ j : Nodes n, f j.val := by
  symm
  refine sum_bij (fun (j : Nodes n) _ => (j.val : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    rw [mem_Icc]
    have := j.isLt
    omega
  · intro j _ k _ h
    exact Fin.ext (by exact_mod_cast h)
  · intro a ha
    rw [mem_Icc] at ha
    exact ⟨⟨a.toNat, by omega⟩, mem_univ _, by dsimp; omega⟩

/-- On integer nodes the narrow tent is diagonal. The broad tent counts
length-186 windows containing both nodes. -/
private theorem kg_entry {n : ℕ} (j k : Nodes n) :
    kg (Nat.dist j.val k.val) = (if j = k then 5 / 16 else 0) +
      (11 / (16 * 186 ^ 2)) * Erdos530Gap96.box96 186 ((j.val : ℤ) - k.val) := by
  have habs : |(j.val : ℤ) - k.val| = (Nat.dist j.val k.val : ℤ) := by
    unfold Nat.dist
    rcases le_total j.val k.val with h | h
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  have hbox : Erdos530Gap96.box96 186 ((j.val : ℤ) - k.val) =
      ((186 - Nat.dist j.val k.val : ℕ) : ℝ) := by
    unfold Erdos530Gap96.box96
    rw [← Int.cast_abs, habs]
    exact_mod_cast (show max (0 : ℤ) (186 - (Nat.dist j.val k.val : ℤ)) =
      ((186 - Nat.dist j.val k.val : ℕ) : ℤ) by omega)
  rw [hbox]
  by_cases heq : j = k
  · subst k
    norm_num [kg, kn, kernelDen]
  · have hd := Nat.dist_pos_of_ne (fun h => heq (Fin.ext h))
    have hz : 1 - Nat.dist j.val k.val = 0 := by omega
    simp only [kg, kn, kernelDen, hz, mul_zero, zero_add, if_neg heq, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring

private theorem grid_diagonal_le {n : ℕ} (x : Nodes n → ℝ) :
    (5 / 16 : ℝ) * (∑ j, x j ^ 2) ≤
      ∑ j, ∑ k, x j * x k * kg (Nat.dist j.val k.val) := by
  -- Transport the arbitrary-length window Gram identity to the finite node type.
  let mass (a : ℤ) := if h : a.toNat < n + 1 then x ⟨a.toNat, h⟩ else 0
  have hm (j : Nodes n) : mass j.val = x j := by
    simp only [mass, Int.toNat_natCast, dif_pos j.isLt]
  have hbox : 0 ≤ ∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n,
      mass j * mass k * Erdos530Gap96.box96 186 (j - k) := by
    rw [Erdos530Gap96.box96_gram]
    exact sum_nonneg fun _ _ => sq_nonneg _
  simp_rw [sum_integer_nodes, hm] at hbox
  have diag (j : Nodes n) : (∑ k, x j * x k * (if j = k then (5 / 16 : ℝ) else 0)) =
      (5 / 16) * x j ^ 2 := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
    ring
  have broad (j k : Nodes n) : x j * x k *
      ((11 / (16 * 186 ^ 2)) * Erdos530Gap96.box96 186 ((j.val : ℤ) - k.val)) =
      (11 / (16 * 186 ^ 2)) * (x j * x k * Erdos530Gap96.box96 186 ((j.val : ℤ) - k.val)) := by
    ring
  simp only [kg_entry, mul_add, sum_add_distrib, diag, broad, ← mul_sum]
  linarith only [hbox]

private theorem energy_eq_pot {n : ℕ} (x : Nodes n → ℝ) :
    (∑ j, ∑ k, x j * x k * kg (Nat.dist j.val k.val)) = ∑ j, x j * pot x j := by
  simp only [pot, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- G4. The diagonal part of the kernel pays for the shift by completing a
square at each node. The remaining window form is nonnegative. -/
theorem rounded_lower (hr : AllRows) : RoundedLower := by
  intro n i hn hfour hi l z hz
  obtain ⟨c, _, hlevel, hbudget⟩ := hr n i hn hfour hi
  let base (j : Nodes n) := kg (Nat.dist j.val i) + centerWeight i * bg (Nat.dist j.val i)
  have hquad := Erdos530Gap103.quadratic_lower (univ : Finset (Nodes n))
    (fun j k => kg (Nat.dist j.val k.val)) (β := 5 / 16) (by norm_num)
    (fun j k => congrArg kg (Nat.dist_comm _ _)) grid_diagonal_le
    (u := z) (a := c) (fun j => 160 * base j) (fun j => shiftWeight i j l)
    (fun j _ => hz j) (A := ∑ j, z j) (l := 1) (by norm_num) le_rfl
    (fun j _ => (hlevel j).trans_eq (add_comm _ _)) 160
  have hscale : (∑ j, z j * (160 * base j - 160 * shiftWeight i j l)) =
      160 * ∑ j, z j * (base j - shiftWeight i j l) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [energy_eq_pot, energy_eq_pot, hscale] at hquad
  have hb := hbudget l
  rw [sum_add_distrib, ← mul_sum] at hb
  change 2 * (∑ j, z j) - n + 320 * beta ≤ (∑ j, z j * pot z j) +
    320 * ∑ j, z j * (base j - shiftWeight i j l)
  linarith only [hquad, hb]

end ErdosSwarm.Erdos530Gap94
