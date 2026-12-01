import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Progression for the composite dilations

A single Chinese remainder construction makes all affine offsets divisible by
the corresponding dilations.
-/

namespace ErdosSwarm.Erdos69

/-- The progression step divided by one modulus is coprime to that modulus. -/
theorem coprime_prod_div {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (ha : ∀ i, 0 < a i) (hpair : Pairwise fun i j ↦ (a i).Coprime (a j)) (i : ι) :
    ((∏ j, a j) / a i).Coprime (a i) := by
  classical
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.mul_div_cancel _ (ha i)]
  exact Nat.Coprime.prod_left fun j hj ↦ hpair (Finset.ne_of_mem_erase hj)

/-- Construct a progression with prescribed residues and a bounded starting point. -/
theorem exists_divisible_progression {ι : Type*} [Fintype ι] (a b : ι → ℕ) (B : ℕ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, b i ≤ B)
    (hpair : Pairwise fun i j ↦ (a i).Coprime (a j)) :
    let Q := ∏ i, a i
    ∃ x : ℕ, x < Q * (B + 2) ∧
      (∀ t i, b i < x + Q * t ∧ a i ∣ x + Q * t - b i) := by
  classical
  let Q := ∏ i, a i
  have hQ : 0 < Q := Finset.prod_pos fun i _ ↦ ha i
  have hne : ∀ i ∈ (Finset.univ : Finset ι), a i ≠ 0 := fun i _ ↦ (ha i).ne'
  have hcop : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j ↦ (a i).Coprime (a j)) :=
    fun _ _ _ _ hij ↦ hpair hij
  let r := Nat.chineseRemainderOfFinset b a Finset.univ hne hcop
  have hr : (r : ℕ) < Q := Nat.chineseRemainderOfFinset_lt_prod b a hne hcop
  refine ⟨(r : ℕ) + Q * (B + 1), ?_, ?_⟩
  · change (r : ℕ) + Q * (B + 1) < Q * (B + 2)
    calc
      _ < Q + Q * (B + 1) := Nat.add_lt_add_right hr _
      _ = _ := by ring
  · intro t i
    have hlarge : B < Q * (B + 1) := calc
      _ < B + 1 := Nat.lt_succ_self _
      _ ≤ Q * (B + 1) := by
        simpa using Nat.mul_le_mul_right (B + 1) hQ
    have hlt : b i < (r : ℕ) + Q * (B + 1) + Q * t := by
      have := hb i
      omega
    have hd : a i ∣ Q := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    have hc1 : Q * (B + 1) ≡ 0 [MOD a i] := (dvd_mul_of_dvd_left hd _).modEq_zero_nat
    have hc2 : Q * t ≡ 0 [MOD a i] := (dvd_mul_of_dvd_left hd _).modEq_zero_nat
    have hc := ((r.property i (Finset.mem_univ i)).add hc1).add hc2
    simp only [Nat.add_zero] at hc
    exact ⟨hlt, hc.symm.dvd'⟩

/-- Division by a progression modulus gives another affine progression. -/
theorem progression_quotient {a b x Q t : ℕ} (ha : 0 < a) (hbx : b ≤ x) (hQ : a ∣ Q) :
    (x + Q * t - b) / a = (x - b) / a + (Q / a) * t := by
  have hstep : Q * t = a * ((Q / a) * t) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' hQ]
  rw [Nat.add_comm x, Nat.add_sub_assoc hbx, Nat.add_comm (Q * t), hstep,
    Nat.add_mul_div_left _ _ ha]

/-- A coprime step visits any one residue at most `M / p + 1` times. -/
theorem affine_dvd_count_le {p d b M : ℕ} (hpd : p.Coprime d) :
    ((Finset.range M).filter fun t ↦ p ∣ b + d * t).card ≤ M / p + 1 := by
  rw [← Finset.card_range (M / p + 1)]
  apply Finset.card_le_card_of_injOn (fun t ↦ t / p)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hx.1.le))
  · intro x hx y hy hxy
    change x / p = y / p at hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    have hc := hx.2.modEq_zero_nat.trans hy.2.modEq_zero_nat.symm
    have hmod : x % p = y % p :=
      (Nat.ModEq.add_left_cancel' b hc).cancel_left_of_coprime hpd
    calc
      x = x % p + p * (x / p) := (Nat.mod_add_div _ _).symm
      _ = y % p + p * (y / p) := by rw [hmod, hxy]
      _ = y := Nat.mod_add_div _ _

end ErdosSwarm.Erdos69
