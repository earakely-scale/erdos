import ErdosSwarm

/-! Checks of polynomial representation growth for zero-containing radix alphabets. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset
open scoped Pointwise

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D) :
    ∃ α : ℝ, 0 < α ∧ {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  exists_pos_hasDensity_zero_pos_sumRep_digitFamily_le_rpow hq hD h0

example {q p : ℕ} {D : Finset ℕ} {α : ℝ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (h0 : 0 ∈ D) (hp : 4 * q ≤ 2 ^ p) (hα : 0 ≤ α)
    (hgap : (q : ℝ) ^ ((p : ℝ) * α) * (D.card + 1 / 2 : ℝ) < q) :
    {n : ℕ | 0 < sumRep (digitFamily q D) n ∧
      (sumRep (digitFamily q D) n : ℝ) ≤ (n : ℝ) ^ α}.HasDensity 0 :=
  hasDensity_zero_pos_sumRep_digitFamily_le_rpow hq hD h0 hp hα hgap

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q) (h0 : 0 ∈ D)
    (hfin : (digitFamily q D + digitFamily q D)ᶜ.Finite) :
    ∃ α : ℝ, 0 < α ∧ {n : ℕ | (n : ℝ) ^ α < (sumRep (digitFamily q D) n : ℝ)}.HasDensity 1 :=
  exists_pos_hasDensity_one_rpow_lt_sumRep_digitFamily_of_cofinite hq hD h0 hfin

section

local notation "A" => digitFamily 3 {0, 2}

private theorem even_of_even_ternary_digits {x : ℕ} (hx : x ∈ A) : Even x := by
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  clear hx
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa [digitBlock] using hk
    simp [hx0]
  | succ k ih =>
    obtain ⟨a, ha, d, hd, rfl⟩ := mem_image₂.mp hk
    obtain ⟨b, hb⟩ := ih ha
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact ⟨3 * b, by omega⟩
    · exact ⟨3 * b + 1, by omega⟩

example {n : ℕ} (hn : Odd n) : sumRep A n = 0 := by
  apply (ErdosSwarm.Erdos28.sumRep_eq_zero_iff_not_mem_add _ n).mpr
  rintro ⟨a, ha, b, hb, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hn)
    ((even_of_even_ternary_digits ha).add (even_of_even_ternary_digits hb))

-- At exponent 1/32 the growth base is (5/2) times the eighth root of three.
example : {n : ℕ | 0 < sumRep A n ∧ (sumRep A n : ℝ) ≤ (n : ℝ) ^ (1 / 32 : ℝ)}.HasDensity 0 := by
  apply hasDensity_zero_pos_sumRep_digitFamily_le_rpow (p := 4)
    (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hcard : ({0, 2} : Finset ℕ).card = 2 := by decide
  rw [hcard]
  have hpow : ((3 : ℝ) ^ (8 : ℝ)⁻¹) ^ 8 = 3 :=
    Real.rpow_inv_natCast_pow (by norm_num) (by decide : (8 : ℕ) ≠ 0)
  have hroot : (3 : ℝ) ^ (8 : ℝ)⁻¹ < 6 / 5 := by
    apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num : (0 : ℝ) ≤ 6 / 5)
      (by decide : (8 : ℕ) ≠ 0)).mp
    rw [hpow]
    norm_num
  norm_num at hroot ⊢
  linarith

end

section

local notation "A" => digitFamily 3 {0, 1}

private theorem covering_ternary_digits : (A + A)ᶜ.Finite :=
  (finite_compl_digitFamily_add_self_iff (by decide) (by decide) (by decide)).mpr (by decide)

example : ∃ α : ℝ, 0 < α ∧ {n : ℕ | (n : ℝ) ^ α < (sumRep A n : ℝ)}.HasDensity 1 :=
  exists_pos_hasDensity_one_rpow_lt_sumRep_digitFamily_of_cofinite
    (by decide) (by decide) (by decide) covering_ternary_digits

end

example (q : ℕ) (hq : 2 ≤ q) (n : ℕ) : sumRep (digitFamily q (range q)) n = n + 1 := by
  rw [digitFamily_range_eq_univ hq]
  simp [sumRep_def]

example (n : ℕ) : sumRep (digitFamily 3 {0}) n = if n = 0 then 1 else 0 := by
  have hblock (k : ℕ) : digitBlock 3 {0} k = {0} := by
    induction k with
    | zero => rfl
    | succ k ih => simp [digitBlock, ih]
  rw [sumRep_digitFamily_eq_block_of_lt (k := n) (by decide) (by decide)
    (Nat.lt_pow_self (by decide : 1 < 3)), hblock, ← cnt_eq_sumRep]
  by_cases hn : n = 0 <;> simp [cnt, filter_singleton, hn]

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_zero_pos_sumRep_digitFamily_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_zero_pos_sumRep_digitFamily_le_rpow

/-- info: 'ErdosSwarm.Erdos28Windows.exists_pos_hasDensity_zero_pos_sumRep_digitFamily_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pos_hasDensity_zero_pos_sumRep_digitFamily_le_rpow

/-- info: 'ErdosSwarm.Erdos28Windows.exists_pos_hasDensity_one_rpow_lt_sumRep_digitFamily_of_cofinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_pos_hasDensity_one_rpow_lt_sumRep_digitFamily_of_cofinite
