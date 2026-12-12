import FormalConjectures.ErdosProblems.«148»

/-!
# Erdős #148: an explicit doubly exponential upper bound for `F k`

For FC's `Erdos148.F k`, the number of `k`-element sets of positive integers whose reciprocals sum
to `1`:

* `le_of_sum_eq`: if `S` is a `k`-element set of positive integers with `∑_{n ∈ S} 1/n = a/b`
  (`a, b ≥ 1`), then every element of `S` is at most `(k b) ^ 2 ^ k`. The least element `m`
  satisfies `a/b ≤ k/m`, so `m ≤ a m ≤ k b`. Removing it leaves the sum `(a m − b)/(b m)` over
  `k − 1` elements, with `a m > b` when `k ≥ 2`. Its denominator is `b m ≤ k b²`, and
  `((k − 1) · b m) ^ 2 ^ (k − 1) ≤ ((k b)²) ^ 2 ^ (k − 1) = (k b) ^ 2 ^ k`.
* `F_le_choose`: `F k ≤ (k ^ 2 ^ k + 1).choose k`, since every solution is a `k`-subset of
  `{0, …, k ^ 2 ^ k}`.
* `F_le_pow`: `F k ≤ k ^ (k * (2 ^ k + 1))` for `k ≥ 2`.

This is the trivial bound `log F(k) = O(2^k k log k)`. Elsholtz and Planitzer's bound
`F(k) ≤ c₀ ^ ((1/5 + o(1)) 2^k)` (FC `erdos_148.variants.upper_bound`) is much stronger.
-/

namespace ErdosSwarm.Erdos148

open Finset

/-- Every element of a `k`-element set of positive integers with reciprocal sum `a / b`
(`a, b ≥ 1`) is at most `(k b) ^ 2 ^ k`. -/
theorem le_of_sum_eq : ∀ (k : ℕ) (S : Finset ℕ) (a b : ℕ), S.card = k → (∀ n ∈ S, 0 < n) →
    0 < a → 0 < b → ∑ n ∈ S, (1 : ℚ) / n = a / b → ∀ n ∈ S, n ≤ (k * b) ^ 2 ^ k := by
  intro k
  induction k with
  | zero =>
    intro S a b hk _ _ _ _ n hn
    rw [card_eq_zero] at hk
    simp [hk] at hn
  | succ k ih =>
    intro S a b hk hpos ha hb hsum n hn
    have hne : S.Nonempty := ⟨n, hn⟩
    set m := S.min' hne with hmdef
    have hmS : m ∈ S := S.min'_mem hne
    have hm0 : 0 < m := hpos m hmS
    have hmle : ∀ x ∈ S, m ≤ x := fun x hx => S.min'_le x hx
    -- `a m ≤ (k + 1) b`
    have hle_sum : ∑ x ∈ S, (1 : ℚ) / x ≤ ∑ _x ∈ S, (1 : ℚ) / m := by
      apply sum_le_sum
      intro x hx
      apply one_div_le_one_div_of_le (by exact_mod_cast hm0)
      exact_mod_cast hmle x hx
    rw [sum_const, hk, nsmul_eq_mul, hsum] at hle_sum
    have ham : a * m ≤ (k + 1) * b := by
      have hb' : (0 : ℚ) < b := by exact_mod_cast hb
      have hm' : (0 : ℚ) < m := by exact_mod_cast hm0
      rw [div_le_iff₀ hb', mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hm'] at hle_sum
      push_cast at hle_sum
      exact_mod_cast hle_sum
    have hbase : 1 ≤ (k + 1) * b := Nat.one_le_iff_ne_zero.mpr (by positivity)
    by_cases hnm : n = m
    · -- the least element
      rw [hnm]
      calc m ≤ a * m := Nat.le_mul_of_pos_left m ha
        _ ≤ (k + 1) * b := ham
        _ ≤ ((k + 1) * b) ^ 2 ^ (k + 1) := le_self_pow hbase (by positivity)
    · -- the remaining elements, by induction with sum `(a m - b) / (b m)`
      have hnE : n ∈ S.erase m := mem_erase.mpr ⟨hnm, hn⟩
      have hsplit := add_sum_erase S (fun x : ℕ => (1 : ℚ) / x) hmS
      rw [hsum] at hsplit
      have hrest : ∑ x ∈ S.erase m, (1 : ℚ) / x = a / b - 1 / m := by
        linarith
      have hrest_pos : (0 : ℚ) < ∑ x ∈ S.erase m, (1 : ℚ) / x := by
        apply sum_pos
        · intro x hx
          have : 0 < x := hpos x (mem_of_mem_erase hx)
          positivity
        · exact ⟨n, hnE⟩
      have hbm : b < a * m := by
        have hb' : (0 : ℚ) < b := by exact_mod_cast hb
        have hm' : (0 : ℚ) < m := by exact_mod_cast hm0
        have h1 : (0 : ℚ) < a / b - 1 / m := hrest ▸ hrest_pos
        rw [sub_pos, div_lt_div_iff₀ hm' hb'] at h1
        exact_mod_cast (by linarith : (b : ℚ) < a * m)
      have hcard : (S.erase m).card = k := by
        rw [card_erase_of_mem hmS, hk]; rfl
      have hrest' : ∑ x ∈ S.erase m, (1 : ℚ) / x = ((a * m - b : ℕ) : ℚ) / ((b * m : ℕ) : ℚ) := by
        rw [hrest, Nat.cast_sub hbm.le]
        have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
        push_cast
        field_simp
      have hIH := ih (S.erase m) (a * m - b) (b * m) hcard
        (fun x hx => hpos x (mem_of_mem_erase hx)) (by omega) (by positivity) hrest' n hnE
      calc n ≤ (k * (b * m)) ^ 2 ^ k := hIH
        _ ≤ (((k + 1) * b) ^ 2) ^ 2 ^ k := by
          apply Nat.pow_le_pow_left
          have hm_le : m ≤ (k + 1) * b := (Nat.le_mul_of_pos_left m ha).trans ham
          calc k * (b * m) ≤ (k + 1) * (b * m) := Nat.mul_le_mul_right _ (Nat.le_succ k)
            _ = (k + 1) * b * m := by ring
            _ ≤ (k + 1) * b * ((k + 1) * b) := Nat.mul_le_mul_left _ hm_le
            _ = ((k + 1) * b) ^ 2 := by ring
        _ = ((k + 1) * b) ^ 2 ^ (k + 1) := by rw [← pow_mul, pow_succ, mul_comm 2]

/-- `F k ≤ (k ^ 2 ^ k + 1).choose k`: every set counted by FC's `F k` is a `k`-subset of
`{0, …, k ^ 2 ^ k}`. -/
theorem F_le_choose (k : ℕ) : Erdos148.F k ≤ (k ^ 2 ^ k + 1).choose k := by
  have hsub : {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} ⊆
      (((range (k ^ 2 ^ k + 1)).powersetCard k : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    rintro S ⟨hk, h0, hs⟩
    rw [mem_coe, mem_powersetCard]
    refine ⟨fun n hn => mem_range.mpr (Nat.lt_succ_of_le ?_), hk⟩
    have h := le_of_sum_eq k S 1 1 hk (fun x hx => Nat.pos_of_ne_zero fun h => h0 (h ▸ hx))
      one_pos one_pos (by rw [hs]; norm_num) n hn
    simpa using h
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, card_powersetCard, card_range] at h
  exact h

/-- `F k ≤ k ^ (k * (2 ^ k + 1))` for `k ≥ 2`, i.e. `log F(k) ≤ k (2 ^ k + 1) log k`. -/
theorem F_le_pow {k : ℕ} (hk : 2 ≤ k) : Erdos148.F k ≤ k ^ (k * (2 ^ k + 1)) := by
  calc Erdos148.F k ≤ (k ^ 2 ^ k + 1).choose k := F_le_choose k
    _ ≤ (k ^ 2 ^ k + 1) ^ k := Nat.choose_le_pow _ _
    _ ≤ (k ^ (2 ^ k + 1)) ^ k := by
        apply Nat.pow_le_pow_left
        rw [pow_succ]
        have h1 : 1 ≤ k ^ 2 ^ k := Nat.one_le_pow _ _ (by omega)
        nlinarith
    _ = k ^ (k * (2 ^ k + 1)) := by rw [← pow_mul, mul_comm]

end ErdosSwarm.Erdos148
