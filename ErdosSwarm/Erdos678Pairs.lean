import FormalConjectures.ErdosProblems.«678»

/-!
# Erdős Problem 678: for each `k` only finitely many pairs

Write `M(n, k) = lcm(n+1, …, n+k)` (`Finset.lcmInterval n k`). FC's
`erdos_678.variants.not_infinitely_many_pairs` says the pairs `(m, n)` with `m ≥ n + k` and
`M(m, k+1) < M(n, k)` are not infinite for all large `k`. We prove more: for every `k` the set
of pairs is finite.

* `lcmInterval_le`: `M(n, k) ≤ (n + k)^k`, since the lcm divides the product.
* `gcd_prod_dvd`: `gcd(a, ∏ s) ∣ ∏ gcd(a, x)`.
* `gcd_lcmInterval_le`: `gcd(m+j+1, M(m, j)) ≤ j^j`. Each `gcd(m+j+1, x)` with
  `x ∈ (m, m+j]` divides `m+j+1-x ∈ [1, j]`.
* `prod_le_lcmInterval_mul`: `∏_{x ∈ (m, m+j]} x ≤ M(m, j) · C j` with `C j = ∏_{t<j} t^t`,
  by induction on `j`, from `(m+j+1) · M(m, j) = M(m, j+1) · gcd(m+j+1, M(m, j))`.
* `pow_le_lcmInterval_mul`: hence `(m+1)^j ≤ M(m, j) · C j`.
* `pairs_subset`: a pair forces `(m+1)^(k+1) < m^k · C (k+1)`, so `m + 1 < C (k+1)` and
  `n ≤ m`. Then `pairs_finite` gives finiteness for every `k`.
* `not_infinitely_many_pairs`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos678

open Finset Filter

/-- The constant `C j = ∏_{t < j} t^t` in the lower bound for `M(m, j)`. -/
def C (j : ℕ) : ℕ := ∏ t ∈ range j, t ^ t

lemma C_pos (j : ℕ) : 0 < C j :=
  prod_pos fun _ _ => Nat.pow_self_pos

/-- `M(n, k) ≤ (n + k)^k`. -/
theorem lcmInterval_le (n k : ℕ) : lcmInterval n k ≤ (n + k) ^ k := by
  have hdvd : lcmInterval n k ∣ ∏ x ∈ Ioc n (n + k), x :=
    Finset.lcm_dvd fun x hx => dvd_prod_of_mem id hx
  have hpos : 0 < ∏ x ∈ Ioc n (n + k), x :=
    prod_pos fun x hx => by simp only [mem_Ioc] at hx; omega
  calc lcmInterval n k ≤ ∏ x ∈ Ioc n (n + k), x := Nat.le_of_dvd hpos hdvd
    _ ≤ ∏ _x ∈ Ioc n (n + k), (n + k) :=
        prod_le_prod' fun x hx => by simp only [mem_Ioc] at hx; omega
    _ = (n + k) ^ k := by simp

/-- `gcd(a, ∏ s) ∣ ∏_{x ∈ s} gcd(a, x)`. -/
theorem gcd_prod_dvd (a : ℕ) (s : Finset ℕ) :
    Nat.gcd a (∏ x ∈ s, x) ∣ ∏ x ∈ s, Nat.gcd a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [prod_insert hb, prod_insert hb]
    exact (Nat.gcd_mul_right_dvd_mul_gcd a b _).trans (Nat.mul_dvd_mul_left _ ih)

lemma Ioc_succ (m j : ℕ) : Ioc m (m + (j + 1)) = insert (m + j + 1) (Ioc m (m + j)) := by
  ext x; simp only [mem_Ioc, mem_insert]; omega

/-- `gcd(m+j+1, M(m, j)) ≤ j^j`. -/
theorem gcd_lcmInterval_le (m j : ℕ) : Nat.gcd (m + j + 1) (lcmInterval m j) ≤ j ^ j := by
  have hL : lcmInterval m j ∣ ∏ x ∈ Ioc m (m + j), x :=
    Finset.lcm_dvd fun x hx => dvd_prod_of_mem id hx
  have h1 : Nat.gcd (m + j + 1) (lcmInterval m j) ∣ ∏ x ∈ Ioc m (m + j), Nat.gcd (m + j + 1) x :=
    (Nat.gcd_dvd_gcd_of_dvd_right _ hL).trans (gcd_prod_dvd _ _)
  have hle : ∀ x ∈ Ioc m (m + j), Nat.gcd (m + j + 1) x ≤ j := by
    intro x hx
    simp only [mem_Ioc] at hx
    have hd : Nat.gcd (m + j + 1) x ∣ m + j + 1 - x :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hpos : 0 < ∏ x ∈ Ioc m (m + j), Nat.gcd (m + j + 1) x :=
    prod_pos fun x _ => Nat.gcd_pos_of_pos_left _ (by omega)
  calc Nat.gcd (m + j + 1) (lcmInterval m j)
      ≤ ∏ x ∈ Ioc m (m + j), Nat.gcd (m + j + 1) x := Nat.le_of_dvd hpos h1
    _ ≤ ∏ _x ∈ Ioc m (m + j), j := prod_le_prod' hle
    _ = j ^ j := by simp

/-- `∏_{x ∈ (m, m+j]} x ≤ M(m, j) · C j`. -/
theorem prod_le_lcmInterval_mul (m j : ℕ) :
    ∏ x ∈ Ioc m (m + j), x ≤ lcmInterval m j * C j := by
  induction j with
  | zero => simp [lcmInterval, C]
  | succ j ih =>
    have hnot : m + j + 1 ∉ Ioc m (m + j) := by simp
    have hprod : ∏ x ∈ Ioc m (m + (j + 1)), x = (m + j + 1) * ∏ x ∈ Ioc m (m + j), x := by
      rw [Ioc_succ, prod_insert hnot]
    have hlcm : lcmInterval m (j + 1) = Nat.lcm (m + j + 1) (lcmInterval m j) := by
      unfold lcmInterval
      rw [Ioc_succ, Finset.lcm_insert]
      rfl
    have hkey : (m + j + 1) * lcmInterval m j
        = lcmInterval m (j + 1) * Nat.gcd (m + j + 1) (lcmInterval m j) := by
      rw [hlcm, mul_comm (Nat.lcm _ _), Nat.gcd_mul_lcm]
    have hC : C (j + 1) = C j * j ^ j := by simp [C, prod_range_succ]
    calc ∏ x ∈ Ioc m (m + (j + 1)), x = (m + j + 1) * ∏ x ∈ Ioc m (m + j), x := hprod
      _ ≤ (m + j + 1) * (lcmInterval m j * C j) := Nat.mul_le_mul_left _ ih
      _ = lcmInterval m (j + 1) * Nat.gcd (m + j + 1) (lcmInterval m j) * C j := by
          rw [← mul_assoc, hkey]
      _ ≤ lcmInterval m (j + 1) * j ^ j * C j :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (gcd_lcmInterval_le m j))
      _ = lcmInterval m (j + 1) * C (j + 1) := by rw [hC]; ring

/-- `(m+1)^j ≤ M(m, j) · C j`. -/
theorem pow_le_lcmInterval_mul (m j : ℕ) : (m + 1) ^ j ≤ lcmInterval m j * C j := by
  calc (m + 1) ^ j = (m + 1) ^ (Ioc m (m + j)).card := by simp
    _ ≤ ∏ x ∈ Ioc m (m + j), x :=
        pow_card_le_prod _ _ _ fun x hx => by simp only [mem_Ioc] at hx; omega
    _ ≤ lcmInterval m j * C j := prod_le_lcmInterval_mul m j

/-- The pairs of FC's statement at a fixed `k`. -/
def pairs (k : ℕ) : Set (ℕ × ℕ) :=
  {(m, n) | n + k ≤ m ∧ lcmInterval m (k + 1) < lcmInterval n k}

/-- A pair has `n ≤ m < C (k+1)`. -/
theorem pairs_subset (k : ℕ) :
    pairs k ⊆ (Set.Iio (C (k + 1))) ×ˢ (Set.Iio (C (k + 1))) := by
  rintro ⟨m, n⟩ ⟨hnm, hlt⟩
  have hm : m < C (k + 1) := by
    have h1 := pow_le_lcmInterval_mul m (k + 1)
    have h2 : lcmInterval n k ≤ m ^ k :=
      (lcmInterval_le n k).trans (Nat.pow_le_pow_left hnm k)
    have hCpos := C_pos (k + 1)
    -- (m+1)^(k+1) ≤ M(m,k+1)·C < M(n,k)·C ≤ m^k·C ≤ (m+1)^k·C
    have h3 : (m + 1) ^ (k + 1) < (m + 1) ^ k * C (k + 1) := by
      calc (m + 1) ^ (k + 1) ≤ lcmInterval m (k + 1) * C (k + 1) := h1
        _ < lcmInterval n k * C (k + 1) := Nat.mul_lt_mul_of_pos_right hlt hCpos
        _ ≤ m ^ k * C (k + 1) := Nat.mul_le_mul_right _ h2
        _ ≤ (m + 1) ^ k * C (k + 1) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ m) k)
    rw [pow_succ, mul_comm ((m + 1) ^ k)] at h3
    exact lt_of_lt_of_le (Nat.lt_succ_self m)
      (le_of_lt (lt_of_mul_lt_mul_right' (by linarith [h3] : (m + 1) * (m + 1) ^ k <
        C (k + 1) * (m + 1) ^ k)))
  exact ⟨hm, lt_of_le_of_lt (by omega) hm⟩

/-- For every `k` there are only finitely many pairs. -/
theorem pairs_finite (k : ℕ) : (pairs k).Finite :=
  ((Set.finite_Iio _).prod (Set.finite_Iio _)).subset (pairs_subset k)

/-- Erdős #678, `variants.not_infinitely_many_pairs`. -/
theorem not_infinitely_many_pairs :
    type_of% @_root_.Erdos678.erdos_678.variants.not_infinitely_many_pairs := by
  intro h
  obtain ⟨k, hk⟩ := h.exists
  exact hk (pairs_finite k)

end ErdosSwarm.Erdos678
