import FormalConjectures.ErdosProblems.«291»

/-!
# A common divisor in Erdős #291(ii)

Formal Conjectures attributes the leading ternary digit observation to Steinerberger.
Take `q = 3^m` and `n = 2q`. In the sum defining `a n`, the terms with denominators
`q` and `2q` add to `3 * (L n / n)`. For every other denominator `k`, the factor
`q` divides `(L n / k) * k`. Since `q ∤ k`, the quotient must contain a factor of three.
-/

namespace ErdosSwarm.Erdos291

open Finset
open _root_.Erdos291 (a L)

private theorem three_dvd_quotient {m k t : ℕ} (hk : k ∣ t) (hpow : 3 ^ m ∣ t)
    (hmiss : ¬ 3 ^ m ∣ k) : 3 ∣ t / k := by
  by_contra h
  have hcop := Nat.Coprime.pow_left m (Nat.prime_three.coprime_iff_not_dvd.mpr h)
  exact hmiss (hcop.dvd_of_dvd_mul_left (by rwa [Nat.div_mul_cancel hk]))

/-- Three divides both the harmonic numerator and its common denominator at `2 * 3^m`. -/
theorem three_dvd_gcd {m : ℕ} (hm : 1 ≤ m) :
    3 ∣ Nat.gcd (a (2 * 3 ^ m)) (L (2 * 3 ^ m)) := by
  let q := 3 ^ m
  let n := 2 * q
  let s := Icc 1 n
  have hq : 0 < q := pow_pos (by decide) _
  have hqn : q < n := by dsimp only [n]; omega
  have hns : n ∈ s := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hqs : q ∈ s.erase n := mem_erase.mpr ⟨hqn.ne, mem_Icc.mpr ⟨hq, hqn.le⟩⟩
  have hnL : n ∣ L n := dvd_lcm (f := id) hns
  have hqL : q ∣ L n := dvd_lcm (f := id) (mem_of_mem_erase hqs)
  refine Nat.dvd_gcd ?_ ((dvd_pow_self 3 (by omega : m ≠ 0)).trans hqL)
  change 3 ∣ ∑ k ∈ s, L n / k
  rw [← sum_erase_add s _ hns, ← sum_erase_add (s.erase n) _ hqs, Nat.add_assoc]
  apply dvd_add
  · apply dvd_sum
    intro k hk
    obtain ⟨hkq, hk⟩ := mem_erase.mp hk
    obtain ⟨hkn, hk⟩ := mem_erase.mp hk
    apply three_dvd_quotient (dvd_lcm (f := id) hk) hqL
    rintro ⟨c, hkc⟩
    change k = q * c at hkc
    obtain ⟨hkpos, hkle⟩ := mem_Icc.mp hk
    have hc : c ≤ 2 := Nat.le_of_mul_le_mul_left
      (calc q * c = k := hkc.symm
            _ ≤ n := hkle
            _ = q * 2 := Nat.mul_comm _ _) hq
    interval_cases c <;> simp_all [n, Nat.mul_comm]
  · obtain ⟨t, ht⟩ := hnL
    have htq : n * t = q * (2 * t) := by dsimp only [n]; ac_rfl
    rw [ht, Nat.mul_div_cancel_left _ (by omega : 0 < n), htq, Nat.mul_div_cancel_left _ hq]
    exact ⟨t, by omega⟩

/-- Infinitely many harmonic numerators have a nontrivial gcd with their common denominator. -/
theorem parts_ii : { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  have hmono : StrictMono (fun m : ℕ ↦ 2 * 3 ^ (m + 1)) := fun _ _ h ↦
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) (Nat.succ_lt_succ h)) (by decide)
  apply Set.infinite_of_injective_forall_mem hmono.injective
  intro m
  have hL : 0 < L (2 * 3 ^ (m + 1)) := Nat.pos_of_ne_zero <|
    lcm_ne_zero_iff.mpr fun k hk ↦ Nat.ne_of_gt (mem_Icc.mp hk).1
  exact lt_of_lt_of_le (by decide : 1 < 3) <| Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hL)
    (three_dvd_gcd (m := m + 1) (by omega))

end ErdosSwarm.Erdos291
