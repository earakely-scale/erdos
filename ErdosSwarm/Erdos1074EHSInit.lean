import ErdosSwarm.Erdos1074EHS

/-!
# The first seven EHS numbers

For each EHS number below 18 we exhibit a prime divisor of `m! + 1` whose residue
modulo `m` differs from one. For each other positive `m` below 18 we give the full
prime factorization and check that every factor is congruent to one. Counting the
seven members below the cutoff identifies the initial segment of `Nat.nth EHSNumbers`.
-/

open Erdos1074 Nat
open scoped Nat

namespace ErdosSwarm.Erdos1074

private theorem not_mem_of_factors {m : ℕ} (factors : List ℕ)
    (hprod : factors.prod = m ! + 1)
    (hfactors : ∀ p ∈ factors, p.Prime ∧ p ≡ 1 [MOD m]) : m ∉ EHSNumbers := by
  rintro ⟨_, p, hp, hresidue, hdvd⟩
  rw [← hprod] at hdvd
  have hmem := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp)
    (fun a ha => Nat.prime_iff.mp (hfactors a ha).1) hdvd
  exact hresidue (hfactors p hmem).2

/-- Below 18, membership in the EHS set is decided by these seven values. -/
theorem mem_ehsNumbers_iff_of_lt {m : ℕ} (hm : m < 18) :
    m ∈ EHSNumbers ↔ m ∈ ({8, 9, 13, 14, 15, 16, 17} : Set ℕ) := by
  constructor
  · intro hehs
    by_contra hout
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hout
    have hmpos := hehs.1
    have hexcluded : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
        m = 10 ∨ m = 11 ∨ m = 12 := by omega
    rcases hexcluded with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_mem_of_factors [2] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [3] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [7] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [5, 5] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [11, 11] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [7, 103] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [71, 71] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [11, 329891] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [39916801] rfl (by norm_num [Nat.ModEq]) hehs
    · exact not_mem_of_factors [13, 13, 2834329] rfl (by norm_num [Nat.ModEq]) hehs
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 61, by decide +kernel⟩
    · exact ⟨by decide, 71, by decide +kernel⟩
    · exact ⟨by decide, 83, by decide +kernel⟩
    · exact ⟨by decide, 23, by decide +kernel⟩
    · exact ⟨by decide, 59, by decide +kernel⟩
    · exact ⟨by decide, 61, by decide +kernel⟩
    · exact ⟨by decide, 661, by decide +kernel⟩

/-- The upstream initial-segment statement for the EHS numbers. -/
theorem ehsNumbers_init : type_of% @_root_.Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  let := Classical.decPred (EHSNumbers : ℕ → Prop)
  have hcount : count EHSNumbers 18 = 7 := calc
    _ = ((Finset.range 18).filter (· ∈ ({8, 9, 13, 14, 15, 16, 17} : Finset ℕ))).card := by
      rw [count_eq_card_filter_range (EHSNumbers : ℕ → Prop) 18]
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro m hm
      change m ∈ EHSNumbers ↔ _
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert,
        Finset.mem_singleton] using mem_ehsNumbers_iff_of_lt (Finset.mem_range.mp hm)
    _ = 7 := by decide
  apply Set.Subset.antisymm
  · rintro _ ⟨k, ⟨_, hk⟩, rfl⟩
    have hlt : nth EHSNumbers k < 18 := nth_lt_of_lt_count (p := EHSNumbers) (by omega)
    exact (mem_ehsNumbers_iff_of_lt hlt).mp (nth_mem_of_infinite ehsNumbers_infinite k)
  · intro m hm
    have hlt : m < 18 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      omega
    have hehs := (mem_ehsNumbers_iff_of_lt hlt).mpr hm
    have hk := count_strict_mono (p := EHSNumbers) hehs hlt
    exact ⟨count EHSNumbers m, ⟨Nat.zero_le _, by omega⟩, nth_count (p := EHSNumbers) hehs⟩

end ErdosSwarm.Erdos1074
