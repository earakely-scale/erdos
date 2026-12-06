import ErdosSwarm

/-! Root-import checks for the almost-all Goldbach reduction of Erdős #955. -/

namespace CheckGoldbach

open ErdosSwarm.Erdos955
open _root_.Erdos955 (s)

example : s '' distinctOddSemiprimes = Nat.succ ''
    {m : ℕ | ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p + q} :=
  image_s_distinctOddSemiprimes

example (h : {m : ℕ | Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q}.HasDensity 0) :
    (s '' distinctOddSemiprimes).HasDensity (1 / 2 : ℝ) :=
  hasDensity_image_s_distinctOddSemiprimes h

example (h : {m : ℕ | Even m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q}.HasDensity 0) :
    type_of% @_root_.Erdos955.erdos_955.variants.positive_density :=
  positive_density_of_goldbachExceptions h

-- Equal primes witness ordinary Goldbach, including the even-prime representation at four.
example : 4 ∉ goldbachExceptions ∧ 6 ∉ goldbachExceptions :=
  ⟨fun h => h.2 ⟨2, 2, by decide⟩, fun h => h.2 ⟨3, 3, by decide⟩⟩

example : ∃ p : ℕ, p.Prime ∧ 4 = 2 * p := by
  apply eq_two_mul_prime_of_notMem_distinctOddPrimeSums (by decide) ⟨2, 2, by decide⟩
  rintro ⟨p, q, hp, hq, _, _, hpq, heq⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  omega

-- Six has only the prime representation 3 + 3, so its successor is missing.
example : 7 ∉ s '' distinctOddSemiprimes := by
  rw [image_s_distinctOddSemiprimes]
  rintro ⟨_, ⟨p, q, hp, hq, hpo, hqo, hpq, rfl⟩, heq⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  rw [Nat.odd_iff] at hpo hqo
  omega

example : s 15 = 9 ∧ 9 ∈ s '' distinctOddSemiprimes := by
  have h15 : 15 ∈ distinctOddSemiprimes := ⟨3, 5, by decide⟩
  have hs := s_mul_prime (p := 3) (q := 5) (by decide) (by decide) (by decide)
  exact ⟨hs, 15, h15, hs⟩

-- Ten has both 5 + 5 and 3 + 7, and the latter puts 11 in the image via 21.
example : 10 = 5 + 5 ∧ Nat.Prime 5 ∧ 21 ∈ distinctOddSemiprimes ∧ s 21 = 11 ∧
    11 ∈ s '' distinctOddSemiprimes := by
  have h21 : 21 ∈ distinctOddSemiprimes := ⟨3, 7, by decide⟩
  have hs := s_mul_prime (p := 3) (q := 7) (by decide) (by decide) (by decide)
  exact ⟨rfl, by decide, h21, hs, 21, h21, hs⟩

#print axioms image_s_distinctOddSemiprimes
#print axioms eq_two_mul_prime_of_notMem_distinctOddPrimeSums
#print axioms odd_sdiff_image_s_distinctOddSemiprimes_subset
#print axioms hasDensity_zero_image_succ
#print axioms hasDensity_image_s_distinctOddSemiprimes
#print axioms positive_density_of_goldbachExceptions

end CheckGoldbach
