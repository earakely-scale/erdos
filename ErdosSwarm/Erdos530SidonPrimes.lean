import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# Erdős #530 — The primes form a Sidon set under multiplication

By unique factorization, a product of two primes determines the unordered pair of its factors.
Written additively, the primes form an infinite Sidon set in `Additive ℕ`.
-/

namespace ErdosSwarm

theorem isSidon_ofMul_image_primes :
    IsSidon (Additive.ofMul '' {p : ℕ | p.Prime}) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ h
  replace h : a * c = b * d := congrArg Additive.toMul h
  rcases (Nat.Prime.dvd_mul ha).1 (h ▸ dvd_mul_right a c) with hab | had
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hb).1 hab
    exact .inl ⟨rfl, congrArg _ (Nat.eq_of_mul_eq_mul_left ha.pos h)⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hd).1 had
    exact .inr ⟨rfl, congrArg _ (Nat.eq_of_mul_eq_mul_left ha.pos (h.trans (mul_comm b a)))⟩

end ErdosSwarm
