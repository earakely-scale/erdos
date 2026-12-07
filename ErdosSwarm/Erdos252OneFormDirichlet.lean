import ErdosSwarm.Erdos252PredPrimeTuples
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# The one-form prime-tuple hypothesis for Erdős #252 at `k = 2`

At `k = 2` the hypothesis of `irrational_of_pred_prime_tuples` concerns a single
linear form `a n + b` with `a > 0`. If every prime misses some value, then no
prime divides both `a` and `b`, since such a prime would divide every value.
So `a` and `b` are coprime. Dirichlet's theorem then gives primes `p ≡ b (mod a)`
above any bound, and each such `p` equals `a n + b` with `n = (p - b) / a`.
-/

namespace ErdosSwarm.Erdos252

open scoped Nat

/-- If every prime misses some value of `a n + b`, then `a` and `b` are coprime. -/
lemma coprime_of_forall_prime_exists_not_dvd {a b : ℕ}
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ a * n + b) : Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  obtain ⟨n, hn⟩ := h p hp
  exact hn (dvd_add (hpa.mul_right n) hpb)

/-- Dirichlet's theorem for one linear form: if `0 < a` and `a`, `b` are coprime,
then `a n + b` is prime for arbitrarily large `n`. -/
lemma exists_gt_prime_linear_form {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b)
    (N : ℕ) : ∃ n > N, (a * n + b).Prime := by
  have : NeZero a := ⟨ha.ne'⟩
  have hu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hab.symm
  obtain ⟨p, hpN, hp, hpb⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu (a * N + b)
  have hmod : b ≡ p [MOD a] := ((ZMod.natCast_eq_natCast_iff p b a).mp hpb).symm
  have hbp : b ≤ p := by omega
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_dvd' hbp).mp hmod
  have hp' : p = a * n + b := by omega
  refine ⟨n, ?_, hp' ▸ hp⟩
  by_contra hle
  have : a * n ≤ a * N := Nat.mul_le_mul_left a (by omega)
  omega

/-- One linear form with positive slope is prime infinitely often as soon as
every prime misses one of its values. -/
theorem linear_form_prime_infinite {a b : ℕ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ a * n + b) :
    Set.Infinite {n : ℕ | (a * n + b).Prime} := by
  have hab := coprime_of_forall_prime_exists_not_dvd h
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hp⟩ := exists_gt_prime_linear_form ha hab N
  exact ⟨n, hp, hn⟩

/-- The uniform one-form prime-tuple hypothesis taken by
`irrational_of_pred_prime_tuples` at `k = 2`, proved from Dirichlet's theorem. -/
theorem pred_prime_tuples_two :
    ∀ (a : Fin (2 - 1) → ℕ+) (b : Fin (2 - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime} := by
  intro a b h
  have h0 : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ (a 0 : ℕ) * n + b 0 := by
    intro p hp
    obtain ⟨n, hn⟩ := h p hp
    exact ⟨n, by simpa [Fin.prod_univ_one] using hn⟩
  have hset : {n : ℕ | ∀ i, (a i * n + b i).Prime} =
      {n : ℕ | ((a 0 : ℕ) * n + b 0).Prime} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hn
      exact hn 0
    · intro hn i
      rwa [show i = 0 from Fin.eq_zero i]
  rw [hset]
  exact linear_form_prime_infinite (a 0).pos h0

/-- With the one-form hypothesis discharged, `irrational_of_pred_prime_tuples`
gives the `k = 2` case of Erdős #252 unconditionally. -/
theorem irrational_erdos_252_sum_two_of_dirichlet :
    Irrational (_root_.Erdos252.erdos_252_sum 2) :=
  irrational_of_pred_prime_tuples le_rfl pred_prime_tuples_two

end ErdosSwarm.Erdos252
