import Mathlib.NumberTheory.LucasPrimality

/-!
# Kernel-checked Pratt (Lucas) primality certificates

`norm_num` proves `Nat.Prime p` by trial division up to `√p`; around `p ≈ 10¹²` this can
exhaust the kernel's recursion depth, depending on the environment. Here `powModAux` is binary modular exponentiation by
structural recursion on a fuel argument, so `decide +kernel` evaluates it with the kernel's
GMP-accelerated `Nat` operations, and `prime_of_lucas` turns Mathlib's `lucas_primality` into a
certificate in `ℕ`: a witness `a`, the factorization of `p - 1` as a list of prime powers, and the
`powModAux` checks. Prime factors of `p - 1` may themselves be certified the same way. Used for the
long progressions of consecutive primes in Erdős Problem 141.
-/

namespace ErdosSwarm.PrimeCert

/-- Binary modular exponentiation with structural fuel; the fuel-exhausted case
falls back to the definition, so the evaluation lemma needs no fuel bound. -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => a ^ b % m
  | fuel + 1, a, b =>
    if b = 0 then 1 % m else
      let r := powModAux m fuel (a * a % m) (b / 2)
      if b % 2 = 1 then a * r % m else r

theorem powModAux_eq (m fuel a b : ℕ) : powModAux m fuel a b = a ^ b % m := by
  induction fuel generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [powModAux, ih]
    have h2 : (a * a % m) ^ (b / 2) ≡ a ^ (2 * (b / 2)) [MOD m] := by
      rw [pow_mul, sq]; exact (Nat.mod_modEq _ _).pow _
    split_ifs with h0 h1
    · subst h0; simp
    · show a * ((a * a % m) ^ (b / 2) % m) ≡ a ^ b [MOD m]
      refine ((Nat.mod_modEq _ _).mul_left a).trans ((h2.mul_left a).trans ?_)
      rw [← pow_succ', show 2 * (b / 2) + 1 = b by omega]
    · show (a * a % m) ^ (b / 2) % m = a ^ b % m
      exact h2.trans (by rw [show 2 * (b / 2) = b by omega])

/-- Lucas (Pratt) primality certificate in `ℕ`: `p - 1 = ∏ q ^ e` over `fl`,
every `q` is prime, `a ^ (p-1) ≡ 1` and `a ^ ((p-1)/q) ≢ 1 (mod p)`. -/
theorem prime_of_lucas (p a : ℕ) (fl : List (ℕ × ℕ)) (hp : 2 ≤ p)
    (hfac : (fl.map fun x => x.1 ^ x.2).prod = p - 1)
    (hprime : ∀ x ∈ fl, x.1.Prime)
    (hpow : powModAux p 1024 a (p - 1) = 1)
    (hnot : ∀ x ∈ fl, powModAux p 1024 a ((p - 1) / x.1) ≠ 1) : p.Prime := by
  have h1 : 1 % p = 1 := Nat.one_mod_eq_one.mpr (by omega)
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have := (ZMod.natCast_eq_natCast_iff' (a ^ (p - 1)) 1 p).2
      (by rw [← powModAux_eq p 1024, hpow, h1])
    simpa using this
  · intro q hq hdvd h
    rw [← hfac] at hdvd
    obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).1 hdvd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).1 (hq.dvd_of_dvd_pow hqy)
    subst hqx
    apply hnot x hx
    have := (ZMod.natCast_eq_natCast_iff' (a ^ ((p - 1) / x.1)) 1 p).1 (by push_cast; exact h)
    rw [powModAux_eq, this, h1]

end ErdosSwarm.PrimeCert
