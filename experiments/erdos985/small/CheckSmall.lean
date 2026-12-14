import ErdosSwarm

/-! # Checking the `p < 100` case of Erdős Problem 985

`ErdosSwarm.Erdos985Small` proves FC's `erdos_985` (FC `985.lean`, line 44) for the odd primes
`p < 100` only: a partial result. This fixture restates both module theorems, derives the
`p = 97` instance (whose least prime primitive root is `5`) and pins the axioms. -/

namespace ErdosSwarm.Erdos985

/- ## The two module theorems, restated -/

example {m n : ℕ} (x : ZMod m) (hn : 0 < n) (hx : x ^ n = 1)
    (hd : ∀ r < n + 1, r.Prime → r ∣ n → x ^ (n / r) ≠ 1) : orderOf x = n :=
  orderOf_eq_of_check x hn hx hd

example : ∀ p : ℕ, p.Prime → p ≠ 2 → p < 100 →
    ∃ q, q.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1 :=
  exists_prime_primitive_root_of_lt_hundred

/- ## The instance `p = 97` -/

/-- `97` has a prime primitive root below it. -/
example : ∃ q : ℕ, q.Prime ∧ q < 97 ∧ orderOf (q : ZMod 97) = 96 :=
  exists_prime_primitive_root_of_lt_hundred 97 (by norm_num) (by norm_num) (by norm_num)

/-- `5` is a primitive root modulo `97`: its order is `96`. -/
example : orderOf (5 : ZMod 97) = 96 :=
  orderOf_eq_of_check _ (by norm_num) (by decide +kernel) (by decide +kernel)

end ErdosSwarm.Erdos985

/- ## Axioms -/

/--
info: 'ErdosSwarm.Erdos985.exists_prime_primitive_root_of_lt_hundred' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos985.exists_prime_primitive_root_of_lt_hundred
