import FormalConjectures.ErdosProblems.«459»

/-!
# Erdős Problem 459: `u + 2 ≤ f u ≤ u²`, with `f p = p²` for primes

FC's `Erdos459.f u` is the least `v > u` whose prime factors all divide `u`. Both
`research solved` statements of FC 459.lean are elementary:

* `two_add_le_f` / `f_le_sq` (`erdos_459`): for `u ≥ 2`, `u²` is in the set (it is `> u` and
  has the same prime factors), so the set is nonempty and `f u ≤ u²`. Also `u + 1` is not in
  the set: it is `≥ 2`, so it has a prime factor `q`, and `q ∣ u` would give `q ∣ 1`. Every
  member is `> u` and `≠ u + 1`, hence `≥ u + 2`.
* `f_prime` (`erdos_459.variants.upper_tight`): for a prime `p`, a member `v > p` has
  `primeFactors v ⊆ {p}`, so `v = p ^ k` with `k` its number of prime factors (with
  multiplicity). Since `v > p`, `k ≥ 2`, hence `v ≥ p²`. Together with `f p ≤ p²` this
  gives `f p = p²`.
-/

namespace ErdosSwarm.Erdos459

open _root_.Erdos459

/-- The set whose infimum is `f u`. -/
theorem f_eq (u : ℕ) : f u = sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors} := rfl

/-- `u²` lies in the set for `u ≥ 2`. -/
theorem sq_mem {u : ℕ} (hu : 2 ≤ u) : u < u ^ 2 ∧ (u ^ 2).primeFactors ⊆ u.primeFactors := by
  refine ⟨?_, ?_⟩
  · nlinarith
  · rw [Nat.primeFactors_pow _ two_ne_zero]

/-- `f u ≤ u²` for `u ≥ 2`. -/
theorem f_le_sq {u : ℕ} (hu : 2 ≤ u) : f u ≤ u ^ 2 :=
  Nat.sInf_le (sq_mem hu)

/-- `f u` lies in its defining set for `u ≥ 2`. -/
theorem f_mem {u : ℕ} (hu : 2 ≤ u) : u < f u ∧ (f u).primeFactors ⊆ u.primeFactors :=
  Nat.sInf_mem (s := {v | u < v ∧ v.primeFactors ⊆ u.primeFactors}) ⟨u ^ 2, sq_mem hu⟩

/-- `u + 1` is not in the set: it has a prime factor, and no prime divides both `u` and
`u + 1`. -/
theorem succ_not_mem {u : ℕ} (hu : 1 ≤ u) : ¬ (u + 1).primeFactors ⊆ u.primeFactors := by
  intro h
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (n := u + 1) (by omega)
  have hqu : q ∣ u := Nat.dvd_of_mem_primeFactors
    (h (Nat.mem_primeFactors.2 ⟨hq, hqd, by omega⟩))
  have : q ∣ 1 := (Nat.dvd_add_right hqu).1 hqd
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

/-- `u + 2 ≤ f u` for `u ≥ 2`. -/
theorem two_add_le_f {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u := by
  obtain ⟨hlt, hsub⟩ := f_mem hu
  by_contra! h
  have : f u = u + 1 := by omega
  exact succ_not_mem (by omega) (this ▸ hsub)

/-- FC's `erdos_459`: `u + 2 ≤ f u ∧ f u ≤ u ^ 2` for `u ≥ 2`. -/
theorem bounds {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 :=
  ⟨two_add_le_f hu, f_le_sq hu⟩

/-- A number `> p` all of whose prime factors equal `p` is at least `p²`. -/
theorem sq_le_of_primeFactors_subset {p v : ℕ} (hp : p.Prime) (hv : p < v)
    (hsub : v.primeFactors ⊆ p.primeFactors) : p ^ 2 ≤ v := by
  have hv0 : v ≠ 0 := by omega
  rw [hp.primeFactors] at hsub
  have hpow : v = p ^ v.primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd hv0 (fun {d} hd hdv => ?_)
    exact Finset.mem_singleton.1 (hsub (Nat.mem_primeFactors.2 ⟨hd, hdv, hv0⟩))
  have hk : 2 ≤ v.primeFactorsList.length := by
    by_contra! hk
    have h1 : p ^ v.primeFactorsList.length ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos (by omega)
    rw [← hpow, pow_one] at h1
    omega
  rw [hpow]
  exact Nat.pow_le_pow_right hp.pos hk

/-- FC's `erdos_459.variants.upper_tight`: `f p = p ^ 2` for a prime `p`. -/
theorem f_prime {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  obtain ⟨hlt, hsub⟩ := f_mem hp.two_le
  exact le_antisymm (f_le_sq hp.two_le) (sq_le_of_primeFactors_subset hp hlt hsub)

end ErdosSwarm.Erdos459
