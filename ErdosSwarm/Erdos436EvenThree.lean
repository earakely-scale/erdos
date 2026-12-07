import FormalConjectures.ErdosProblems.«436»
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Erdős Problem 436: `Λ(k, 3) = ∞` for even `k` (Lehmer–Lehmer)

`r k m p` is the least `n ≥ 1` such that `n, …, n + m - 1` are all nonzero `k`th power residues
modulo `p`, and `Λ(k, m)` is its limsup over primes.

* A `k`th power is a square when `k` is even, so `r 2 m p ≤ r k m p` (`r_two_le_of_even`). A run
  of `l ≥ 3` residues contains a run of `3`, so `r k 3 p ≤ r k l p` (`r_mono_length`).
* Fix `N`. Let `Q = 4 · ∏ m`, the product over `2 ≤ m ≤ N + 2` with `m ≡ 2 (mod 3)`. Then `Q` is
  prime to `3`, and Dirichlet's theorem gives arbitrarily large primes `p ≡ 3 (mod Q)`.
* For such `p` and each such `m`, `p ≡ 3 (mod 4m)`, so the Jacobi symbol satisfies
  `J(m | p) = J(m | 3) = J(2 | 3) = -1` (`jacobiSym.mod_right'`). So `m` is not a square mod `p`.
* Among `n, n + 1, n + 2` one is `≡ 2 (mod 3)`. So for `1 ≤ n ≤ N` the run starting at `n`
  contains a non-square, and `N + 1 ≤ r 2 3 p` (`le_r_two_three`).
* Hence `Λ(k, l) = ∞` for every even `k` and every `l ≥ 3`, in particular FC's `even_three`.
-/

open Filter

namespace ErdosSwarm.Erdos436

open _root_.Erdos436

/-- For even `k`, a `k`th power residue is a quadratic residue. -/
theorem isPowerResidue_two_of_even {k p a : ℕ} (hk : Even k) (h : IsPowerResidue k p a) :
    IsPowerResidue 2 p a := by
  obtain ⟨h0, x, hx⟩ := h
  obtain ⟨j, rfl⟩ := hk
  exact ⟨h0, x ^ j, by rw [← hx, ← pow_mul, mul_two]⟩

/-- For even `k`, `r 2 m p ≤ r k m p`. -/
theorem r_two_le_of_even {k m p : ℕ} (hk : Even k) : r 2 m p ≤ r k m p :=
  le_iInf₂ fun n hn =>
    iInf₂_le n ⟨hn.1, fun i hi => isPowerResidue_two_of_even hk (hn.2 i hi)⟩

/-- A longer run of residues contains a shorter one: `r k m p ≤ r k l p` for `m ≤ l`. -/
theorem r_mono_length {k m l p : ℕ} (hml : m ≤ l) : r k m p ≤ r k l p :=
  le_iInf₂ fun n hn => iInf₂_le n ⟨hn.1, fun i hi => hn.2 i (by omega)⟩

/-- If `p ≡ 3 (mod 4m)` and `m ≡ 2 (mod 3)`, then `m` is not a square modulo `p`. -/
theorem not_isSquare_of_mod {m p : ℕ} (hp : p % (4 * m) = 3) (hm : m % 3 = 2) :
    ¬ IsSquare ((m : ℤ) : ZMod p) := by
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one
  have hodd : Odd p := by
    rw [Nat.odd_iff]
    have h4 : p % 4 = p % (4 * m) % 4 := (Nat.mod_mul_right_mod p 4 m).symm
    omega
  rw [jacobiSym.mod_right' m hodd, hp]
  have e : (m : ℤ) % ((3 : ℕ) : ℤ) = (2 : ℤ) % ((3 : ℕ) : ℤ) := by omega
  rw [jacobiSym.mod_left' e]
  norm_num

/-- A non-square is not a quadratic residue in the sense of `IsPowerResidue`. -/
theorem not_isPowerResidue_two_of_mod {m p : ℕ} (hp : p % (4 * m) = 3) (hm : m % 3 = 2) :
    ¬ IsPowerResidue 2 p m := by
  rintro ⟨-, x, hx⟩
  apply not_isSquare_of_mod hp hm
  rw [Int.cast_natCast, ← hx]
  exact ⟨x, sq x⟩

/-- The modulus `Q = 4 · ∏ m` over `m < N + 3` with `m ≡ 2 (mod 3)`. -/
def modulus (N : ℕ) : ℕ :=
  4 * ∏ m ∈ (Finset.range (N + 3)).filter (fun m => m % 3 = 2), m

theorem modulus_pos (N : ℕ) : 0 < modulus N := by
  unfold modulus
  refine Nat.mul_pos (by norm_num) (Finset.prod_pos fun m hm => ?_)
  have := (Finset.mem_filter.1 hm).2
  omega

theorem coprime_three_modulus (N : ℕ) : Nat.Coprime 3 (modulus N) := by
  unfold modulus
  refine Nat.Coprime.mul_right (by norm_num) (Nat.Coprime.prod_right fun m hm => ?_)
  have hm3 := (Finset.mem_filter.1 hm).2
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)

theorem dvd_modulus {N m : ℕ} (hm : m ≤ N + 2) (hm3 : m % 3 = 2) : 4 * m ∣ modulus N := by
  unfold modulus
  refine Nat.mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem _ ?_)
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, hm3⟩

/-- **Lower bound**: if `p ≡ 3 (mod Q)`, then no run of three quadratic residues starts in
`[1, N]`, so `N + 1 ≤ r 2 3 p`. -/
theorem le_r_two_three {N p : ℕ} (hp : p % modulus N = 3) : ((N + 1 : ℕ) : ℕ∞) ≤ r 2 3 p := by
  refine le_iInf₂ fun n hn => ?_
  by_contra hlt
  have hnN : n ≤ N := by
    have : n < N + 1 := by exact_mod_cast not_le.1 hlt
    omega
  obtain ⟨i, hi, hi3⟩ : ∃ i < 3, (n + i) % 3 = 2 := by
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
    · exact ⟨2, by norm_num, by omega⟩
    · exact ⟨1, by norm_num, by omega⟩
    · exact ⟨0, by norm_num, by omega⟩
  have hdvd := dvd_modulus (N := N) (m := n + i) (by omega) hi3
  have hpm : p % (4 * (n + i)) = 3 := by
    rw [← Nat.mod_mod_of_dvd p hdvd, hp]
    exact Nat.mod_eq_of_lt (by omega)
  exact not_isPowerResidue_two_of_mod hpm hi3 (hn.2 i hi)

/-- For every `N` there are arbitrarily large primes `p` with `N + 1 ≤ r 2 3 p`. -/
theorem exists_prime_le_r_two_three (N a : ℕ) :
    ∃ p > a, p.Prime ∧ ((N + 1 : ℕ) : ℕ∞) ≤ r 2 3 p := by
  have hQ := modulus_pos N
  have := NeZero.of_pos hQ
  have hunit : IsUnit ((3 : ℕ) : ZMod (modulus N)) :=
    (ZMod.isUnit_iff_coprime 3 (modulus N)).2 (coprime_three_modulus N)
  obtain ⟨p, hpa, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit a
  refine ⟨p, hpa, hp, le_r_two_three ?_⟩
  rw [ZMod.natCast_eq_natCast_iff'] at hmod
  rw [hmod]
  apply Nat.mod_eq_of_lt
  have h4 : 4 ≤ modulus N := by
    unfold modulus
    have : 0 < ∏ m ∈ (Finset.range (N + 3)).filter (fun m => m % 3 = 2), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_filter.1 hm).2; omega
    omega
  omega

/-- **Erdős #436 (Lehmer–Lehmer)**: `Λ(k, l) = ∞` for every even `k` and every `l ≥ 3`. -/
theorem runLimsup_eq_top_of_even {k l : ℕ} (hk : Even k) (hl : 3 ≤ l) : runLimsup k l = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro N
  apply le_limsup_of_frequently_le'
  rw [frequently_inf_principal, frequently_atTop]
  intro a
  obtain ⟨p, hpa, hp, hle⟩ := exists_prime_le_r_two_three N a
  refine ⟨p, hpa.le, hp, ?_⟩
  calc (N : ℕ∞) ≤ ((N + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_succ N
    _ ≤ r 2 3 p := hle
    _ ≤ r k 3 p := r_two_le_of_even hk
    _ ≤ r k l p := r_mono_length hl

/-- FC `erdos_436.variants.even_three`. -/
theorem even_three : type_of% @_root_.Erdos436.erdos_436.variants.even_three :=
  fun _ _ hk => runLimsup_eq_top_of_even hk le_rfl

end ErdosSwarm.Erdos436
