import FormalConjectures.ErdosProblems.«382»

/-!
# Erdős Problem 382 (parts.ii) for `k ≤ 9`, by a factor certificate

Erdős Problem 382 (parts.ii) asks whether `v - u` can be arbitrarily large for pairs `u ≤ v`
such that the largest prime `p` dividing `∏_{u ≤ m ≤ v} m` has `p² ∣ ∏ m`
(`Erdos382.LargestPrimeRepeated u v`). This file proves the Formal Conjectures statement
`erdos_382.parts.ii` with the extra hypothesis `k ≤ 9` (`erdos_382_parts_ii_le_9`).

The witness is `(u, v) = (4928180396, 4928180405)`, so `v - u = 9`, with `p = 70201`. The ten
numbers factor as

* `4928180396 = 2² · 181 · 1409 · 4831`
* `4928180397 = 3 · 7 · 3343 · 70199`
* `4928180398 = 2 · 359 · 613 · 11197`
* `4928180399 = 23² · 2153 · 4327`
* `4928180400 = 2⁴ · 3³ · 5² · 11 · 13 · 3191`
* `4928180401 = 70201²`
* `4928180402 = 2 · 41 · 1193 · 50377`
* `4928180403 = 3 · 347 · 353 · 13411`
* `4928180404 = 2² · 7 · 19 · 2371 · 3907`
* `4928180405 = 5 · 17 · 37 · 277 · 5657`

so the largest prime factor of the product is `70201`, and `70201²` divides it.

`decide +kernel` on `LargestPrimeRepeated`, as FC's test `largestPrimeRepeated_48_50` does, did
not finish within 7 minutes here, because it trial-divides up to `70201`. Instead
`largestPrimeRepeated_of_cert` reduces the predicate to a certificate:

* `p` is prime (here `Nat.Prime 70201`, by `norm_num`);
* `p ^ 2` divides some `m ∈ [u, v]`;
* every prime factor of every `m ∈ [u, v]` is at most `p`.

The last point follows from writing each `m` as the product of a list of positive numbers
`≤ p` (`le_of_dvd_prod`), and those lists need not consist of primes. The only primality fact
used is `Nat.Prime 70201`.

Computation only, not Lean-checked: `experiments/erdos382/small/win.c` lists, for each `m` with
`p² ∣ m` where `p` is the largest prime factor of `m`, the longest window `[u, v] ∋ m` whose
members all have largest prime factor at most `p`. Up to `m ≤ 10¹⁰` (`win_1e10.log` there) the
only window with `v - u = 9` is this one. For `10¹⁰ ≤ m ≤ 4·10¹⁰`
(`experiments/erdos382/nine/win_1e10_4e10.log`) there are two more, at `u = 19647909234`
(`p = 140171`) and `u = 39999599995` (`p = 199999`), and none has `v - u ≥ 10`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos382Nine

open Erdos382

/-- A prime dividing the product of a list of positive numbers, each at most `B`, is at
most `B`. -/
theorem le_of_dvd_prod {B q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, (∀ a ∈ l, 0 < a ∧ a ≤ B) → q ∣ l.prod → q ≤ B
  | [], _, h => by
    have := Nat.le_of_dvd one_pos (by simpa using h)
    have := hq.two_le
    omega
  | a :: l, hl, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · obtain ⟨ha0, haB⟩ := hl a List.mem_cons_self
      exact (Nat.le_of_dvd ha0 h).trans haB
    · exact le_of_dvd_prod hq l (fun b hb => hl b (List.mem_cons_of_mem a hb)) h

/-- Certificate for `LargestPrimeRepeated u v`: a prime `p` with `p ^ 2` dividing some
`m ∈ [u, v]`, such that every prime factor of every `m ∈ [u, v]` is at most `p`. -/
theorem largestPrimeRepeated_of_cert {u v p : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : 2 ≤ v)
    (hp : p.Prime) (hsq : ∃ m ∈ Finset.Icc u v, p ^ 2 ∣ m)
    (hle : ∀ m ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) :
    LargestPrimeRepeated u v := by
  refine ⟨hu, huv, hv, ?_⟩
  have hP0 : ∏ m ∈ Finset.Icc u v, m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm => by have := (Finset.mem_Icc.1 hm).1; omega
  obtain ⟨m, hm, hpm⟩ := hsq
  have hmP : m ∣ ∏ m ∈ Finset.Icc u v, m := Finset.dvd_prod_of_mem _ hm
  have hpP : p ∣ ∏ m ∈ Finset.Icc u v, m :=
    (dvd_pow_self p two_ne_zero).trans (hpm.trans hmP)
  have hP1 : 1 < ∏ m ∈ Finset.Icc u v, m :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hpP)
  have hmax : Nat.maxPrimeFac (∏ m ∈ Finset.Icc u v, m) = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ p (Nat.pos_of_ne_zero hP0) hp hpP
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hP1
    obtain ⟨m', hm', hqm'⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 Nat.maxPrimeFac_dvd
    exact hle m' hm' _ hq hqm'
  rw [hmax]
  exact hpm.trans hmP

/-- Every member of `[4928180396, 4928180405]` is the product of a list of positive numbers
`≤ 70201` (the factorisations in the module docstring). -/
theorem exists_factor_list :
    ∀ m ∈ Finset.Icc 4928180396 4928180405,
      ∃ l : List ℕ, l.prod = m ∧ ∀ a ∈ l, 0 < a ∧ a ≤ 70201 := by
  intro m hm
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  interval_cases m
  · exact ⟨[2, 2, 181, 1409, 4831], by decide⟩
  · exact ⟨[3, 7, 3343, 70199], by decide⟩
  · exact ⟨[2, 359, 613, 11197], by decide⟩
  · exact ⟨[23, 23, 2153, 4327], by decide⟩
  · exact ⟨[2, 2, 2, 2, 3, 3, 3, 5, 5, 11, 13, 3191], by decide⟩
  · exact ⟨[70201, 70201], by decide⟩
  · exact ⟨[2, 41, 1193, 50377], by decide⟩
  · exact ⟨[3, 347, 353, 13411], by decide⟩
  · exact ⟨[2, 2, 7, 19, 2371, 3907], by decide⟩
  · exact ⟨[5, 17, 37, 277, 5657], by decide⟩

/-- `(4928180396, 4928180405)` satisfies `LargestPrimeRepeated`: the largest prime factor of
the product is `70201`, and `4928180401 = 70201²`. -/
theorem largestPrimeRepeated_4928180396 : LargestPrimeRepeated 4928180396 4928180405 := by
  refine largestPrimeRepeated_of_cert (p := 70201) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ⟨4928180401, by simp, by norm_num⟩ ?_
  intro m hm q hq hqm
  obtain ⟨l, hl, hlB⟩ := exists_factor_list m hm
  exact le_of_dvd_prod hq l hlB (hl ▸ hqm)

/-- FC `erdos_382.parts.ii` for `k ≤ 9`. -/
theorem erdos_382_parts_ii_le_9 :
    ∀ k : ℕ, k ≤ 9 → ∃ u v : ℕ, LargestPrimeRepeated u v ∧ k ≤ v - u :=
  fun _ hk => ⟨4928180396, 4928180405, largestPrimeRepeated_4928180396, by omega⟩

end ErdosSwarm.Erdos382Nine
