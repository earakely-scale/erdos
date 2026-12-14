import FormalConjectures.ErdosProblems.«398»

/-!
# Erdős Problem 398 (Brocard's problem) for `n ≤ 2000`

FC's `Erdos398.erdos_398` (`research open`) asks whether `n! + 1 = m²` has solutions other than
`n = 4, 5, 7`. This file proves that it has none with `n ≤ 2000`. This is a bounded partial
result, so it has no Results entry.

* `not_sq_of_cert`: if `q > 2` is prime and `(n! mod q + 1)^((q-1)/2) ≡ -1 (mod q)`, then
  `n! + 1` is not a square. Its square root `m` would have `m^(q-1) ≡ 1` (Fermat), or `m ≡ 0`.
* `qs`: 10 primes between 2003 and 2083, a greedy cover found by
  `experiments/erdos398/small/gen.py`. For every `n ≤ 2000` other than `4, 5, 7`, one of them
  certifies `n! + 1` as a non-residue.
* `run`: one kernel computation over `n = 0, …, 2000`, carrying the residues `n! mod q`.
  `run_spec` proves it correct, and `run_ok` is the single `decide +kernel`.
* `sq_iff_of_le`, `erdos_398_inter`: the result.
-/

namespace ErdosSwarm.Erdos398Small

open Nat

/-- If `q > 2` is prime and `(n! mod q + 1)^((q-1)/2) ≡ -1 (mod q)`, then `n! + 1` is not a
square: it is a quadratic non-residue mod `q` (Euler's criterion, via Fermat). -/
theorem not_sq_of_cert {q : ℕ} (hq : q.Prime) (h2 : 2 < q) (n : ℕ)
    (h : (n ! % q + 1) ^ ((q - 1) / 2) % q = q - 1) : ¬ ∃ m, n ! + 1 = m ^ 2 := by
  rintro ⟨m, hm⟩
  have := Fact.mk hq
  have hcast : ((((n ! % q + 1) ^ ((q - 1) / 2) % q : ℕ)) : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
    rw [h]
  have hq1 : 1 ≤ q := by omega
  simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_sub hq1,
    ZMod.natCast_self, zero_sub] at hcast
  have hfac : ((n ! : ℕ) : ZMod q) + 1 = (m : ZMod q) ^ 2 := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod q)) hm
  rw [hfac, ← pow_mul] at hcast
  have hodd : 2 * ((q - 1) / 2) = q - 1 := by
    have := hq.eq_one_or_self_of_dvd 2
    rcases hq.eq_two_or_odd with h | h
    · omega
    · omega
  rw [hodd] at hcast
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h'
    have : ((2 : ℕ) : ZMod q) = 0 := by
      have : (2 : ZMod q) = 0 := by linear_combination -h'
      exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  by_cases hm0 : (m : ZMod q) = 0
  · rw [hm0, zero_pow (by omega)] at hcast
    exact (neg_ne_zero.mpr one_ne_zero) hcast.symm
  · rw [ZMod.pow_card_sub_one_eq_one hm0] at hcast
    exact hne hcast.symm

/-- The 10 certificate primes, from 2003 to 2083 (a greedy cover found by
`experiments/erdos398/small/gen.py`). -/
def qs : List ℕ :=
  [2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2083]

theorem qs_prime : ∀ q ∈ qs, q.Prime ∧ 2 < q := by
  simp only [qs, List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    exact ⟨by norm_num, by norm_num⟩

/-- The certificate test: `(r + 1) ^ ((q - 1) / 2) ≡ -1 (mod q)`, for `r = n! mod q`. -/
def good (q r : ℕ) : Bool := (r + 1) ^ ((q - 1) / 2) % q == q - 1

/-- `run c k rs` checks `n = k, …, k + c - 1`, where `rs` lists the pairs `(q, k! mod q)`. -/
def run : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _ => true
  | c + 1, k, rs =>
    (k == 4 || k == 5 || k == 7 || rs.any (fun p => good p.1 p.2)) &&
      run c (k + 1) (rs.map (fun p => (p.1, p.2 * (k + 1) % p.1)))

theorem run_spec (c k : ℕ) (h : run c k (qs.map (fun q => (q, k ! % q))) = true) (n : ℕ)
    (hk : k ≤ n) (hn : n < k + c) (h4 : n ≠ 4) (h5 : n ≠ 5) (h7 : n ≠ 7) :
    ∃ q ∈ qs, good q (n ! % q) = true := by
  induction c generalizing k with
  | zero => omega
  | succ c ih =>
    simp only [run, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp only [Bool.or_eq_true, beq_iff_eq, h4, h5, h7, false_or, List.any_map,
        List.any_eq_true, Function.comp_apply] at h1
      exact h1
    · have hmap : (qs.map (fun q => (q, k ! % q))).map (fun p => (p.1, p.2 * (k + 1) % p.1)) =
          qs.map (fun q => (q, (k + 1)! % q)) := by
        rw [List.map_map]
        congr 1
        funext q
        simp [Nat.factorial_succ, Nat.mul_mod, Nat.mul_comm]
      rw [hmap] at h2
      exact ih (k + 1) h2 (by omega) (by omega)

theorem run_ok : run 2001 0 (qs.map (fun q => (q, 0 ! % q))) = true := by
  decide +kernel

/-- **Brocard's equation for `n ≤ 2000`.** `n! + 1` is a square only for `n = 4, 5, 7`. -/
theorem sq_iff_of_le (n : ℕ) (hN : n ≤ 2000) :
    (∃ m, n ! + 1 = m ^ 2) ↔ n = 4 ∨ n = 5 ∨ n = 7 := by
  constructor
  · intro hm
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨q, hq, hg⟩ := run_spec 2001 0 run_ok n (Nat.zero_le n) (by omega)
      hne.1 hne.2.1 hne.2.2
    obtain ⟨hqp, hq2⟩ := qs_prime q hq
    simp only [good, beq_iff_eq] at hg
    exact not_sq_of_cert hqp hq2 n hg hm
  · rintro (rfl | rfl | rfl)
    · exact ⟨5, by decide⟩
    · exact ⟨11, by decide⟩
    · exact ⟨71, by decide⟩

/-- FC's set, cut at `2000`: `{n | ∃ m, n ! + 1 = m ^ 2} ∩ [0, 2000] = {4, 5, 7}`. -/
theorem erdos_398_inter : {n | ∃ m, n ! + 1 = m ^ 2} ∩ Set.Iic 2000 = {4, 5, 7} := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hn⟩
    exact (sq_iff_of_le n hn).1 h
  · intro h
    exact ⟨(sq_iff_of_le n (by omega)).2 h, by omega⟩

end ErdosSwarm.Erdos398Small
