
import FormalConjectures.ErdosProblems.«458»

/-!
# Erdős Problem 458 for `k ≤ 166`

Erdős Problem 458 asks whether `lcm(1, …, p_{k+1} - 1) < p_k · lcm(1, …, p_k)` for every `k`,
where `p_k` is the `k`-th prime (`Nat.nth Prime k`, so `p_0 = 2`). This file proves it for
`k ≤ 166` (`erdos_458_le_166`), stated as the Formal Conjectures `erdos_458` with the extra
hypothesis `k ≤ 166`. These are exactly the pairs of consecutive primes `p < q` with `q < 1000`
(`p_167 = 997`).

Method:
* `lcm_upto n = lcmUp n`, where `lcmUp` is the obvious recursion (`lcm_upto_eq`).
* `ps` is the literal list of the primes below `1000`; `ps_eq` checks it against trial division
  (`isP`, with `isP_iff`) by `decide +kernel`.
* `pairs_ok` checks `lcmUp (q - 1) < p * lcmUp p` for every adjacent pair `(p, q)` of `ps` by
  `decide +kernel`.
* `adj_mem`: consecutive primes below `1000` are adjacent in `ps`.
* `Nat.nth Nat.Prime (k + 1) < 998` for `k ≤ 166` needs one evaluation, `count_998`, and
  `Nat.le_nth_of_lt_nth_succ` says no prime lies strictly between `p_k` and `p_{k+1}`.

No `native_decide`; the axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace ErdosSwarm.Erdos458Small

open Erdos458

/-- `lcmUp n = lcm(1, …, n)`, computed by recursion. -/
def lcmUp : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (n + 1) (lcmUp n)

theorem lcm_upto_eq (n : ℕ) : lcm_upto n = lcmUp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lcm_upto, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.lcm_insert, ← lcm_upto, ih]
    rfl

/-- Trial division. -/
def isP (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n - 2)).all fun d => n % d != 0

theorem isP_iff {n : ℕ} : isP n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn hdvd => h m (by omega) (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmod => h m hm.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def ps : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997]

theorem ps_eq : ps = (List.range 1000).filter isP := by decide +kernel

theorem ps_sorted : ps.Pairwise (· < ·) := by
  rw [ps_eq]; exact List.Pairwise.filter _ List.pairwise_lt_range

/-- The adjacent-pair check. -/
theorem pairs_ok : (ps.zip ps.tail).all (fun pq => lcmUp (pq.2 - 1) < pq.1 * lcmUp pq.1) = true := by
  decide +kernel

/-- Two members `p < q` of a strictly increasing list with no member strictly between them are
adjacent in it. -/
theorem adj_mem : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ {p q : ℕ}, p ∈ l → q ∈ l → p < q →
    (∀ r ∈ l, p < r → q ≤ r) → (p, q) ∈ l.zip l.tail
  | [], _, _, _, hp, _, _, _ => by simp at hp
  | a :: t, hs, p, q, hp, hq, hpq, hbet => by
    rw [List.pairwise_cons] at hs
    obtain ⟨ha, ht⟩ := hs
    rcases List.mem_cons.1 hp with rfl | hp'
    · have hq' : q ∈ t := by
        rcases List.mem_cons.1 hq with h | h
        · omega
        · exact h
      cases t with
      | nil => simp at hq'
      | cons b t' =>
        have hab : p < b := ha b (by simp)
        have hqb : q ≤ b := hbet b (by simp) hab
        have hqe : q = b := by
          rcases List.mem_cons.1 hq' with h | h
          · exact h
          · have := (List.pairwise_cons.1 ht).1 q h
            omega
        subst hqe
        simp
    · have hq' : q ∈ t := by
        rcases List.mem_cons.1 hq with h | h
        · subst h
          have := ha p hp'
          omega
        · exact h
      have ih := adj_mem t ht hp' hq' hpq (fun r hr => hbet r (List.mem_cons_of_mem _ hr))
      cases t with
      | nil => simp at hp'
      | cons b t' =>
        simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
        exact Or.inr ih

theorem count_prime_eq (n : ℕ) : Nat.count Nat.Prime n = Nat.count (fun m => isP m = true) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.count_succ, ih, isP_iff]

theorem count_998 : Nat.count Nat.Prime 998 = 168 := by
  rw [count_prime_eq]
  decide +kernel

theorem mem_ps {n : ℕ} (hn : n.Prime) (h : n < 1000) : n ∈ ps := by
  rw [ps_eq, List.mem_filter, List.mem_range]
  exact ⟨h, isP_iff.2 hn⟩

theorem prime_of_mem_ps {n : ℕ} (hn : n ∈ ps) : n.Prime := by
  rw [ps_eq, List.mem_filter] at hn
  exact isP_iff.1 hn.2

/-- Erdős #458 for consecutive primes `p < q` with `q < 1000`. -/
theorem lcm_lt_of_consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hbet : ∀ r, r.Prime → p < r → q ≤ r) (hq1000 : q < 1000) :
    lcmUp (q - 1) < p * lcmUp p := by
  have hadj := adj_mem ps ps_sorted (mem_ps hp (by omega)) (mem_ps hq hq1000) hpq
    (fun r hr hpr => hbet r (prime_of_mem_ps hr) hpr)
  have := List.all_eq_true.1 pairs_ok _ hadj
  simpa using this

/-- FC `erdos_458` for `k ≤ 166`, i.e. for every pair of consecutive primes below `1000`. -/
theorem erdos_458_le_166 :
    ∀ k : ℕ, k ≤ 166 → lcm_upto ((k + 1).nth Prime - 1)
     < k.nth Prime * lcm_upto (k.nth Prime) := by
  intro k hk
  have hP : (Prime : ℕ → Prop) = Nat.Prime := funext fun _ => propext Nat.prime_iff.symm
  rw [hP, lcm_upto_eq, lcm_upto_eq]
  have hq : Nat.nth Nat.Prime (k + 1) < 998 :=
    Nat.nth_lt_of_lt_count (by rw [count_998]; omega)
  have hpq : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  refine lcm_lt_of_consecutive (Nat.prime_nth_prime k) (Nat.prime_nth_prime (k + 1)) hpq
    (fun r hr hpr => ?_) (by omega)
  by_contra h
  push Not at h
  have := Nat.le_nth_of_lt_nth_succ h hr
  omega

end ErdosSwarm.Erdos458Small
