import FormalConjectures.ErdosProblems.«18»

/-!
# Erdős #18: `h(n!) < n`

Erdős proved that every `m ≤ n!` is a sum of fewer than `n` distinct divisors of `n!`.
Write `m = (n + 1) q + r` with `r < n + 1` and `q ≤ n!`. A representation of `q` by
divisors `d` of `n!` gives divisors `d (n + 1)` of `(n + 1)!`, each at least `n + 1`.
The remainder `r` is a divisor of `(n + 1)!` smaller than all of them, so each step
adds at most one divisor. Starting from `2! = 2`, this gives `h(n!) ≤ n - 1` for
every `n ≥ 2`. The bound fails at `n = 1`, where `h(1!) = 1`.
-/

namespace ErdosSwarm.Erdos18

open Finset

/-- For `n ≥ 2`, every `m ≤ n!` is a sum of at most `n - 1` distinct divisors of `n!`. -/
theorem exists_divisors_sum_factorial {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m ≤ n.factorial) :
    ∃ B : Finset ℕ, B ⊆ n.factorial.divisors ∧ B.card ≤ n - 1 ∧ ∑ i ∈ B, i = m := by
  induction n, hn using Nat.le_induction generalizing m with
  | base =>
    rw [show Nat.factorial 2 = 2 from rfl] at hm
    interval_cases m
    · exact ⟨∅, by simp, by simp, by simp⟩
    · exact ⟨{1}, by decide, by simp, by simp⟩
    · exact ⟨{2}, by decide, by simp, by simp⟩
  | succ n hn ih =>
    set q := m / (n + 1)
    set r := m % (n + 1)
    have h_div : m = (n + 1) * q + r := (Nat.div_add_mod m (n + 1)).symm
    have h_r_lt : r < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
    have hq : q ≤ n.factorial := by
      apply Nat.div_le_of_le_mul
      rw [Nat.factorial_succ] at hm
      exact hm
    obtain ⟨B, hB_sub, hB_card, hB_sum⟩ := ih hq
    have hpos : ∀ d ∈ B, 0 < d := fun d hd =>
      Nat.pos_of_mem_divisors (hB_sub hd)
    have hdvd : ∀ d ∈ B, d * (n + 1) ∈ (n + 1).factorial.divisors := fun d hd => by
      refine Nat.mem_divisors.mpr ⟨?_, Nat.factorial_ne_zero _⟩
      rw [mul_comm, Nat.factorial_succ]
      exact mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors (hB_sub hd))
    have hinj : Function.Injective (· * (n + 1)) := fun a b h =>
      Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h
    have hsum : ∑ i ∈ B.image (· * (n + 1)), i = (n + 1) * q := by
      rw [sum_image (fun a _ b _ h => hinj h), ← sum_mul, hB_sum, mul_comm]
    have hcard : (B.image (· * (n + 1))).card = B.card := card_image_of_injective _ hinj
    have himage : B.image (· * (n + 1)) ⊆ (n + 1).factorial.divisors := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      exact hdvd d hd
    by_cases hr : r = 0
    · refine ⟨B.image (· * (n + 1)), himage, by omega, by omega⟩
    · have hr_not : r ∉ B.image (· * (n + 1)) := by
        intro h
        obtain ⟨d, hd, hdr⟩ := mem_image.mp h
        have := hpos d hd
        have : n + 1 ≤ d * (n + 1) := Nat.le_mul_of_pos_left _ this
        omega
      have hr_mem : r ∈ (n + 1).factorial.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_factorial (by omega) h_r_lt.le, Nat.factorial_ne_zero _⟩
      refine ⟨insert r (B.image (· * (n + 1))), insert_subset hr_mem himage, ?_, ?_⟩
      · rw [card_insert_of_notMem hr_not, hcard]
        omega
      · rw [sum_insert hr_not, hsum]
        omega

/-- Erdős: `h(n!) ≤ n - 1` for every `n ≥ 2`. -/
theorem practicalH_factorial_le {n : ℕ} (hn : 2 ≤ n) :
    Erdos18.practicalH n.factorial ≤ n - 1 := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨B, hB_sub, hB_card, hB_sum⟩ :=
    exists_divisors_sum_factorial hn (mem_Icc.mp hm).2
  refine le_trans (Nat.sInf_le ?_) hB_card
  exact ⟨B, hB_sub, rfl, B, subset_rfl, hB_sum.symm⟩

/-- Erdős: `h(n!) < n` for every `n ≥ 2`. -/
theorem practicalH_factorial_lt {n : ℕ} (hn : 2 ≤ n) :
    Erdos18.practicalH n.factorial < n := by
  have := practicalH_factorial_le hn
  omega

/-- FC `erdos_18_upper_bound`: `h(n!) < n` for all large `n`. -/
theorem erdos_18_upper_bound : type_of% @_root_.Erdos18.erdos_18_upper_bound := by
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact practicalH_factorial_lt hn

end ErdosSwarm.Erdos18
