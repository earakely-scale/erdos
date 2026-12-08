import ErdosSwarm

/-! # Integer and logarithmic prime-free intervals in a finite block of prime gaps -/

open Finset Real
open scoped Classical

namespace ErdosSwarm.Erdos5

example {M N : ℕ} (hMN : M ≤ N) (H : ℕ) :
    ((Ico (Nat.nth Nat.Prime M) (Nat.nth Nat.Prime N)).filter
      (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q)).card =
      ∑ n ∈ Ico M N, (primeGap n - H) :=
  card_primeFreeStarts_fixed hMN H

example {M N : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ∑ n ∈ Ico M N, max ((primeGap n : ℝ) - c * log (Nat.nth Nat.Prime (n + 1))) 0 ≤
      (((Ico (Nat.nth Nat.Prime M) (Nat.nth Nat.Prime N)).filter
        (fun x => ∀ q : ℕ, q.Prime → x < q → (x : ℝ) + c * log x < q)).card : ℝ) :=
  sum_gap_excess_le_card_primeFreeStarts hc

example (M H : ℕ) :
    ((Ico (Nat.nth Nat.Prime M) (Nat.nth Nat.Prime M)).filter
      (fun x => ∀ q : ℕ, q.Prime → x < q → x + H < q)).card = 0 := by
  simpa only [Ico_self, sum_empty] using card_primeFreeStarts_fixed (M := M) le_rfl H

example {M N : ℕ} (hMN : M ≤ N) :
    (Ico (Nat.nth Nat.Prime M) (Nat.nth Nat.Prime N)).card = ∑ n ∈ Ico M N, primeGap n := by
  simpa using card_primeFreeStarts_fixed hMN 0

-- The three successive gaps have lengths 2, 2 and 4.
example : ((Ico 3 11).filter (fun x => ∀ q : ℕ, q.Prime → x < q → x + 2 < q)).card = 2 := by
  have h := card_primeFreeStarts_fixed (M := 1) (N := 4) (by decide) 2
  rw [show Ico 1 4 = {1, 2, 3} by decide] at h
  simpa [primeGap_one, primeGap_two, primeGap_three] using h

-- Starting at the prime 7 is allowed. Starting at 9 would include the prime 11.
example : (Ico 3 11).filter (fun x => ∀ q : ℕ, q.Prime → x < q → x + 2 < q) = {7, 8} := by
  ext x
  simp only [mem_filter, mem_Ico, mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, h⟩
    have h5 := h 5 (by decide)
    have h7 := h 7 (by decide)
    have h11 := h 11 (by decide)
    omega
  · rintro (rfl | rfl)
    all_goals
      refine ⟨⟨by decide, by decide⟩, fun q hq hlt => ?_⟩
      by_contra! hsmall
      interval_cases q <;> norm_num at hq

-- From 2, a real horizon of one half stops before 3. A horizon of one reaches 3.
example : 2 ∈ primeFreeStarts ((1 / 2) / log 2) ∧ 2 ∉ primeFreeStarts (1 / log 2) := by
  have hlog : log (2 : ℝ) ≠ 0 := (log_pos (by norm_num)).ne'
  constructor
  · intro q _ hq
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
    change 2 + ((1 / 2) / log 2) * log 2 < (q : ℝ)
    rw [div_mul_cancel₀ _ hlog]
    linarith
  · intro h
    have hend := h 3 (by decide) (by decide)
    change 2 + (1 / log 2) * log 2 < (3 : ℝ) at hend
    rw [div_mul_cancel₀ _ hlog] at hend
    norm_num at hend

end ErdosSwarm.Erdos5

#print axioms ErdosSwarm.Erdos5.card_primeFreeStarts_fixed
#print axioms ErdosSwarm.Erdos5.sum_gap_excess_le_card_primeFreeStarts
