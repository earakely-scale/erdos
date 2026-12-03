import ErdosSwarm.Erdos30FactorialRows
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases

/-!
# Finite bounds for the factorial weights at period 27720

At step `k+1`, the quotient by `d` increases exactly when `d ∣ k+1`.
All denominators divide 27720, so the change in each weight depends only on
`gcd (k+1) 27720`. The table therefore needs just one pair of changes for each of the 96 divisors.
-/

namespace ErdosSwarm.Erdos30.FactorialInterval

open Finset

private def jump (c : ℕ → ℤ) (g : ℕ) : ℤ :=
  ∑ d ∈ (27720 : ℕ).divisors, if d ∣ g then c d else 0

private theorem weight_succ (c : ℕ → ℤ) (k : ℕ) :
    factorialWeight 27720 c (k + 1) =
      factorialWeight 27720 c k + jump c ((k + 1).gcd 27720) := by
  unfold factorialWeight jump
  rw [← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  by_cases h : d ∣ k + 1
  · simp [Nat.succ_div_of_dvd h, Nat.dvd_gcd h (Nat.dvd_of_mem_divisors hd), mul_add]
  · have h' : ¬ d ∣ (k + 1).gcd 27720 := fun hh => h (Nat.dvd_gcd_iff.mp hh).1
    simp [Nat.succ_div_of_not_dvd h, h']

/-- Tabulate changes once. The equality with both divisor sums is checked below. -/
private def jumps : List (ℕ × ℤ × ℤ) :=
  eval% rows.map fun r => (r.1, jump lowerRow r.1, jump upperRow r.1)

private def jumpAt (g : ℕ) : ℤ × ℤ := (jumps.lookup g).getD (0, 0)

private theorem jumpAt_correct : ∀ g ∈ (27720 : ℕ).divisors,
    jumpAt g = (jump lowerRow g, jump upperRow g) := by
  simp only [jump, divisors_eq_keys]
  decide +kernel

private abbrev Valid (k : ℕ) (a b : ℤ) :=
  a ≤ 15 ∧ 0 ≤ b ∧ (1 ≤ k → k < 90 → 58 ≤ b)

/-- Check consecutive residues, starting with the two weights at `k`. -/
private def scan : ℕ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _ => true
  | n + 1, k, a, b =>
    decide (Valid k a b) &&
      let step := jumpAt ((k + 1).gcd 27720)
      scan n (k + 1) (a + step.1) (b + step.2)

private theorem scan_sound (n k : ℕ)
    (h : scan n k (factorialWeight 27720 lowerRow k) (factorialWeight 27720 upperRow k) = true)
    (t : ℕ) (hkt : k ≤ t) (ht : t < k + n) :
    Valid t (factorialWeight 27720 lowerRow t) (factorialWeight 27720 upperRow t) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hfirst, htail⟩
    by_cases heq : t = k
    · exact heq ▸ hfirst
    · have hmem : (k + 1).gcd 27720 ∈ (27720 : ℕ).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩
      rw [jumpAt_correct _ hmem] at htail
      apply ih (k + 1) _ (by omega) (by omega)
      simpa only [weight_succ, Prod.fst, Prod.snd] using htail

private def checkBlock (q : ℕ) : Bool :=
  scan 140 (q * 140) (factorialWeight 27720 lowerRow (q * 140))
    (factorialWeight 27720 upperRow (q * 140))

/- The 198 blocks cover the full period. Checking 18 blocks at a time limits the
memory used by each kernel reduction. Each starts from the original divisor sums. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem blocks_checked (group : Fin 11) :
    ∀ i : Fin 18, checkBlock (group.val * 18 + i.val) = true := by
  simp only [checkBlock, factorialWeight, divisors_eq_keys]
  fin_cases group <;> decide +kernel

private theorem residue_bounds (k : ℕ) (hk : k < 27720) :
    Valid k (factorialWeight 27720 lowerRow k) (factorialWeight 27720 upperRow k) := by
  let q := k / 140
  let group : Fin 11 := ⟨q / 18, by dsimp [q]; omega⟩
  let i : Fin 18 := ⟨q % 18, Nat.mod_lt _ (by decide)⟩
  have hq : group.val * 18 + i.val = q := Nat.div_add_mod' q 18
  have h := blocks_checked group i
  rw [hq] at h
  exact scan_sound 140 (q * 140) h k (Nat.div_mul_le_self k 140) (by dsimp [q]; omega)

/-- Row A has weight at most 15 on a full period. -/
theorem lowerRow_weight_le (k : ℕ) (hk : k < 27720) :
    factorialWeight 27720 lowerRow k ≤ 15 :=
  (residue_bounds k hk).1

/-- Row B has nonnegative weight on a full period. -/
theorem upperRow_weight_nonneg (k : ℕ) (hk : k < 27720) :
    0 ≤ factorialWeight 27720 upperRow k :=
  (residue_bounds k hk).2.1

/-- Row B has weight at least 58 at each of the positive residues below 90. -/
theorem upperRow_weight_ge (k : ℕ) (hk : 1 ≤ k) (hlt : k < 90) :
    58 ≤ factorialWeight 27720 upperRow k :=
  (residue_bounds k (hlt.trans (by decide))).2.2 hk hlt

end ErdosSwarm.Erdos30.FactorialInterval
