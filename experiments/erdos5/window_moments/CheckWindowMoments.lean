import ErdosSwarm

/-! Root-import checks for the prime counts in half-open sliding windows. -/

open Finset ErdosSwarm.Erdos5

example (x H : ℕ) : primesInWindow x H = ((Ioc x (x + H)).filter Nat.Prime).card := rfl

example (X H : ℕ) :
    ∑ x ∈ range X, primesInWindow x H = ∑ i ∈ range H, primesInWindow i X :=
  sum_primesInWindow_comm X H

example (X H : ℕ) :
    H * (Nat.primeCounting X - Nat.primeCounting H) ≤ ∑ x ∈ range X, primesInWindow x H :=
  mul_primeCounting_sub_le_sum_primesInWindow X H

example (X H : ℕ) :
    ∑ x ∈ range X, primesInWindow x H ≤ H * Nat.primeCounting (X + H) :=
  sum_primesInWindow_le_mul_primeCounting X H

example (X H : ℕ) :
    ∑ x ∈ range X, (primesInWindow x H).choose 2 ≤
      ∑ h ∈ Ioc 0 H, (H - h) * primePairCount (X + H) h :=
  sum_choose_two_primesInWindow_le X H

example (X H : ℕ) :
    ((range X).filter fun x => 2 ≤ primesInWindow x H).card ≤
      ∑ h ∈ Ioc 0 H, (H - h) * primePairCount (X + H) h :=
  card_two_le_primesInWindow_le X H

example (x : ℕ) : primesInWindow x 0 = 0 := by simp [primesInWindow]
example (H : ℕ) : (∑ x ∈ range 0, (primesInWindow x H).choose 2) = 0 := by simp

-- The starts at 2 exclude the prime 2. Extending the right endpoint from 4 to 5 adds 5.
example : primesInWindow 2 2 = 1 ∧ primesInWindow 2 3 = 2 := by decide

-- Five of the eight starts contain a pair. The three primes in (1,5] contribute three pairs.
example : (∑ x ∈ range 8, primesInWindow x 4) = 14 ∧
    (∑ x ∈ range 8, (primesInWindow x 4).choose 2) = 7 ∧
    ((range 8).filter fun x => 2 ≤ primesInWindow x 4).card = 5 ∧
    (∑ h ∈ Ioc 0 4, (4 - h) * primePairCount 12 h) = 10 := by decide

-- For length two, (1,3] gives equality in the shifted-pair bound.
example : (∑ x ∈ range 8, (primesInWindow x 2).choose 2) = 1 ∧
    (∑ h ∈ Ioc 0 2, (2 - h) * primePairCount 10 h) = 1 := by decide

#print axioms ErdosSwarm.Erdos5.primesInWindow_eq_sub
#print axioms ErdosSwarm.Erdos5.sum_primesInWindow_comm
#print axioms ErdosSwarm.Erdos5.mul_primeCounting_sub_le_sum_primesInWindow
#print axioms ErdosSwarm.Erdos5.sum_primesInWindow_le_mul_primeCounting
#print axioms ErdosSwarm.Erdos5.sum_choose_two_primesInWindow_le
#print axioms ErdosSwarm.Erdos5.card_two_le_primesInWindow_le
