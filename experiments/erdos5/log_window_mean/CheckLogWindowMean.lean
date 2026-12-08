import ErdosSwarm

/-! Checks for the first moment of prime counts in logarithmic windows. -/

open Filter Finset Real
open ErdosSwarm.Erdos5
open scoped Topology

example {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun X : ℕ => ((∑ x ∈ range X,
      ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card : ℕ) -
        c * log X * (Nat.primeCounting X : ℝ)) / X) atTop (𝓝 0) :=
  tendsto_logWindowPrimeSum_sub hc

example {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun X : ℕ => (↑(∑ x ∈ range X,
      ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card) : ℝ) /
        ((Nat.primeCounting X : ℝ) * log X)) atTop (𝓝 c) :=
  tendsto_logWindowPrimeSum_div hc

example (X : ℕ) : logWindowPrimeSum 0 X = 0 := by
  simp [logWindowPrimeSum, primesInWindow]

example : Tendsto (fun X : ℕ => (logWindowPrimeSum (3 / 2) X : ℝ) /
    ((Nat.primeCounting X : ℝ) * log X)) atTop (𝓝 (3 / 2)) :=
  tendsto_logWindowPrimeSum_div (by norm_num)

-- At starts 0 and 1 the windows are empty. The window at 2 contains exactly the prime 3.
example : logWindowPrimeSum (1 / log 2) 3 = 1 := by
  have h : log 2 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  norm_num [logWindowPrimeSum, sum_range_succ, h, div_mul_cancel₀]
  decide

example {c : ℝ} (hc : 0 ≤ c)
    (hπ : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * log X / X) atTop (𝓝 1)) :
    Tendsto (fun X : ℕ => (↑(∑ x ∈ range X,
      ((Ioc x (x + ⌊c * log x⌋₊)).filter Nat.Prime).card) : ℝ) / X) atTop (𝓝 c) := by
  change Tendsto (fun X : ℕ => (logWindowPrimeSum c X : ℝ) / X) atTop (𝓝 c)
  have h := (tendsto_logWindowPrimeSum_sub hc).add (hπ.const_mul c)
  rw [mul_one, zero_add] at h
  apply h.congr
  intro X
  ring

#print axioms ErdosSwarm.Erdos5.tendsto_logWindowPrimeSum_sub
#print axioms ErdosSwarm.Erdos5.tendsto_logWindowPrimeSum_div
