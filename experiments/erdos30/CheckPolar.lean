import ErdosSwarm

/-!
# Tests of the Polar identities for Erdős #30
-/

open Finset ErdosSwarm.Erdos30.Polar

example {n : ℕ} {v : ℕ → ℕ → ℝ} {q : ℕ → ℝ} (h : Table n v q) (r t : ℕ) :
    n*(n+1:ℝ)*(∑ j ∈ range r, q j*q (j+t)) +
      (∑ i ∈ range n, (v r i-v 0 i)*(v (r+t) i-v 0 i)) = n*(n+1:ℝ)*r :=
  lag h r t

#print axioms ErdosSwarm.Erdos30.Polar.lag

example {n : ℕ} {v : ℕ → ℕ → ℝ} {q : ℕ → ℝ} (h : Table n v q) (d : ℕ) (hd : d ≤ n) :
    ∑ i ∈ range d, ((n:ℝ)-d+i+1)*q i = d*(d+1:ℝ)/2 :=
  before_start h d hd

#print axioms ErdosSwarm.Erdos30.Polar.before_start

noncomputable section

private def state (n : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i < n then 2*(i:ℝ)+1-n else 0
  | j+1, i => if i < n then state n j (i+1) + state n j 0/n else 0

private def out (n j : ℕ) : ℝ := 1 + state n j 0/n

private theorem table {n : ℕ} (hn : 0 < n) : Table n (state n) (out n) := by
  refine ⟨hn,fun i hi => ?_,fun j => ?_,fun j => ?_,fun j i hi => ?_⟩
  · rw [state,if_pos hi]
  · cases j <;> simp [state]
  · unfold out
    field_simp
    ring
  · simp [state,hi,out]

example (n : ℕ) (hn : 0 < n) (r : ℕ) :
    n*(n+1:ℝ)*(∑ j ∈ range r, out n j ^ 2) +
      (∑ i ∈ range n, (state n r i-state n 0 i)^2) = n*(n+1:ℝ)*r := by
  simpa only [Nat.add_zero,pow_two] using lag (table hn) r 0

example (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ range n, ((i:ℝ)+1)*out n i = n*(n+1:ℝ)/2 := by
  simpa using before_start (table hn) n le_rfl

example : ∑ i ∈ range 0, ((1:ℝ)-0+i+1)*out 1 i = 0 := by
  have _h := before_start (table (n := 1) (by decide)) 0 (by decide)
  simp

example (r t : ℕ) : ∑ j ∈ range r, out 1 j*out 1 (j+t) = (r:ℝ) := by
  have hh (j) : state 1 j 0 = 0 := by
    induction j with
    | zero => norm_num [state]
    | succ j ih => simp [state, (table (n := 1) (by decide)).last j,ih]
  have h := lag (table (n := 1) (by decide)) r t
  simp [hh] at h
  linarith

end
