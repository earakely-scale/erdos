import ErdosSwarm
/-! Root import tests for the finite smoothing bound. -/
open ErdosSwarm.Erdos30 Finset

example  {ι : Type*} {s : Finset ι} {a : ι → ℝ} {P W : ι → ℕ → ℝ}
    {m b H n : ℕ} (hn : 0 < n) (ha : ∀ r ∈ s, 0 ≤ a r) (ha1 : ∑ r ∈ s, a r = 1)
    (hp : ∀ r ∈ s, ∀ i < m, 0 ≤ P r i) (hm : ∀ r ∈ s, ∑ i ∈ range m, P r i = 1)
    (hw : ∀ r ∈ s, ∀ i ≥ b, W r i = 1)
    (hc : ∀ q, 1 ≤ ∑ r ∈ s, a r * ∑ i ∈ range m, P r i * W r (q+i))
    {f g : ℕ → ℝ} {v : ℝ} (hf : ∀ i ≥ H, f i = 0)
    (hf2 : ∑ i ∈ range H, f i ^ 2 ≤ H) (hg : ∀ i ≥ H, g i = 0)
    (hv : ∀ i < m, g i = v - i)
    (hr : ∀ i, 2*g i = ((n : ℝ)+1)*f i + (∑ j ∈ range n, 2*g (i+1+j))/n)
    (d : ℝ) :
    let M := ∑ r ∈ s, a r * ∑ i ∈ range m, (i : ℝ) * P r i
    let c := ∑ r ∈ s, a r * ∑ i ∈ range m, P r i ^ 2
    let D := ∑ r ∈ s, a r * ∑ i ∈ range b, W r i ^ 2
    let Z := ∑ r ∈ s, a r * ∑ i ∈ range H, W r i * f i
    (4*(n : ℝ)+2)/3 + 4*d*(v-M-Z) - 2*d^2*H ≤
      1 + 2*M + 2*(D-b) + (n : ℝ)*(n+1)/2*c :=
  renewal_test_le hn ha ha1 hp hm hw hc hf hf2 hg hv hr d

#print axioms renewal_test_le


private def impulse (i : ℕ) : ℝ := if i = 0 then 1 else 0

example : (2 : ℝ) - 2 ≤ 2 := by
  have hr (i : ℕ) : 2*impulse i = ((↑(1 : ℕ) : ℝ)+1)*impulse i +
      (∑ j ∈ range 1, 2*impulse (i+1+j))/(↑(1 : ℕ) : ℝ) := by
    norm_num [impulse]
  have h := renewal_test_le (m := 1) (b := 0) (H := 1) (n := 1) (v := 1)
    (s := {()}) (a := fun _ => 1) (P := fun _ _ => 1) (W := fun _ _ => 1)
    (f := impulse) (g := impulse) (by decide) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by intro i hi; simp [impulse, show i ≠ 0 by omega])
    (by simp [impulse]) (by intro i hi; simp [impulse, show i ≠ 0 by omega])
    (by intro i hi; simp [impulse, show i = 0 by omega]) hr (-1)
  simp only [sum_singleton, sum_range_one, sum_range_zero, impulse, if_true,
    Nat.cast_one, Nat.cast_zero] at h
  linarith only [h]
