import ErdosSwarm

/-! The common-step and centered bounds, including very large moduli. -/

open ErdosSwarm.Erdos30 Finset

example {ι : Type*} [DecidableEq ι]
    {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (s : Finset ι)
    (f : ℕ → ι) (hf : ∀ x ∈ A, f x ∈ s) (c : ℕ → ℕ) {L d : ℕ}
    (hc : ∀ x ∈ A, c x ∈ Icc 1 L)
    (hstep : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x+d*c y = y+d*c x) :
    ∑ r ∈ s, ((A.filter (fun x => f x = r)).card : ℝ)^2 ≤
      L + 4/3 * Real.sqrt (2*A.card*L) + 2*A.card :=
  sum_sq_card_progressions_le hs s f hf c hc hstep

example {A : Finset ℕ} {N m : ℕ}
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ)) (hm : 0 < m) :
    let k : ℝ := A.card
    let L : ℝ := (N ⌈/⌉ m : ℕ)
    (∑ r ∈ range m, (((A.filter (fun x => x % m = r)).card : ℝ) - k/m)^2) +
      k^2/m ≤ L + 4/3 * Real.sqrt (2*k*L) + 2*k :=
  residue_variance_le hA hs hm

example {A : Finset ℕ} {N m : ℕ}
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ)) (hm : 0 < m) (hk : N ≤ A.card^2) :
    let k : ℝ := A.card
    let L : ℝ := (N ⌈/⌉ m : ℕ)
    ∑ r ∈ range m, (((A.filter (fun x => x % m = r)).card : ℝ) - k/m)^2 <
      1 + 4/3 * Real.sqrt (2*k*L) + 2*k :=
  residue_variance_lt_of_dense hA hs hm hk

example {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ)) :
    (A.card : ℝ)^2 ≤ N + 4/3 * Real.sqrt (2*A.card*N) + 2*A.card := by
  have he : A.filter (fun x => x % 1 = 0) = A := filter_true_of_mem fun x _ => Nat.mod_one x
  simpa [he, Nat.ceilDiv_eq_add_pred_div] using residue_variance_le hA hs (m := 1) (by decide)

private theorem testSidon : IsSidon (({1,2,4} : Finset ℕ) : Set ℕ) := by
  simp only [IsSidon, mem_coe, mem_insert, mem_singleton]
  intros
  omega

example : (1 : ℝ)/2 + 3^2/2 ≤ 2 + 4/3 * Real.sqrt 12 + 2*3 := by
  have h := residue_variance_le (N := 4) (m := 2) (by decide) testSidon (by decide)
  norm_num [sum_range_succ, filter_insert, filter_singleton, Nat.ceilDiv_eq_add_pred_div] at h ⊢
  exact h

example : (6 : ℝ)/5 < 1 + 4/3 * Real.sqrt 6 + 2*3 := by
  have h := residue_variance_lt_of_dense (N := 4) (m := 5) (by decide) testSidon
    (by decide) (by decide)
  norm_num [sum_range_succ, filter_insert, filter_singleton, Nat.ceilDiv_eq_add_pred_div] at h ⊢
  exact h

#print axioms sum_sq_card_progressions_le
#print axioms residue_variance_le
#print axioms residue_variance_lt_of_dense
