import ErdosSwarm.Erdos30RowBound

/-!
# Finite residue-class variance for integer Sidon sets

Compare Kolountzakis, arXiv:math/9808061, on equidistribution for dense
Sidon sets. We give a finite inequality by applying the ramp estimate to
the progressions forming the residue classes. There is no restriction on
the density of the set or the growth of the modulus.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The positions c within each color class come from an arithmetic
progression. Only the common step d and the length bound L matter.
The progressions themselves may overlap. -/
theorem sum_sq_card_progressions_le {ι : Type*} [DecidableEq ι]
    {A : Finset ℕ} (hs : IsSidon (A : Set ℕ)) (s : Finset ι)
    (f : ℕ → ι) (hf : ∀ x ∈ A, f x ∈ s) (c : ℕ → ℕ) {L d : ℕ}
    (hc : ∀ x ∈ A, c x ∈ Icc 1 L)
    (hstep : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x+d*c y = y+d*c x) :
    ∑ r ∈ s, ((A.filter (fun x => f x = r)).card : ℝ)^2 ≤
      L + 4/3 * Real.sqrt (2*A.card*L) + 2*A.card := by
  let B (r : ι) := A.filter (fun x => f x = r)
  let R (r : ι) := (B r).image c
  have step {r x y} (hx : x ∈ B r) (hy : y ∈ B r) : x+d*c y = y+d*c x :=
    hstep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  have eq {r t x y u v} (hx : x ∈ B r) (hy : y ∈ B r) (hu : u ∈ B t) (hv : v ∈ B t)
      (he : c x + c v = c y + c u) : (x = y ∧ v = u) ∨ (x = u ∧ v = y) := by
    apply hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 v (mem_filter.mp hv).1
      u (mem_filter.mp hu).1
    have hm := congrArg (d * ·) he
    rw [mul_add, mul_add] at hm
    have hxy := step hx hy
    have huv := step hu hv
    omega
  have hR (r) (_ : r ∈ s) : R r ⊆ Icc 1 L := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact hc x (mem_filter.mp hx).1
  have hS (r) (_ : r ∈ s) : IsSidon (R r : Set ℕ) := by
    intro a ha b hb e he g hg h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hg
    rcases eq hx hy hu hv h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
  have sep : ∀ r ∈ s, ∀ t ∈ s, ∀ a ∈ R r, ∀ b ∈ R r, ∀ i ∈ R t, ∀ j ∈ R t,
      a ≠ b → a+j = b+i → r = t := by
    intro r _ t _ a ha b hb i hi j hj hn h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rcases eq hx hy hu hv h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (hn rfl).elim
    · exact (mem_filter.mp hx).2.symm.trans (mem_filter.mp hu).2
  have card (r : ι) : (R r).card = (B r).card := by
    apply card_image_iff.mpr
    intro x hx y hy he
    have h := step hx hy
    rw [he] at h
    exact Nat.add_right_cancel h
  have total : ∑ r ∈ s, ((B r).card : ℝ) = A.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (t := s) (f := f)
      (fun x hx => hf x hx)).symm
  simpa only [card, total] using sum_sq_card_rows_le s R hR hS sep

/-- The sum of squared deviations plus the contribution of the mean.
In particular for k² ≥ N the variance sum is at most
1 + (4/3)√(2k⌈N/m⌉) + 2k. -/
theorem residue_variance_le {A : Finset ℕ} {N m : ℕ}
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ)) (hm : 0 < m) :
    let k : ℝ := A.card
    let L : ℝ := (N ⌈/⌉ m : ℕ)
    (∑ r ∈ range m, (((A.filter (fun x => x % m = r)).card : ℝ) - k/m)^2) +
      k^2/m ≤ L + 4/3 * Real.sqrt (2*k*L) + 2*k := by
  intro k L
  let c (x : ℕ) := (x-1)/m + 1
  have hf (x) (_ : x ∈ A) : x % m ∈ range m := mem_range.mpr (Nat.mod_lt x hm)
  have hc (x) (hx : x ∈ A) : c x ∈ Icc 1 (N ⌈/⌉ m) := by
    have hxn := mem_Icc.mp (hA hx)
    rw [mem_Icc, Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le hm]
    unfold c
    rw [add_mul, one_mul, mul_comm _ m]
    have hdx := Nat.div_add_mod (x-1) m
    exact ⟨Nat.le_add_left _ _, by omega⟩
  have step (x) (hx : x ∈ A) (y) (hy : y ∈ A) (he : x % m = y % m) :
      x + m*c y = y + m*c x := by
    have hx' := (mem_Icc.mp (hA hx)).1
    have hy' := (mem_Icc.mp (hA hy)).1
    have hr : (x-1) % m = (y-1) % m := Nat.ModEq.sub hx' hy' he (Nat.ModEq.refl _)
    unfold c
    rw [mul_add, mul_add, mul_one]
    have hdx := Nat.div_add_mod (x-1) m
    have hdy := Nat.div_add_mod (y-1) m
    omega
  have h := sum_sq_card_progressions_le hs (range m) (· % m) hf c hc step
  have total : ∑ r ∈ range m, ((A.filter (fun x => x % m = r)).card : ℝ) = k := by
    unfold k
    exact_mod_cast (card_eq_sum_card_fiberwise (s := A) (t := range m) (f := (· % m))
      (fun x hx => hf x hx)).symm
  refine le_trans (le_of_eq ?_) h
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, total,
    sum_const, card_range, nsmul_eq_mul]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- For at least √N marks, only a rounding error remains from the
length term after centering the counts. -/
theorem residue_variance_lt_of_dense {A : Finset ℕ} {N m : ℕ}
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ)) (hm : 0 < m) (hk : N ≤ A.card^2) :
    let k : ℝ := A.card
    let L : ℝ := (N ⌈/⌉ m : ℕ)
    ∑ r ∈ range m, (((A.filter (fun x => x % m = r)).card : ℝ) - k/m)^2 <
      1 + 4/3 * Real.sqrt (2*k*L) + 2*k := by
  intro k L
  have hround : L < 1 + k^2/m := by
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity : (0 : ℝ) < m), sub_mul, one_mul,
      sub_lt_iff_lt_add]
    unfold L k
    norm_cast
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have h := residue_variance_le hA hs hm
  dsimp only at h
  unfold k L at *
  linarith only [h, hround]

end ErdosSwarm.Erdos30
