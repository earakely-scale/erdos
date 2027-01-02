import ErdosSwarm.Erdos30BoxRamp
import ErdosSwarm.Erdos30SmoothedEnergy

/-!
# Residue rows and two smoothing kernels

The Sidon condition bounds each off-diagonal entry of the matrix
of correlations of the shifted residue indicators. An entry can
only be used when the two shifts agree modulo q. This applies to
a difference of two quadratic forms with nonnegative entries.
-/

noncomputable section
namespace ErdosSwarm.Erdos30.TwoWidths
open Finset

variable {J : ℕ} [NeZero J]

/-- Indicator on the cycle of length J. -/
def mark (A : Finset ℕ) (x : ZMod J) : ℝ := if x.val ∈ A then 1 else 0

/-- One residue class of the marks. -/
def row (A : Finset ℕ) (q r : ℕ) (x : ZMod J) : ℝ :=
  mark (A.filter fun a => a % q = r) x

theorem sum_mark_mul {A : Finset ℕ} (h : ∀ a ∈ A, a < J) (f : ZMod J → ℝ) :
    ∑ x, mark A x * f x = ∑ a ∈ A, f a := by
  have e : univ.filter (fun x : ZMod J => x.val ∈ A) = A.image (Nat.cast : ℕ → ZMod J) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      exact ⟨x.val,hx,ZMod.natCast_zmod_val x⟩
    · rintro ⟨a,ha,rfl⟩
      rwa [ZMod.val_natCast_of_lt (h a ha)]
  simp only [mark, ite_mul, one_mul, zero_mul, ← sum_filter, e]
  rw [sum_image]
  intro a ha b hb he
  simpa only [ZMod.val_natCast_of_lt (h a ha), ZMod.val_natCast_of_lt (h b hb)]
    using congrArg ZMod.val he

theorem sum_mark {A : Finset ℕ} (h : ∀ a ∈ A, a < J) :
    ∑ x : ZMod J, mark A x = (A.card:ℝ) := by
  simpa using sum_mark_mul h (fun _ => 1)

omit [NeZero J] in
theorem sum_row (A : Finset ℕ) {q : ℕ} (hq : 0 < q) (x : ZMod J) :
    ∑ r ∈ range q, row A q r x = mark A x := by
  by_cases h : x.val ∈ A
  · simp only [row,mark,mem_filter,h,true_and,if_true]
    simp only [sum_ite_eq,mem_range,Nat.mod_lt _ hq,if_true]
  · simp [row,mark,h]

/-- The joint correlation of two shifts, summed within each row. -/
def pairs (J : ℕ) [NeZero J] (A : Finset ℕ) (q i j : ℕ) :=
  ∑ r ∈ range q, ∑ x : ZMod J, row A q r (x+(i:ZMod J)) * row A q r (x+(j:ZMod J))

private theorem diag {A : Finset ℕ} (h : ∀ a ∈ A, a < J)
    {q : ℕ} (hq : 0 < q) (i : ℕ) :
    pairs J A q i i = (A.card:ℝ) := by
  have e (x : ZMod J) (r : ℕ) : row A q r x * row A q r x = row A q r x := by
    unfold row mark
    split <;> norm_num
  unfold pairs
  simp only [e]
  rw [sum_comm]
  simp only [sum_row A hq]
  exact (Equiv.sum_comp (Equiv.addRight (i:ZMod J)) (mark A)).trans (sum_mark h)

variable {N n q : ℕ} {A : Finset ℕ}

private theorem align (hJ : J = N+n) (hA : A ⊆ Icc 1 N)
    {i j : ℕ} (hi : i < n) (hj : j < n)
    (x : ZMod J) (ha : (x+(i:ZMod J)).val ∈ A) (hb : (x+(j:ZMod J)).val ∈ A) :
    (x+(i:ZMod J)).val + j = (x+(j:ZMod J)).val + i := by
  have ha' := mem_Icc.mp (hA ha)
  have hb' := mem_Icc.mp (hA hb)
  have he : (((x+(i:ZMod J)).val + j : ℕ) : ZMod J) = (((x+(j:ZMod J)).val + i : ℕ) : ZMod J) := by
    simp only [Nat.cast_add,ZMod.natCast_zmod_val]
    abel
  simpa only [ZMod.val_natCast_of_lt (show (x+(i:ZMod J)).val + j < J by omega),
    ZMod.val_natCast_of_lt (show (x+(j:ZMod J)).val + i < J by omega)] using congrArg ZMod.val he

private theorem off (hJ : J = N+n) (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    pairs J A q i j ≤ if i%q = j%q then 1 else 0 := by
  let B := (range q ×ˢ (univ : Finset (ZMod J))).filter fun z =>
    ((z.2+(i:ZMod J)).val ∈ A ∧ (z.2+(i:ZMod J)).val%q = z.1) ∧
    ((z.2+(j:ZMod J)).val ∈ A ∧ (z.2+(j:ZMod J)).val%q = z.1)
  have ep : pairs J A q i j = (B.card:ℝ) := by
    unfold pairs
    rw [← sum_product']
    rw [show (B.card:ℝ) = ∑ _ ∈ B, (1:ℝ) by simp]
    unfold B
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    simp only [row,mark,mem_filter,ite_mul,one_mul,zero_mul,ite_and]
  have sub : Set.Subsingleton (B : Set (ℕ × ZMod J)) := by
    rintro ⟨r,x⟩ hx ⟨s,y⟩ hy
    obtain ⟨⟨ha,hr⟩,hb,_⟩ := (mem_filter.mp hx).2
    obtain ⟨⟨hc,ht⟩,hd,_⟩ := (mem_filter.mp hy).2
    have ax := align hJ hA hi hj x ha hb
    have ay := align hJ hA hi hj y hc hd
    change (x+(i:ZMod J)).val%q = r at hr
    change (y+i).val%q = s at ht
    rcases hs _ ha _ hc _ hd _ hb
        (show (x+(i:ZMod J)).val+(y+j).val = (y+i).val+(x+(j:ZMod J)).val by omega) with ⟨he,_⟩ | ⟨he,_⟩
    · have hxy : x = y := add_right_cancel (ZMod.val_injective J he)
      subst y
      rw [← hr,← ht]
    · exact (hne (by simp only at he; omega)).elim
  rw [ep]
  split
  · exact_mod_cast card_le_one.mpr sub
  · rename_i h
    have hempty : B = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨r,x⟩ hx
      obtain ⟨⟨ha,hr⟩,hb,ht⟩ := (mem_filter.mp hx).2
      have ax := align hJ hA hi hj x ha hb
      have hh : (x+(i:ZMod J)).val ≡ (x+(j:ZMod J)).val [MOD q] := hr.trans ht.symm
      have hax : (x+(i:ZMod J)).val + j ≡ (x+(j:ZMod J)).val + i [MOD q] := ax ▸ Nat.ModEq.refl _
      exact h (Nat.ModEq.add_left_cancel hh hax).symm
    simp [hempty]

/-- Total energy of a kernel applied separately to every residue row. -/
def energy (J : ℕ) [NeZero J] (A : Finset ℕ) (q n : ℕ) (w : ℕ → ℝ) :=
  ∑ r ∈ range q, ∑ x : ZMod J, mix 1 n w (row A q r) x ^ 2

/-- Weight assigned to ordered kernel pairs with equal residues. -/
def mask (q n : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i%q = j%q then w i*w j else 0

private theorem expand (A : Finset ℕ) (q n : ℕ) (w : ℕ → ℝ) :
    energy J A q n w =
      ∑ i ∈ range n, ∑ j ∈ range n, w i*w j * pairs J A q i j := by
  have e (r : ℕ) (x : ZMod J) : mix 1 n w (row A q r) x ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n,
        w i*w j*(row A q r (x+(i:ZMod J))*row A q r (x+(j:ZMod J))) := by
    simp only [mix, nsmul_one, sq, sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold energy pairs
  simp only [e, mul_sum]
  rw [sum_comm (s := range q) (t := univ)]
  simp_rw [sum_comm (s := range q) (t := range n)]
  rw [sum_comm (s := univ) (t := range n)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := univ) (t := range n)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Two kernels can be compared before counting, provided the difference
of their weighted outer products is entrywise nonnegative. -/
theorem energy_sub_le (hJ : J = N+n) (hn : 0 < n) (hq : 0 < q)
    (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (w v : ℕ → ℝ) (t : ℝ)
    (hw : ∀ i < n, ∀ j < n, t*(v i*v j) ≤ w i*w j) :
    energy J A q n w - t * energy J A q n v ≤
      mask q n w - t * mask q n v +
      (A.card-1:ℝ) * ∑ i ∈ range n, (w i^2-t*v i^2) := by
  have ha : ∀ a ∈ A, a < J := fun a h => by have := mem_Icc.mp (hA h); omega
  rw [expand, expand]
  unfold mask
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [show ((A.card:ℝ)-1)*(w i^2-t*v i^2) = ∑ j ∈ range n,
      if i = j then ((A.card:ℝ)-1)*(w i^2-t*v i^2) else 0 by simp only [sum_ite_eq,hi,if_true],
    ← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  by_cases e : i = j
  · subst j
    rw [diag ha hq]
    simp only [if_true]
    ring_nf
    exact le_rfl
  · rw [if_neg e, add_zero, ← mul_assoc t, ← sub_mul]
    apply (mul_le_mul_of_nonneg_left (off (q := q) hJ hA hs (mem_range.mp hi)
      (mem_range.mp hj) e) (sub_nonneg.mpr (hw i (mem_range.mp hi) j (mem_range.mp hj)))).trans
    split <;> simp

end ErdosSwarm.Erdos30.TwoWidths
