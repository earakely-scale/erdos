import ErdosSwarm.Erdos30SmoothedEnergy

/-!
# Linear weights at opposite ends of a Sidon set

The energy argument of `smoothed_energy_le` (Hou and Zhao, arXiv:2607.01169)
can use a kernel together with its reflection. Take any finite set X containing
all windows [a, a+T]. Write J for its size and r(x) for the rank of x in X,
starting at one. Use the weights J−r(x) and r(x) for the two kernels.
Each window lies in X, so r(a+i) = r(a)+i even if X has gaps elsewhere.
For two marks whose contributions collide, swap the marks in
the reflected count. The combined weight then depends only on the two kernel
indices, so the Sidon injection still applies. This gives an elementary
finite bound for asymmetric kernels such as the ramp of
`experiments/erdos30/b3_slack/NOTES.md`.
-/

namespace ErdosSwarm.Erdos30

open Finset

private noncomputable def smooth {α : Type*} (P : Finset α) (f : α → ℕ)
    (v : α → ℝ) (x : ℕ) : ℝ :=
  ∑ r ∈ P, if f r = x then v r else 0

private theorem linear_sum {α : Type*} (P : Finset α) (f : α → ℕ)
    (v : α → ℝ) (W : ℕ → ℝ) {X : Finset ℕ} (hf : ∀ r ∈ P, f r ∈ X) :
    ∑ x ∈ X, W x * smooth P f v x = ∑ r ∈ P, W (f r) * v r := by
  simp only [smooth, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun r hr => by simp [hf r hr]

private theorem square_sum {α : Type*} (P : Finset α) (f : α → ℕ)
    (v : α → ℝ) (W : ℕ → ℝ) {X : Finset ℕ} (hf : ∀ r ∈ P, f r ∈ X) :
    ∑ x ∈ X, W x * smooth P f v x ^ 2 =
      ∑ z ∈ P ×ˢ P, if f z.1 = f z.2 then W (f z.1) * (v z.1 * v z.2) else 0 := by
  simp only [smooth, pow_two, sum_mul_sum, ← sum_product' P P]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  simp [ite_mul, mul_ite, hf z.2 (mem_product.mp hz).2]
  split
  · rename_i he; rw [he]
  · rfl

private theorem weighted_sq {X : Finset ℕ} (L R u v : ℕ → ℝ) (J : ℝ)
    (hL : ∀ x ∈ X, 0 ≤ L x) (hR : ∀ x ∈ X, 0 ≤ R x)
    (hm : ∑ x ∈ X, (L x + R x) = J^2) :
    (∑ x ∈ X, (L x * u x + R x * v x))^2 ≤
      J^2 * ∑ x ∈ X, (L x * u x ^ 2 + R x * v x ^ 2) := by
  rw [← hm]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul X (fun x hx => add_nonneg (hL x hx) (hR x hx))
    (fun x hx => add_nonneg (mul_nonneg (hL x hx) (sq_nonneg _))
      (mul_nonneg (hR x hx) (sq_nonneg _))) ?_
  intro x hx
  linarith only [mul_nonneg (mul_nonneg (hL x hx) (hR x hx)) (sq_nonneg (u x - v x))]

private abbrev Cell := ℕ × ℕ

/-- The two kernel indices determine a collision off the diagonal. -/
private theorem collision_bound {A I : Finset ℕ} (hs : IsSidon (A : Set ℕ))
    (P : Finset Cell) (hP : P = A ×ˢ I) (F : ℕ × ℕ → ℝ)
    (hF : ∀ z ∈ I ×ˢ I, 0 ≤ F z) :
    (∑ z ∈ P ×ˢ P, if z.1.1 + z.1.2 = z.2.1 + z.2.2 then F (z.1.2, z.2.2) else 0)
      ≤ (∑ r ∈ P, F (r.2, r.2)) + ∑ z ∈ I ×ˢ I, F z := by
  let B := P.offDiag.filter fun z => z.1.1 + z.1.2 = z.2.1 + z.2.2
  let π (z : Cell × Cell) := (z.1.2,z.2.2)
  have mem {a b i j : ℕ} (h : ((a,i),(b,j)) ∈ B) :
      a ∈ A ∧ b ∈ A ∧ i ∈ I ∧ j ∈ I ∧ a+i = b+j ∧ a ≠ b := by
    simp only [B,hP,mem_filter,mem_offDiag,mem_product,Ne,Prod.mk.injEq] at h
    exact ⟨h.1.1.1,h.1.2.1.1,h.1.1.2,h.1.2.1.2,h.2,
      fun he => h.1.2.2 ⟨he,by omega⟩⟩
  have hi : Set.InjOn π ↑B := by
    rintro ⟨⟨a,i⟩,b,j⟩ h ⟨⟨c,k⟩,d,l⟩ h' e
    obtain ⟨ha,hb,_,_,hab,hn⟩ := mem h
    obtain ⟨hc,hd,_,_,hcd,_⟩ := mem h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (i,j) = (k,l) from e)
    rcases hs a ha c hc d hd b hb (by omega) with ⟨rfl,rfl⟩ | he
    · rfl
    · exact (hn he.1).elim
  have hsub : B.image π ⊆ I ×ˢ I := by
    rintro z hz
    obtain ⟨⟨⟨a,i⟩,b,j⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,hi',hj,_,_⟩ := mem h
    exact mem_product.mpr ⟨hi',hj⟩
  have hu := sum_le_sum_of_subset_of_nonneg (f := F) hsub (fun z hz _ => hF z hz)
  rw [sum_image hi] at hu
  rw [← diag_union_offDiag, sum_union (disjoint_diag_offDiag P), sum_diag]
  simp only [if_true]
  exact add_le_add le_rfl (by simpa only [B,π,sum_filter] using hu)

private def prefixCount (X : Finset ℕ) (x : ℕ) := (X.filter (· ≤ x)).card

private theorem prefixCount_add (X : Finset ℕ) {a i : ℕ}
    (ha : ∀ j ≤ i, a + j ∈ X) :
    prefixCount X (a + i) = prefixCount X a + i := by
  have split : X.filter (· ≤ a + i) = X.filter (· ≤ a) ∪ Ioc a (a + i) := by
    ext x
    rw [mem_filter, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hx, hle⟩
      exact (le_or_gt x a).imp (fun h => ⟨hx, h⟩) (fun h => ⟨h, hle⟩)
    · rintro (⟨hx, hle⟩ | ⟨hlt, hle⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨by simpa [Nat.add_sub_of_le hlt.le] using ha (x - a) (by omega), hle⟩
  have dis : Disjoint (X.filter (· ≤ a)) (Ioc a (a + i)) :=
    disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge (mem_filter.mp hx).2
  unfold prefixCount
  rw [split, card_union_of_disjoint dis, Nat.card_Ioc, Nat.add_sub_cancel_left]

/-- Use only the positions reached by the windows, or any superset X.
The rank within X has slope one throughout each window. -/
theorem linear_weight_bound_on {A X : Finset ℕ} {T : ℕ}
    (hX : ∀ a ∈ A, ∀ i ≤ T, a+i ∈ X) (hT : T ≤ X.card)
    (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i)
    (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := X.card
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (A.card : ℝ)^2 * D^2 ≤
      J^2 * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) := by
  intro J D
  let I := range (T+1)
  let P := A ×ˢ I
  let f (r : Cell) := r.1 + r.2
  let g (r : Cell) := r.1 + (T-r.2)
  let L (x : ℕ) := J - prefixCount X x
  let R (x : ℕ) := (prefixCount X x : ℝ)
  have bounds (r : Cell) (hr : r ∈ P) : r.1 ∈ A ∧ r.2 ≤ T := by
    obtain ⟨ha,hi⟩ := mem_product.mp hr
    exact ⟨ha, Nat.le_of_lt_succ (mem_range.mp hi)⟩
  have hf (r) (hr : r ∈ P) : f r ∈ X :=
    hX _ (bounds _ hr).1 _ (bounds _ hr).2
  have hg (r) (hr : r ∈ P) : g r ∈ X :=
    hX _ (bounds _ hr).1 _ (Nat.sub_le _ _)
  have rank (a) (ha : a ∈ A) (i) (hi : i ≤ T) :
      (prefixCount X (a+i) : ℝ) = prefixCount X a + (i : ℝ) := by
    rw [prefixCount_add X (fun j hj => hX a ha j (hj.trans hi)), Nat.cast_add]
  let u := smooth P f (p ∘ Prod.snd)
  let v := smooth P g (p ∘ Prod.snd)
  have hw : ∑ x ∈ X, (L x + R x) = J^2 := by
    simp [L,R,J,pow_two]
  have cs := weighted_sq L R u v J (fun x _ => sub_nonneg.mpr
    (Nat.cast_le.mpr (card_filter_le _ _))) (fun x _ => Nat.cast_nonneg _) hw
  have mass : (∑ x ∈ X, (L x * u x + R x * v x)) = A.card * D := by
    rw [sum_add_distrib, linear_sum P f _ L hf, linear_sum P g _ R hg,
      ← sum_add_distrib, sum_product]
    simp only [Function.comp_apply]
    have step (a : ℕ) (ha : a ∈ A) : ∑ i ∈ I,
        (L (f (a,i)) * p i + R (g (a,i)) * p i) = D := by
      calc
        _ = ∑ i ∈ I, ((J+T)*p i - 2*((i : ℝ)*p i)) := by
          apply sum_congr rfl
          intro i hi
          have ht := Nat.le_of_lt_succ (mem_range.mp hi)
          simp only [L,R,f,g,rank a ha i ht,rank a ha _ (Nat.sub_le T i),Nat.cast_sub ht]
          ring
        _ = D := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hm, mul_one]
    simpa only [sum_const,nsmul_eq_mul] using
      sum_congr (s₁ := A) rfl step
  let F (z : ℕ × ℕ) := (J+T-z.1-z.2) * (p z.1 * p z.2)
  have hF (z) (hz : z ∈ I ×ˢ I) : 0 ≤ F z := by
    have hi := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).1)
    have hj := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hz).2)
    refine mul_nonneg ?_ (mul_nonneg (hp _ hi) (hp _ hj))
    unfold J
    linarith [show (z.1 : ℝ) ≤ T by exact_mod_cast hi,
      show (z.2 : ℝ) ≤ T by exact_mod_cast hj, show (T : ℝ) ≤ X.card by exact_mod_cast hT]
  have total : ∑ z ∈ I ×ˢ I, F z = D := by
    rw [sum_product]
    have he (i j : ℕ) : F (i,j) =
        ((J+T)*p i - i*p i)*p j - p i*(j*p j) := by unfold F; ring
    simp only [he, sum_sub_distrib, ← mul_sum, ← sum_mul, I, hm, mul_one, one_mul]
    unfold D
    ring
  have diag : ∑ r ∈ P, F (r.2,r.2) ≤ A.card * (J+T) * ∑ i ∈ I, p i ^ 2 := by
    calc
      _ ≤ ∑ r ∈ P, (J+T)*p r.2^2 := by
        apply sum_le_sum
        intro r _
        unfold F
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right
          (by dsimp; linarith [Nat.cast_nonneg (α := ℝ) r.2]) (mul_self_nonneg _)
      _ = _ := by
        rw [sum_product]
        simp only [← mul_sum, sum_const, nsmul_eq_mul, mul_assoc]
        ring
  let swap (z : Cell × Cell) : Cell × Cell := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  have hswap (z) (hz : z ∈ P ×ˢ P) : swap z ∈ P ×ˢ P := by
    simp only [P, swap, mem_product] at hz ⊢
    exact ⟨⟨hz.2.1,hz.1.2⟩,⟨hz.1.1,hz.2.2⟩⟩
  have both : (∑ x ∈ X, (L x * u x ^ 2 + R x * v x ^ 2)) =
      ∑ z ∈ P ×ˢ P, if f z.1 = f z.2 then F (z.1.2,z.2.2) else 0 := by
    unfold u v
    rw [sum_add_distrib, square_sum P f _ L hf, square_sum P g _ R hg]
    let G (z : Cell × Cell) := if g z.1 = g z.2 then
      R (g z.1) * (p z.1.2 * p z.2.2) else 0
    have reindex : ∑ z ∈ P ×ˢ P, G z = ∑ z ∈ P ×ˢ P, G (swap z) :=
      sum_bij' (fun z _ => swap z) (fun z _ => swap z) hswap hswap
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [Function.comp_apply]
    unfold G at reindex
    rw [reindex, ← sum_add_distrib]
    apply sum_congr rfl
    intro z hz
    have hi := (bounds _ (mem_product.mp hz).1).2
    obtain ⟨hb,hj⟩ := bounds _ (mem_product.mp hz).2
    have he : g (swap z).1 = g (swap z).2 ↔ f z.1 = f z.2 := by
      simp only [g,f,swap]; omega
    simp only [he]
    split
    · rename_i h
      -- Both ranks can now be evaluated in the window starting at the second mark.
      simp only [L,R,g,f,swap] at h ⊢
      rw [h, rank _ hb _ hj, rank _ hb _ (Nat.sub_le T _), Nat.cast_sub hi]
      ring
    · simp
  rw [mass, mul_pow, both] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  apply (collision_bound hS P rfl F hF).trans
  rw [total,add_comm D]
  exact add_le_add diag le_rfl

/-- Finite bound with an arbitrary nonnegative probability kernel.
The first moment controls the boundary term. -/
theorem linear_weight_bound {A : Finset ℕ} {N T : ℕ} (hA : A ⊆ Icc 1 N)
    (hS : IsSidon (A : Set ℕ)) (p : ℕ → ℝ) (hp : ∀ i ≤ T, 0 ≤ p i)
    (hm : ∑ i ∈ range (T+1), p i = 1) :
    let J : ℝ := N + (T : ℝ)
    let D := J + T - 2 * ∑ i ∈ range (T+1), (i : ℝ) * p i
    (A.card : ℝ)^2 * D^2 ≤
      J^2 * (D + A.card * (J+T) * ∑ i ∈ range (T+1), p i ^ 2) := by
  have hX (a) (ha : a ∈ A) (i) (hi : i ≤ T) : a+i ∈ Icc 1 (N+T) := by
    have := mem_Icc.mp (hA ha)
    exact mem_Icc.mpr (by omega)
  have hc : (Icc 1 (N+T)).card = N+T := by simp [Nat.card_Icc]
  simpa only [hc, Nat.cast_add] using
    linear_weight_bound_on hX (by rw [hc]; omega) hS p hp hm

end ErdosSwarm.Erdos30
