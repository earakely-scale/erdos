import ErdosSwarm.Erdos30ResiduePairs
import ErdosSwarm.Erdos30RampTable

/-!
# Subtracting the short box on residue deviations

The all-ones component uses the full ramp table. On the orthogonal
complement, the ramp minus 1/121 of the short box is positive
semidefinite. The subtraction reduces the diagonal cost in the
Sidon bound for the sum of squared deviations.
-/

noncomputable section
namespace ErdosSwarm.Erdos30.TwoWidths
open Finset

variable {J : ℕ} [NeZero J] {n b N q : ℕ} {A : Finset ℕ}

private theorem mass_p (hn : 0 < n) : ∑ i ∈ range n, p n i = 1 := by
  have a : ∑ i ∈ range n, ((n:ℝ)-i) = n*(n+1)/2 := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      push_cast
      simp_rw [show ∀ i : ℕ, ((n:ℝ)+1-i) = (n-i)+1 by intro; ring]
      rw [sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul]
      ring
  unfold p
  rw [← sum_div, ← mul_sum, a]
  field_simp

private theorem mass_box (hb : 0 < b) (h : b ≤ n) :
    ∑ i ∈ range n, box b i = 1 := by
  unfold box
  rw [← sum_filter, show {i ∈ range n | i < b} = range b by ext; simp; omega,
    sum_const, card_range,nsmul_eq_mul]
  field_simp

private theorem centered (f : ZMod J → ℝ) (d : ℝ) (hs : ∑ x, f x = d)
    (w : ℕ → ℝ) (hw : ∑ i ∈ range n, w i = 1) :
    ∑ x, mix 1 n w (fun z => f z - d/J) x ^ 2 =
      (∑ x, mix 1 n w f x ^ 2) - d^2/J := by
  have he (x : ZMod J) :
      mix 1 n w (fun z => f z - d/J) x = mix 1 n w f x - d/J := by
    simp only [mix,mul_sub,sum_sub_distrib,← sum_mul,hw,one_mul]
  have hsum : ∑ x, mix 1 n w f x = d := by
    unfold mix
    rw [sum_comm]
    simp only [← mul_sum, show ∀ a : ZMod J, ∑ x, f (x+a) = d from fun a =>
      (Equiv.sum_comp (Equiv.addRight a) f).trans hs, ← sum_mul,hw,one_mul]
  simp only [he,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,hsum,
    sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  field_simp
  ring

/-- Energy on the whole indicator, before splitting into rows. -/
def total (J : ℕ) [NeZero J] (A : Finset ℕ) (n : ℕ) (w : ℕ → ℝ) :=
  ∑ x : ZMod J, mix 1 n w (mark A) x ^ 2

private theorem separate (A : Finset ℕ) (hq : 0 < q) (n : ℕ) (w : ℕ → ℝ) :
    ∑ r ∈ range q, ∑ x : ZMod J, mix 1 n w
        (fun z => row A q r z - mark A z / q) x ^ 2 =
      energy J A q n w - total J A n w / q := by
  have s (x : ZMod J) : ∑ r ∈ range q, mix 1 n w (row A q r) x =
      mix 1 n w (mark A) x := by
    unfold mix
    rw [sum_comm]
    simp only [← mul_sum,sum_row A hq]
  have e (r : ℕ) (x : ZMod J) : mix 1 n w
      (fun z => row A q r z - mark A z / q) x =
      mix 1 n w (row A q r) x - mix 1 n w (mark A) x / q := by
    simp only [mix,mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div]
  unfold energy total
  rw [sum_comm,sum_comm (s := range q),sum_div,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [e,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,s,
    sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

/-- The short-box comparison on the subspace of deviations from
the average residue row. Here V is the unnormalized variance. -/
theorem residue_gain (ha : ∀ a ∈ A, a < J) (hq : 0 < q)
    (hb : 0 < b) (h : n+1 = 10*b) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    120 * (V/J) + (121*total J A n (p n) - total J A n (box b))/q ≤
      121*energy J A q n (p n) - energy J A q n (box b) := by
  intro V
  let d (r : ℕ) := ((A.filter fun a => a % q = r).card:ℝ) - A.card/q
  let f (r : ℕ) (x : ZMod J) := row A q r x - mark A x / q
  have hf (r : ℕ) : ∑ x, f r x = d r := by
    unfold f row d
    rw [sum_sub_distrib,← sum_div,sum_mark ha,
      sum_mark (fun a h => ha a (mem_filter.mp h).1)]
  have hr (r : ℕ) :
      (∑ x, mix 1 n (box b) (f r) x ^ 2) - d r ^ 2 / J ≤
        121*((∑ x, mix 1 n (p n) (f r) x ^ 2) - d r ^ 2 / J) := by
    rw [← centered _ _ (hf r) _ (mass_p (show 0 < n by omega)),
      ← centered _ _ (hf r) _ (mass_box hb (by omega))]
    exact box_energy_le 1 _ hb h
  have all := sum_le_sum (s := range q) (fun i _ => hr i)
  rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,← sum_div] at all
  unfold f at all
  rw [separate A hq,separate A hq] at all
  unfold V
  unfold d at all
  rw [sub_div, mul_div_assoc 121]
  linarith only [all]

private theorem table_bound (hJ : J = N+n) (hA : A ⊆ Icc 1 N)
    (hn : 0 < n) {l : ℕ} (hl : l*n ≤ J) (hp : (n:ℝ)^3 ≤ 2^l) :
    (A.card:ℝ)^2 / ((J:ℝ) - (n-1)/3 + 4) ≤ total J A n (p n) := by
  obtain ⟨Q,hQ,hcost,-⟩ := exists_ramp_table hn hl hp
  let T (x : ZMod J) := Q ((x+((n-1:ℕ):ZMod J)).val)
  have ht : ∑ x, T x ^ 2 ≤ (J:ℝ) - (n-1)/3 + 4 := by
    have hj : univ.image (fun x : ZMod J => x.val) = range J := by
      ext i
      simp only [mem_image,mem_univ,true_and,mem_range]
      exact ⟨by rintro ⟨x,rfl⟩; exact x.val_lt,fun hi => ⟨i,ZMod.val_natCast_of_lt hi⟩⟩
    rw [← hj, sum_image (ZMod.val_injective J).injOn] at hcost
    exact (Equiv.sum_comp (Equiv.addRight ((n-1:ℕ):ZMod J))
      (fun x => Q x.val ^ 2)).le.trans hcost
  have cov (a : ℕ) (ha : a ∈ A) :
      ∑ i ∈ range n, p n i * T (a-(i:ZMod J)) = 1 := by
    rw [← sum_range_reflect]
    have hh (i : ℕ) (hi : i ∈ range n) :
        p n (n-1-i) * T (a-((n-1-i:ℕ):ZMod J)) =
        (2/((n:ℝ)*(n+1)))*(((i:ℝ)+1)*Q (a+i)) := by
      have hi' := mem_range.mp hi
      have ha' := mem_Icc.mp (hA ha)
      have eq : (a:ZMod J)-((n-1-i:ℕ):ZMod J)+((n-1:ℕ):ZMod J) = ((a+i:ℕ):ZMod J) := by
        rw [Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_add]
        abel
      unfold p T
      rw [eq,ZMod.val_natCast_of_lt (by omega : a+i < J),
        Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub hn,Nat.cast_one]
      ring
    rw [sum_congr rfl hh,← mul_sum,hQ]
    field_simp
  have ha : ∀ a ∈ A, a < J := fun a hx => by have := mem_Icc.mp (hA hx); omega
  let U := mix (1:ZMod J) n (p n) (mark A)
  have hu : ∑ x, U x * T x = (A.card:ℝ) := by
    have inner (i : ℕ) : ∑ x : ZMod J, mark A (x+(i:ZMod J))*T x =
        ∑ a ∈ A, T (a-(i:ZMod J)) := by
      rw [← sum_mark_mul ha (fun x => T (x-i))]
      simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
        Equiv.sum_comp (Equiv.addRight (i:ZMod J)) (fun x => mark A x*T (x-i))
    unfold U mix
    simp only [sum_mul,nsmul_one,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum,inner]
    simp only [mul_sum]
    rw [sum_comm]
    simp [sum_congr rfl cov]
  have hnj : (n:ℝ) ≤ J := by exact_mod_cast (show n ≤ J by omega)
  rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] :
    0 < (J:ℝ) - (n-1)/3 + 4), ← hu]
  exact (sum_mul_sq_le_sq_mul_sq univ U T).trans (mul_le_mul_of_nonneg_left ht
    (sum_nonneg fun _ _ => sq_nonneg _))

private theorem small_cost (hb : 0 < b) (h : b ≤ n) :
    ∑ i ∈ range n, box b i ^ 2 = 1/(b:ℝ) := by
  have he (i : ℕ) : box b i ^ 2 = box b i * (1/(b:ℝ)) := by
    unfold box
    split <;> simp [sq]
  simp only [he, ← sum_mul, mass_box hb h, one_mul]

private theorem total_box (hJ : J = N+n) (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (hb : 0 < b) (h : b ≤ n) :
    total J A n (box b) ≤ 1 + ((A.card:ℝ)-1)*(1/(b:ℝ)) := by
  have e := energy_sub_le hJ (hb.trans_le h) (by decide : 0 < 1) hA hs (box b)
    (box b) 0 (by intros; unfold box; rw [zero_mul]; split_ifs <;> positivity)
  have row1 : row (J := J) A 1 0 = mark A := by funext; simp [row,mark,Nat.mod_one]
  simpa only [energy,mask,sum_range_one,row1,Nat.mod_one,if_true,← mul_sum,
    mass_box hb h,mul_one,zero_mul,sub_zero,small_cost hb h,total] using e

private theorem dominates (hb : 0 < b) (h : n+1 = 10*b) (i : ℕ) (hi : i < n) :
    box b i / 11 ≤ p n i := by
  have hn : 0 < n := by omega
  unfold box p
  split
  · rename_i he
    have e : (n:ℝ)+1 = 10*b := by exact_mod_cast h
    have a : 10*(n:ℝ) ≤ 22*(n-i) := by
      have : 10*(n:ℝ)+22*(i:ℝ) ≤ 22*n := by exact_mod_cast (show 10*n+22*i ≤ 22*n by omega)
      linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg b)]
  · have : (i:ℝ) ≤ n := by exact_mod_cast hi.le
    rw [zero_div]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr this)) (by positivity)

/-- The exact modular inequality. The mask and diagonal costs are just
sums over the two small kernels, independent of the marks. -/
theorem variance_mask (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (hq : 0 < q) (hb : 0 < b) (h : n+1 = 10*b)
    {l : ℕ} (hl : l*n ≤ N+n) (hp : (n:ℝ)^3 ≤ 2^l) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    let m := mask q n (p n)
    let z := mask q n (box b)
    let k : ℝ := A.card
    let L : ℝ := N+n
    120 * (V/L) + 121 * (k^2 / (L - (n-1)/3 + 4)) / q ≤
      121*m - z + 1/q + (k-1)*(121*(∑ i ∈ range n, p n i ^ 2) - (1-1/q)*(1/b)) := by
  intro V m z k L
  let J := N+n
  have hn : 0 < n := by omega
  have : NeZero J := ⟨by unfold J; omega⟩
  have ha : ∀ a ∈ A, a < J := fun a hx => by have := mem_Icc.mp (hA hx); unfold J; omega
  have hw (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) :
      1/121*(box b i * box b j) ≤ p n i * p n j := by
    have nonneg (a : ℕ) : 0 ≤ box b a / 11 := by unfold box; split <;> positivity
    rw [show (1:ℝ)/121*(box b i * box b j) = box b i /11 * (box b j /11) by ring]
    exact mul_le_mul (dominates hb h i hi) (dominates hb h j hj)
      (nonneg j) ((nonneg i).trans (dominates hb h i hi))
  have he := energy_sub_le (show J = N+n from rfl) hn hq hA hs (p n) (box b) (1/121) hw
  rw [sum_sub_distrib,← mul_sum,small_cost hb (show b ≤ n by omega)] at he
  have ht := table_bound (show J = N+n from rfl) hA hn hl hp
  have hc := total_box (show J = N+n from rfl) hA hs hb (by omega)
  have hlow := div_le_div_of_nonneg_right
    (sub_le_sub (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 121)) hc)
    (Nat.cast_nonneg (α := ℝ) q)
  have hv := residue_gain ha hq hb h
  rw [show L = (J:ℝ) by unfold L J; push_cast; rfl]
  unfold m z k V
  simp only [div_eq_mul_inv] at he hv hlow ⊢
  linarith only [hv,hlow,he]

private theorem lower_mask (hq : 0 < q) (v : ℕ → ℝ) (hv : ∑ i ∈ range n, v i = 1) :
    1/(q:ℝ) ≤ mask q n v := by
  let F (r : ℕ) := ∑ i ∈ range n, if i%q = r then v i else 0
  have hf : ∑ r ∈ range q, F r = 1 := by
    unfold F
    rw [sum_comm]
    simp only [sum_ite_eq,mem_range,Nat.mod_lt _ hq,if_true,hv]
  have hm : ∑ r ∈ range q, F r ^ 2 = mask q n v := by
    unfold F mask
    simp only [sq,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_range,Nat.mod_lt _ hq,if_true,
      mul_ite,mul_zero]
  have hh := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ)) F
  rw [div_le_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
  simpa [hf,hm] using hh

private theorem count_le (hq : 0 < q) (r m : ℕ) :
    (({i ∈ range m | r = i%q}.card):ℝ) ≤ m/(q:ℝ)+1 := by
  have h : {i ∈ range m | r = i%q}.card ≤ (range (m/q+1)).card := by
    apply card_le_card_of_injOn (· / q)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp
        (mem_filter.mp hi).1).le))
    · intro i hi j hj he
      change i/q = j/q at he
      have h1 := Nat.mod_add_div i q
      have h2 := Nat.mod_add_div j q
      rw [← (mem_filter.mp hi).2,he] at h1
      rw [← (mem_filter.mp hj).2] at h2
      omega
  rw [card_range] at h
  refine (show (({i ∈ range m | r = i%q}.card):ℝ) ≤ (m/q:ℕ)+1 by exact_mod_cast h).trans ?_
  gcongr
  rw [le_div_iff₀ (by positivity : (0:ℝ) < q)]
  exact_mod_cast Nat.div_mul_le_self m q

private theorem prefix_le (hq : 0 < q) (r n : ℕ) :
    (∑ j ∈ range n, if r = j%q then (n:ℝ)-j else 0) ≤
      n*((n:ℝ)+1)/2/q + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h (j : ℕ) : (if r = j%q then (n:ℝ)+1-j else 0) =
        (if r = j%q then (n:ℝ)-j else 0) + (if r = j%q then (1:ℝ) else 0) := by
      split <;> ring
    push_cast
    simp_rw [h]
    rw [sum_add_distrib,sum_range_succ (fun j => if r = j%q then (n:ℝ)-j else 0),
      sub_self,ite_self,add_zero,← sum_filter (s := range (n+1)),sum_const,nsmul_eq_mul,mul_one]
    have hc := count_le hq r (n+1)
    push_cast at hc
    simp only [div_eq_mul_inv] at ih hc ⊢
    linarith only [ih,hc]

private theorem upper_mask (hq : 0 < q) (hn : 0 < n) :
    mask q n (p n) ≤ 1/(q:ℝ)+2/(n+1) := by
  have h (i : ℕ) (hi : i ∈ range n) :
      (∑ j ∈ range n, if i%q = j%q then p n i*p n j else 0) ≤
        p n i * (1/(q:ℝ)+2/(n+1)) := by
    simp only [← mul_ite_zero,← mul_sum]
    have hn' : (i:ℝ) ≤ n := by exact_mod_cast (mem_range.mp hi).le
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ p n i by
      unfold p; exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn')) (by positivity))
    unfold p
    have e (j : ℕ) : (if i%q = j%q then 2*((n:ℝ)-j)/(n*(n+1)) else 0) =
        2*(if i%q = j%q then (n:ℝ)-j else 0)/(n*(n+1)) := by split <;> simp
    simp only [e, ← sum_div, ← mul_sum]
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (prefix_le hq (i%q) n) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : (0:ℝ) ≤ n*(n+1)))
    field_simp
    linarith
  exact (sum_le_sum h).trans (by rw [← sum_mul,mass_p hn,one_mul])

private theorem diag_p (hn : 0 < n) :
    ∑ i ∈ range n, p n i ^ 2 ≤ 4/(3*(n:ℝ)) := by
  have s (m : ℕ) : ∑ i ∈ range m, ((i:ℝ)+1)^2 = (m:ℝ)*(m+1)*(2*m+1)/6 := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [← sum_range_reflect]
  have e (i : ℕ) (hi : i ∈ range n) :
      p n (n-1-i)^2 = (2/((n:ℝ)*(n+1)))^2 * ((i:ℝ)+1)^2 := by
    have := mem_range.mp hi
    unfold p
    rw [Nat.cast_sub (by omega : i ≤ n-1),Nat.cast_sub hn,Nat.cast_one]
    ring
  rw [sum_congr rfl e,← mul_sum,s]
  field_simp
  linarith

/-- A residue variance bound using both widths, with explicit costs.
The term (q−1)/b comes from the short window. -/
theorem variance_two_widths (hA : A ⊆ Icc 1 N) (hs : IsSidon (A : Set ℕ))
    (hne : A.Nonempty) (hq : 0 < q) (hb : 0 < b) (h : n+1 = 10*b)
    {l : ℕ} (hl : l*n ≤ N+n) (hp : (n:ℝ)^3 ≤ 2^l) :
    let V := ∑ r ∈ range q, (((A.filter fun a => a % q = r).card:ℝ) - A.card/q)^2
    let k : ℝ := A.card
    let L : ℝ := N+n
    120 * (V/L) * q + 121 * (k^2 / (L - (n-1)/3 + 4)) ≤
      121 + 242*q/(n+1) + (k-1)*(484*q/(3*n) - (q-1)/b) := by
  intro V k L
  have hn : 0 < n := by omega
  have hk : 1 ≤ k := by unfold k; exact_mod_cast (show 1 ≤ A.card from card_pos.mpr hne)
  have u := variance_mask hA hs hq hb h hl hp
  have v := upper_mask hq hn
  have z := lower_mask hq (box b) (mass_box hb (show b ≤ n by omega))
  have d := mul_le_mul_of_nonneg_left (diag_p hn) (sub_nonneg.mpr hk)
  have hq' : (0:ℝ) < q := by positivity
  have h1 : (1:ℝ)/q*q = 1 := one_div_mul_cancel hq'.ne'
  have h2 : (k-1)*((1:ℝ)/q*q)/b = (k-1)/b := by rw [h1,mul_one]
  have u' := mul_le_mul_of_nonneg_right u hq'.le
  rw [add_mul,div_mul_cancel₀ _ hq'.ne'] at u'
  have v' := mul_le_mul_of_nonneg_right v hq'.le
  have z' := mul_le_mul_of_nonneg_right z hq'.le
  have d' := mul_le_mul_of_nonneg_right d hq'.le
  unfold V L k at *
  simp only [div_eq_mul_inv] at u' v' z' d' h1 h2 ⊢
  linarith only [u',v',z',d',h1,h2]

end ErdosSwarm.Erdos30.TwoWidths
