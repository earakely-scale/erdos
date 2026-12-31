import ErdosSwarm.Erdos30CyclicMoments
import ErdosSwarm.Erdos30GapWindows
import ErdosSwarm.Erdos30ShiftRank
import ErdosSwarm.Erdos30Turan
import ErdosSwarm.Erdos30UniqueGap

/-!
# How many long gaps occur on a normalized Singer line?

Write L = 2(q−1−e). The count of empty windows of length L is
at least (e+1)(e+2). With few gaps above L this follows from the
rank of the monomial rows. With many gaps it follows by induction
from windows two places longer. Cutting at the longest gap gives
conditional lower bounds toward Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

private theorem excess_step (A : Finset ℕ) (L : ℕ) :
    (∑ g ∈ A, (g-L)) = (∑ g ∈ A, (g-(L+1))) + #{g ∈ A | L < g} := by
  rw [← Nat.cast_id (#{g ∈ A | L < g}), ← sum_boole, ← sum_add_distrib]
  exact sum_congr rfl fun g _ => by split <;> omega

variable {K : Type*} [Field K] {q e G : ℕ} {t : K}
    (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (S : Finset (ZMod (q^2+q+1))) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hs : ∀ i : ℕ, ↑i ∈ S ↔ 1+t^i+t^((q+1)*i) = 0)
    (hG : G ∈ cyclicGaps S) (hmax : ∀ g ∈ cyclicGaps S, g ≤ G)
    (hk : 2 ≤ S.card)

include hq ht hS hs hG hmax hk

private theorem excess_of_few_gaps {L : ℕ} (hL : L+2*e = 2*(q-1))
    (hc : #{g ∈ cyclicGaps S | L < g} ≤ e+1) :
    (e+1)*(e+2) ≤ ∑ g ∈ cyclicGaps S, (g-L) := by
  classical
  let m := q^2+q+1
  have : NeZero m := ⟨by unfold m; omega⟩
  let W (l : ℕ) := (range m).filter fun i : ℕ => (i : ZMod m) ∈ gapWindows S l
  have count (l : ℕ) : (W l).card = ∑ g ∈ cyclicGaps S, (g-l) := by
    rw [← card_gapWindows S l hS hk]
    refine card_bij' (fun i _ => ↑i) (fun x _ => x.val) ?_ ?_ ?_ ?_
    · exact fun i hi => (mem_filter.mp hi).2
    · exact fun x hx => mem_filter.mpr ⟨mem_range.mpr x.val_lt, by simpa using hx⟩
    · exact fun i hi => ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hi).1)
    · exact fun x _ => ZMod.natCast_zmod_val x
  have hsub : W (L+1) ⊆ W L := by
    intro i hi
    obtain ⟨hr, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hr, mem_filter.mpr ⟨mem_univ _, fun j hj =>
      (mem_filter.mp h).2 j (Ioc_subset_Ioc_right (Nat.le_succ _) hj)⟩⟩
  let B := W L \ W (L+1)
  have hb : B.card ≤ e+1 := by
    rw [show B = _ from rfl, card_sdiff_of_subset hsub, count, count, excess_step]
    omega
  have hne : (W L).Nonempty := by
    obtain ⟨T,hT,z,hz⟩ := exists_unique_empty_translate S hS hk hG hmax
    have hg := trace_cover_card_le hq ht S hs T z hz
    rw [← card_pos, count]
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨G,hG,by omega⟩
  let A : Finset (Σ _ : ℕ, ℕ) := (range (e+1)).sigma fun k => range (k+1)
  let u (i : A) := i.val.2
  let v (i : A) := i.val.1 - u i
  have hu (i : A) : u i + v i ≤ e ∧ u i + v i = i.val.1 := by
    have h : i.val.1 ≤ e ∧ i.val.2 ≤ i.val.1 := by
      have hi : i.val ∈ (range (e+1)).sigma (fun k => range (k+1)) := i.property
      simpa only [mem_sigma, mem_range, Nat.lt_succ_iff] using hi
    unfold v u
    rw [Nat.add_sub_of_le h.2]
    exact ⟨h.1,rfl⟩
  let a (i : A) := u i + (q+1)*v i
  let f (i : A) := t^a i
  have hf : Function.Injective f := by
    intro i j hij
    have bound (k : A) : a k < q^2+q+1 := by
      have : u k + v k ≤ q := by have := (hu k).1; omega
      unfold a
      nlinarith [Nat.mul_le_mul_left q (show v k ≤ q by omega)]
    have he := ht.pow_inj (bound i) (bound j) hij
    have huv := congrArg (· % (q+1)) he
    unfold a at he huv
    have hi := hu i
    have hj := hu j
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show u i < q+1 by omega), Nat.mod_eq_of_lt (show u j < q+1 by omega)] at huv
    rw [huv] at he
    have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos q) (Nat.add_left_cancel he)
    exact Subtype.ext (Sigma.ext (by omega) (heq_of_eq huv))
  let z (x : ℕ) := t^x
  let V (i : A) (x : ℕ) := f i ^ x
  have shift (x) (h : x ∈ W L) (hn : x ∉ B) :
      ∃ y ∈ W L, ∀ i, V i y = f i * V i x := by
    have hx : x ∈ W (L+1) := by_contra fun h' => hn (mem_sdiff.mpr ⟨h,h'⟩)
    refine ⟨(x+1)%m, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by unfold m; omega)),
      mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, ?_⟩
    · intro j hj
      have hr := (mem_filter.mp (mem_filter.mp hx).2).2 (1+j)
        (mem_Ioc.mpr (by have := mem_Ioc.mp hj; omega))
      simpa only [ZMod.natCast_mod, Nat.cast_add, add_assoc] using hr
    · intro i
      have he : t^((x+1)%m) = t^(x+1) := by rw [show m = orderOf t from ht.eq_orderOf, pow_mod_orderOf]
      unfold V f
      rw [← pow_mul, mul_comm (a i), pow_mul, he, ← pow_mul, mul_comm _ (a i),
        pow_mul, pow_succ']
  let w (x : ℕ) := t^(2*x) * ∏ j ∈ Ioc 0 L, (1+t^j*t^x+t^((q+1)*j)*t^((q+1)*x))
  have ht0 := ht.ne_zero (by omega)
  have hw (x : ℕ) (h : x ∈ range m) : w x ≠ 0 ↔ x ∈ W L := by
    unfold w
    rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht0), prod_ne_zero_iff]
    simp only [true_and,
      W, mem_filter, h, gapWindows, mem_univ]
    apply forall_congr' fun j => forall_congr' fun _ => ?_
    have hh := hs (j+x)
    rw [Nat.cast_add, add_comm (j : ZMod m), mul_add, pow_add, pow_add] at hh
    exact not_congr hh.symm
  have moment (b c : ℕ) (h : b+c ≤ 2*e) :
      ∑ x ∈ W L, t^((b+(q+1)*c)*x) * w x = 0 := by
    rw [sum_subset (show W L ⊆ range m from filter_subset _ _)]
    · simp only [w, ← mul_assoc, ← pow_add,
        show ∀ x, (b+(q+1)*c)*x + 2*x = (2+b+(q+1)*c)*x from fun x => by ring]
      simpa only [← pow_add] using sum_cyclic_moment_eq_zero hq ht (Ioc 0 L)
        (fun _ => 1) (fun j => t^j) (fun j => t^((q+1)*j)) b c (by rw [Nat.card_Ioc]; omega)
    · intro x hx hn
      rw [not_ne_iff.mp (mt (hw x hx).mp hn), mul_zero]
  have single (i : A) (r : ℕ) (hr : r < B.card) :
      ∑ x ∈ W L, V i x * w x * z x ^ r = 0 := by
    have := (hu i).1
    convert moment (u i+r) (v i) (by omega) using 1
    apply sum_congr rfl
    intro x _
    simp only [V, f, z, a, ← pow_mul, mul_right_comm _ (w x), ← pow_add]
    ring_nf
  have pair (i j : A) : ∑ x ∈ W L, V i x * w x * V j x = 0 := by
    have hi := (hu i).1
    have hj := (hu j).1
    convert moment (u i+u j) (v i+v j) (by omega) using 1
    apply sum_congr rfl
    intro x _
    simp only [V, f, a, ← pow_mul, mul_right_comm _ (w x), ← pow_add]
    ring_nf
  have hz : Set.InjOn z B := fun x hx y hy h =>
    ht.pow_inj (mem_range.mp (mem_filter.mp (mem_sdiff.mp hx).1).1)
      (mem_range.mp (mem_filter.mp (mem_sdiff.mp hy).1).1) h
  obtain ⟨x,hx⟩ := hne
  have h := twice_card_le_of_shift_moments (W L) B sdiff_subset w z
    (fun y hy => (hw y (mem_filter.mp hy).1).mpr hy) hz V f hf
    ⟨x,hx,fun i => pow_ne_zero _ (pow_ne_zero _ ht0)⟩ shift single pair
  rw [count, Fintype.card_coe] at h
  simp only [A, card_sigma, card_range, sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h
  have ht' := sum_range_id_mul_two (e+1)
  rw [Nat.add_sub_cancel] at ht'
  nlinarith only [h, ht']

/-- For every threshold L = 2(q−1−e), a lower bound for the total
excess of gaps over L, with no restriction on how many exceed L. -/
theorem long_gap_excess {L : ℕ} (hL : L+2*e = 2*(q-1)) :
    (e+1)*(e+2) ≤ ∑ g ∈ cyclicGaps S, (g-L) := by
  induction e generalizing L with
  | zero =>
    by_cases hc : #{g ∈ cyclicGaps S | L < g} ≤ 0+1
    · exact excess_of_few_gaps hq ht S hS hs hG hmax hk hL hc
    rw [excess_step]
    omega
  | succ e ih =>
    by_cases hc : #{g ∈ cyclicGaps S | L < g} ≤ e+1+1
    · exact excess_of_few_gaps hq ht S hS hs hG hmax hk hL hc
    have hp := ih (L := L+1+1) (by omega)
    have hr : #{g ∈ cyclicGaps S | L < g} ≤ #{g ∈ cyclicGaps S | L+1 < g} + 1 := by
      apply le_trans _ (card_insert_le (L+1) _)
      apply card_le_card
      intro g hg
      simp only [mem_filter, mem_insert] at hg ⊢
      grind
    rw [excess_step, excess_step _ (L+1),
      show (e+1+1)*(e+1+2) = (e+1)*(e+2)+2*(e+2) by ring]
    omega

/-- The longest excess times the number of long gaps is large. -/
theorem long_gap_count {L : ℕ} (hL : L+2*e = 2*(q-1)) :
    (e+1)*(e+2) ≤ #{g ∈ cyclicGaps S | L < g} * (G-L) := by
  apply (long_gap_excess hq ht S hS hs hG hmax hk hL).trans
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  apply sum_le_sum
  intro g hg
  have := hmax g hg
  split <;> omega

omit hk in
/-- If k times the number of long gaps is less than the required
excess, we can cut at a gap of at least L+k+1. -/
theorem cut_of_long_gap_count {L k : ℕ} (hL : L+2*e = 2*(q-1))
    (hcard : S.card = q+1) (h : #{g ∈ cyclicGaps S | L < g} * k < (e+1)*(e+2)) :
    q+1 ≤ _root_.Erdos30.h (q^2+q+1-(L+k)) := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  have hh := long_gap_count hq ht S hS hs hG hmax (by omega) hL
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le hh)
  obtain ⟨-, -, z, hz⟩ := cut_of_mem_cyclicGaps hG
  rw [← hcard]
  exact card_le_h_of_translate_val_lt S hS z fun x hx => (hz x hx).trans_le (by omega)

omit hk in
/-- Rewriting the same excess using the full turn gives a lower
bound for the sum of the shortfalls below every even length. -/
theorem short_gap_sum (hcard : S.card = q+1) {r : ℕ} (hr : r < q) :
    r*(r+1) ≤ 1 + ∑ g ∈ cyclicGaps S, (2*r-g) := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  have hk : 2 ≤ S.card := by omega
  obtain ⟨hc, ht'⟩ := card_sum_cyclicGaps S hS hk
  have he := long_gap_excess hq ht S hS hs hG hmax hk
    (e := q-1-r) (L := 2*r) (by omega)
  have h : (∑ g ∈ cyclicGaps S, (g-2*r)) + ∑ _g ∈ cyclicGaps S, 2*r =
      (∑ g ∈ cyclicGaps S, (2*r-g)) + ∑ g ∈ cyclicGaps S, g := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by omega
  rw [sum_const, smul_eq_mul, hc, hcard, ht'] at h
  generalize hdef : q-1-r = e at he
  have : e+r+1 = q := by omega
  subst q
  nlinarith only [he, h]

omit hk in
/-- When L ≥ 2, at least (e+1)(e+2)/(2q√q) gaps exceed L.
In particular their number grows for a fixed threshold ratio L/q < 2. -/
theorem long_gap_frequency (hcard : S.card = q+1) {L : ℕ}
    (hl : 2 ≤ L) (hL : L+2*e = 2*(q-1)) :
    ((e+1)*(e+2))^2 ≤ 4*q^3 * #{g ∈ cyclicGaps S | L < g}^2 := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  have hk : 2 ≤ S.card := by omega
  have he := long_gap_count hq ht S hS hs hG hmax hk hL
  obtain ⟨T,hT,z,hz⟩ := exists_unique_empty_translate S hS hk hG hmax
  have hg := trace_cover_card_le hq ht S hs T z hz
  obtain ⟨-, hgm, a, ha⟩ := cut_of_mem_cyclicGaps hG
  let N := q^2+q+1+1-G
  have hn : 1 ≤ N := by omega
  have hN : N ≤ q^2 := by omega
  have hlb : S.card ≤ _root_.Erdos30.h N := card_le_h_of_translate_val_lt S hS a ha
  obtain ⟨A,hA,hsid,hc⟩ := exists_eq_h N
  have hu := card_le_sqrt_add_quarter_of_pos hn hA hsid
  rw [← hc, hcard] at hlb
  let R := (N : ℝ) ^ (4⁻¹ : ℝ)
  have h4 : R^4 = N := by
    unfold R
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have h2 : Real.sqrt N = R^2 := by
    rw [← h4, show R^4 = (R^2)^2 by ring, Real.sqrt_sq (by positivity)]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hs' : R^2 ≤ (q : ℝ) := by
    rw [← h2]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hN⟩
  have hsqrt := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
  have hr : (q : ℝ) - Real.sqrt q ≤ R^2 := by
    rw [h2] at hu
    have hle : (q : ℝ) + 1 ≤ A.card := by exact_mod_cast hlb
    have hR : R ≤ Real.sqrt q := by nlinarith [Real.sqrt_nonneg (q : ℝ)]
    change _ ≤ R^2 + R + 1 at hu
    linarith
  have hp : 0 ≤ (q : ℝ) - Real.sqrt q := by nlinarith
  have hid : N + ((G-L : ℕ) : ℝ) + L = (q : ℝ)^2 + q + 2 := by
    exact_mod_cast (show N + (G-L) + L = q^2+q+2 by omega)
  have hgap : ((G-L : ℕ) : ℝ) ≤ 2*q*Real.sqrt q := by
    have hl' : (2 : ℝ) ≤ L := by exact_mod_cast hl
    nlinarith only [hid, hl', pow_le_pow_left₀ hp hr 2, h4, hsqrt]
  have hsq : (G-L)^2 ≤ 4*q^3 := by
    have hs : ((G-L : ℕ) : ℝ)^2 ≤ 4*(q : ℝ)^3 := by
      apply (pow_le_pow_left₀ (by positivity) hgap 2).trans
      rw [mul_pow, hsqrt]
      exact le_of_eq (by ring)
    exact_mod_cast hs
  apply (Nat.pow_le_pow_left he 2).trans
  rw [mul_pow, mul_comm]
  exact Nat.mul_le_mul_right _ hsq

end ErdosSwarm.Erdos30
