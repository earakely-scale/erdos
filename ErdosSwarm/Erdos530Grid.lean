import ErdosSwarm.Erdos530Label
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Affine grid counts for Erdős Problem 530

Two distinct inputs give independent, uniform residues over the finite grid of affine maps.
The bin counts control how many grid points retain an input or cause a pair to collide.
-/

namespace ErdosSwarm.Erdos530

open Finset

/-- At two distinct inputs, the ordered evaluations of an affine map determine its coefficients. -/
noncomputable def affinePairEquiv {P : ℕ} [Fact P.Prime] {a b : ZMod P} (hab : a ≠ b) :
    (ZMod P × ZMod P) ≃ (ZMod P × ZMod P) := by
  refine Equiv.ofBijective (fun q => (q.1 * a + q.2, q.1 * b + q.2)) ?_
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have ha := congrArg Prod.fst h
  have hb := congrArg Prod.snd h
  change x.1 * a + x.2 = y.1 * a + y.2 at ha
  change x.1 * b + x.2 = y.1 * b + y.2 at hb
  have hmul : (x.1 - y.1) * (a - b) = 0 := by linear_combination ha - hb
  have hj := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hab))
  exact Prod.ext hj (by simpa [hj] using ha)

@[simp] theorem affinePairEquiv_apply {P : ℕ} [Fact P.Prime] {a b : ZMod P}
    (hab : a ≠ b) (q : ZMod P × ZMod P) :
    affinePairEquiv hab q = (q.1 * a + q.2, q.1 * b + q.2) := rfl

theorem affinePair_bijective {P : ℕ} [Fact P.Prime] {a b : ZMod P} (hab : a ≠ b) :
    Function.Bijective (fun q : ZMod P × ZMod P => (q.1 * a + q.2, q.1 * b + q.2)) :=
  (affinePairEquiv hab).bijective

/-- The half-cell with index `i`. The even indices are the retained half-cells. -/
def gridBin (P m i : ℕ) [NeZero P] : Finset (ZMod P) :=
  univ.filter fun x => 2 * m * x.val / P = i

private theorem div_eq_iff_mem_Ico_ceil {P k r i : ℕ} (hP : 0 < P) (hk : 0 < k) :
    k * r / P = i ↔
      r ∈ Ico ⌈(i : ℝ) * P / k⌉₊ ⌈((i : ℝ) + 1) * P / k⌉₊ := by
  rw [Nat.div_eq_iff hP, mem_Ico, Nat.ceil_le, Nat.lt_ceil,
    div_le_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k),
    lt_div_iff₀ (by exact_mod_cast hk : (0 : ℝ) < k)]
  rw [mul_comm (r : ℝ), mul_comm (i : ℝ), mul_comm ((i : ℝ) + 1)]
  norm_cast
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm P i]
  omega

/-- An exact bin count from the two endpoints of the corresponding interval. -/
theorem gridBin_card_eq {P m i : ℕ} [NeZero P] (hm : 0 < m) (hi : i < 2 * m) :
    (gridBin P m i).card =
      ⌈((i : ℝ) + 1) * P / (2 * m)⌉₊ - ⌈(i : ℝ) * P / (2 * m)⌉₊ := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hk : 0 < 2 * m := by omega
  have hkR : (0 : ℝ) < 2 * m := by positivity
  have hupper : ⌈((i : ℝ) + 1) * P / (2 * m)⌉₊ ≤ P := by
    rw [Nat.ceil_le, div_le_iff₀ hkR]
    have hiR : (i : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hi
    calc
      ((i : ℝ) + 1) * P ≤ (2 * m) * P := by gcongr
      _ = P * (2 * m) := mul_comm _ _
  let valEmbedding : ZMod P ↪ ℕ := ⟨ZMod.val, ZMod.val_injective P⟩
  rw [← card_map valEmbedding, ← Nat.card_Ico]
  congr 1
  ext r
  rw [mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.val ∈ _
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (div_eq_iff_mem_Ico_ceil hP hk).mp (show 2 * m * x.val / P = i from (mem_filter.mp hx).2)
  · intro hr
    have hrP : r < P := (mem_Ico.mp hr).2.trans_le hupper
    have hval : (r : ZMod P).val = r := ZMod.val_natCast_of_lt hrP
    refine ⟨(r : ZMod P), mem_filter.mpr ⟨mem_univ _, ?_⟩, hval⟩
    rw [hval]
    apply (div_eq_iff_mem_Ico_ceil hP hk).mpr
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hr

/-- Each of the `2 * m` half-cells has size within one of `P / (2 * m)`. -/
theorem gridBin_card_bounds {P m i : ℕ} [NeZero P] (hm : 0 < m) (hi : i < 2 * m) :
    (P : ℝ) / (2 * m) - 1 ≤ (gridBin P m i).card ∧
      ((gridBin P m i).card : ℝ) ≤ (P : ℝ) / (2 * m) + 1 := by
  let l : ℝ := (i : ℝ) * P / (2 * m)
  let u : ℝ := ((i : ℝ) + 1) * P / (2 * m)
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hwidth : u - l = (P : ℝ) / (2 * m) := by dsimp [u, l]; ring
  have hceil : ⌈l⌉₊ ≤ ⌈u⌉₊ := Nat.ceil_mono (by linarith [show 0 ≤ (P : ℝ) / (2 * m) by positivity])
  have hcard : (gridBin P m i).card = ⌈u⌉₊ - ⌈l⌉₊ := gridBin_card_eq hm hi
  rw [hcard, Nat.cast_sub hceil, ← hwidth]
  constructor
  · linarith [Nat.le_ceil u, Nat.ceil_lt_add_one hl]
  · linarith [Nat.le_ceil l, Nat.ceil_lt_add_one hu]

private theorem binIndex_lt {P k : ℕ} [NeZero P] (hk : 0 < k) (x : ZMod P) :
    k * x.val / P < k := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne P))]
  exact Nat.mul_lt_mul_of_pos_left x.val_lt hk

private theorem mem_even_gridBin_iff {P m i : ℕ} [NeZero P] (hm : 0 < m) (hi : i < m)
    (x : ZMod P) :
    x ∈ gridBin P m (2 * i) ↔ gridRetained m x ∧ gridLabel m x = (i : ZMod m) := by
  have hdivide : (2 * m * x.val / P) / 2 = m * x.val / P := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm P 2, Nat.mul_assoc,
      Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  have hlabel : gridLabel m x = (i : ZMod m) ↔ m * x.val / P = i := by
    constructor
    · intro h
      simpa [gridLabel, ZMod.val_natCast_of_lt (binIndex_lt hm x),
        ZMod.val_natCast_of_lt hi] using congrArg ZMod.val h
    · intro h
      simp [gridLabel, h]
  simp only [gridBin, mem_filter, mem_univ, true_and, hlabel, gridRetained, ← hdivide]
  rw [even_iff_exists_two_mul]
  constructor
  · intro h
    exact ⟨⟨i, h⟩, by omega⟩
  · rintro ⟨⟨j, hj⟩, hdiv⟩
    omega

private theorem card_filter_comp_equiv {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ α) (s : Finset α) :
    (univ.filter fun q => e q ∈ s).card = s.card := by
  have h : univ.filter (fun q => e q ∈ s) = s.map e.symm.toEmbedding := by
    ext q
    simp
  rw [h, card_map]

/-- The affine grid points at which the evaluation of `a` is retained. -/
noncomputable def gridRetaining {P : ℕ} [NeZero P] (m : ℕ) (a : ZMod P) :
    Finset (ZMod P × ZMod P) := by
  classical
  exact univ.filter fun q => gridRetained m (q.1 * a + q.2)

/-- The affine grid points retaining both inputs and assigning them the same label. -/
noncomputable def gridColliding {P : ℕ} [NeZero P] (m : ℕ) (a b : ZMod P) :
    Finset (ZMod P × ZMod P) := by
  classical
  exact univ.filter fun q =>
    gridRetained m (q.1 * a + q.2) ∧ gridRetained m (q.1 * b + q.2) ∧
      gridLabel m (q.1 * a + q.2) = gridLabel m (q.1 * b + q.2)

@[simp] theorem mem_gridRetaining {P : ℕ} [NeZero P] {m : ℕ} {a : ZMod P}
    {q : ZMod P × ZMod P} :
    q ∈ gridRetaining m a ↔ gridRetained m (q.1 * a + q.2) := by
  simp [gridRetaining]

@[simp] theorem mem_gridColliding {P : ℕ} [NeZero P] {m : ℕ} {a b : ZMod P}
    {q : ZMod P × ZMod P} :
    q ∈ gridColliding m a b ↔
      gridRetained m (q.1 * a + q.2) ∧ gridRetained m (q.1 * b + q.2) ∧
        gridLabel m (q.1 * a + q.2) = gridLabel m (q.1 * b + q.2) := by
  simp [gridColliding]

/-- The number of affine grid points retaining a fixed input. -/
theorem gridRetaining_card_lower {P m : ℕ} [Fact P.Prime] (hm : 0 < m) (a : ZMod P) :
    (P : ℝ)^2 * (1 / 2 - (m : ℝ) / P) ≤ (gridRetaining m a).card := by
  classical
  have hab : a ≠ a + 1 := by simp
  let bins := (range m).biUnion (fun i => gridBin P m (2 * i))
  have hdisj : (↑(range m) : Set ℕ).PairwiseDisjoint (fun i => gridBin P m (2 * i)) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun x hi hj => hij ?_
    simp only [gridBin, mem_filter, mem_univ, true_and] at hi hj
    omega
  have hsub : univ.filter (fun q => affinePairEquiv hab q ∈ bins ×ˢ (univ : Finset (ZMod P))) ⊆
      gridRetaining m a := by
    intro q hq
    simp only [mem_filter, mem_univ, true_and, affinePairEquiv_apply, mem_product, bins,
      mem_biUnion] at hq
    obtain ⟨⟨i, hi, hx⟩, _⟩ := hq
    simpa only [mem_gridRetaining] using ((mem_even_gridBin_iff hm (mem_range.mp hi) _).mp hx).1
  have hcard := card_mono hsub
  rw [card_filter_comp_equiv, card_product, card_univ, ZMod.card, show bins.card = _ from
    card_biUnion hdisj] at hcard
  have hsum : (m : ℝ) * ((P : ℝ) / (2 * m) - 1) ≤
      ∑ i ∈ range m, ((gridBin P m (2 * i)).card : ℝ) := by
    calc
      _ = ∑ _i ∈ range m, ((P : ℝ) / (2 * m) - 1) := by simp [nsmul_eq_mul, mul_sub]
      _ ≤ _ := sum_le_sum fun i hi => (gridBin_card_bounds hm (by
        have := mem_range.mp hi
        omega)).1
  have hP : (P : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc
    (P : ℝ)^2 * (1 / 2 - (m : ℝ) / P) =
        (m * ((P : ℝ) / (2 * m) - 1)) * P := by field_simp
    _ ≤ (∑ i ∈ range m, ((gridBin P m (2 * i)).card : ℝ)) * P := by gcongr
    _ ≤ (gridRetaining m a).card := by
      rw [← Nat.cast_sum, ← Nat.cast_mul]
      exact Nat.cast_le.mpr hcard

/-- The number of affine grid points retaining two distinct inputs with the same label. -/
theorem gridColliding_card_upper {P m : ℕ} [Fact P.Prime] (hm : 0 < m)
    {a b : ZMod P} (hab : a ≠ b) :
    ((gridColliding m a b).card : ℝ) ≤
      (P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2 := by
  classical
  let pairs := (range m).biUnion (fun i => gridBin P m (2 * i) ×ˢ gridBin P m (2 * i))
  have hsub : gridColliding m a b ⊆ univ.filter (fun q => affinePairEquiv hab q ∈ pairs) := by
    intro q hq
    rw [mem_gridColliding] at hq
    simp only [mem_filter, mem_univ, true_and, affinePairEquiv_apply, pairs, mem_biUnion,
      mem_product]
    let i := m * (q.1 * a + q.2).val / P
    have hi : i < m := binIndex_lt hm _
    have hlabel : gridLabel m (q.1 * a + q.2) = (i : ZMod m) := rfl
    exact ⟨i, mem_range.mpr hi, (mem_even_gridBin_iff hm hi _).mpr ⟨hq.1, hlabel⟩,
      (mem_even_gridBin_iff hm hi _).mpr ⟨hq.2.1, hq.2.2.symm.trans hlabel⟩⟩
  have hcard := card_mono hsub
  rw [card_filter_comp_equiv] at hcard
  have hpair : pairs.card ≤ ∑ i ∈ range m, (gridBin P m (2 * i)).card^2 := by
    simpa only [pairs, card_product, pow_two] using
      (card_biUnion_le (s := range m) (t := fun i => gridBin P m (2 * i) ×ˢ gridBin P m (2 * i)))
  have hsum : (∑ i ∈ range m, ((gridBin P m (2 * i)).card : ℝ)^2) ≤
      (m : ℝ) * ((P : ℝ) / (2 * m) + 1)^2 := by
    calc
      _ ≤ ∑ _i ∈ range m, ((P : ℝ) / (2 * m) + 1)^2 := by
        apply sum_le_sum
        intro i hi
        have hib : 2 * i < 2 * m := by
          have := mem_range.mp hi
          omega
        gcongr
        exact (gridBin_card_bounds hm hib).2
      _ = _ := by simp [nsmul_eq_mul]
  have hP : (P : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne P
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc
    ((gridColliding m a b).card : ℝ) ≤
        ∑ i ∈ range m, ((gridBin P m (2 * i)).card : ℝ)^2 := by
      simp_rw [← Nat.cast_pow, ← Nat.cast_sum]
      exact Nat.cast_le.mpr (hcard.trans hpair)
    _ ≤ (m : ℝ) * ((P : ℝ) / (2 * m) + 1)^2 := hsum
    _ = (P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2 := by field_simp

end ErdosSwarm.Erdos530
