import ErdosSwarm.Erdos530BoxSpan
import ErdosSwarm.Erdos530DigitLevel
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Typical affine spans in the eight-digit box

Consider an ordered tuple of `k` rows in `{0, …, 7}^r`. If its columns include
both unit and sevenfold unit vectors in each row direction, those columns
recover the coefficients of every affine combination. Over the prime field
of order `p > max 49 k`, a combination lying in the digit box can only be
one of the original rows. Counting tuples that miss a required column gives
a uniform estimate for dense subsets and every maximizing squared-norm level.
-/

namespace ErdosSwarm.Erdos530DigitTuple

open Finset Filter
open scoped Topology

variable {k r p : ℕ}

/-- A column with digit `d` in row `i` and zero in the other rows. -/
def axisWord (i : Fin k) (d : Fin 8) (j : Fin k) : Fin 8 :=
  if j = i then d else 0

/-- Each row has a unit column and a sevenfold unit column. -/
def HasAxisColumns (a : Fin k → Fin r → Fin 8) : Prop :=
  ∀ i, ∀ d ∈ ({1, 7} : Finset (Fin 8)), axisWord i d ∈ univ.image (Function.swap a)

instance (a : Fin k → Fin r → Fin 8) : Decidable (HasAxisColumns a) :=
  inferInstanceAs (Decidable (∀ i, ∀ d ∈ ({1, 7} : Finset (Fin 8)),
    axisWord i d ∈ univ.image (Function.swap a)))

/-- The vector over the prime field represented by one row of digits. -/
def modRow (p : ℕ) (row : Fin r → Fin 8) (c : Fin r) : ZMod p :=
  (row c).val

private theorem sum_at_axis {a : Fin k → Fin r → Fin 8} {i : Fin k} {d : Fin 8}
    {c : Fin r} (hc : Function.swap a c = axisWord i d) (s : Finset (Fin k))
    (hi : i ∈ s) (w : Fin k → ZMod p) :
    (∑ j ∈ s, w j • modRow p (a j)) c = w i * (d.val : ZMod p) := by
  rw [Finset.sum_apply, sum_eq_single_of_mem i hi]
  · have h : a i c = d := by simpa [Function.swap, axisWord] using congrFun hc i
    simp [modRow, h]
  · intro j _ hji
    have h : a j c = 0 := by simpa [Function.swap, axisWord, hji] using congrFun hc j
    simp [modRow, h]

/-- The unit columns already witness linear independence, hence affine
independence, after reduction to the prime field. -/
theorem affineIndependent_of_hasAxisColumns [Fact p.Prime] {a : Fin k → Fin r → Fin 8}
    (ha : HasAxisColumns a) : AffineIndependent (ZMod p) (fun i => modRow p (a i)) := by
  apply LinearIndependent.affineIndependent
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  obtain ⟨c, _, hc⟩ := mem_image.mp (ha i 1 (by simp))
  have he := sum_at_axis hc univ (mem_univ i) w
  rw [hw] at he
  simpa using he.symm

private theorem weight_eq_zero_or_one [Fact p.Prime] (hp : 49 < p) {w : ZMod p}
    (hsmall : w.val < 8) (hseven : (w * 7).val < 8) : w = 0 ∨ w = 1 := by
  have h7 : (7 : ZMod p).val = 7 := ZMod.val_natCast_of_lt (by omega : 7 < p)
  rw [ZMod.val_mul_of_lt (by rw [h7]; omega), h7] at hseven
  have hw : w.val = 0 ∨ w.val = 1 := by omega
  rw [← ZMod.natCast_zmod_val w]
  rcases hw with h | h <;> simp [h]

/-- At a prime above both 49 and the number of rows, a modular digit vector
belongs to the affine span of a tuple with the specified columns exactly
when it is one of its rows. The box point may come from outside the sample. -/
theorem mem_affineSpan_iff_of_hasAxisColumns [Fact p.Prime] (hp : 49 < p) (hk : k < p)
    {a : Fin k → Fin r → Fin 8} (ha : HasAxisColumns a) {x : Fin r → ZMod p}
    (hx : ∀ c, (x c).val < 8) :
    x ∈ affineSpan (ZMod p) (Set.range fun i => modRow p (a i)) ↔
      x ∈ Set.range fun i => modRow p (a i) := by
  refine ⟨?_, fun h => subset_affineSpan _ _ h⟩
  intro hspan
  obtain ⟨s, w, hw, hcomb⟩ := eq_affineCombination_of_mem_affineSpan hspan
  rw [s.affineCombination_eq_linear_combination _ _ hw] at hcomb
  have hweight (i) (hi : i ∈ s) : w i = 0 ∨ w i = 1 := by
    have hcoord (d : Fin 8) (hd : d ∈ ({1, 7} : Finset (Fin 8))) :
        (w i * (d.val : ZMod p)).val < 8 := by
      obtain ⟨c, _, hc⟩ := mem_image.mp (ha i d hd)
      rw [← sum_at_axis hc s hi w, ← hcomb]
      exact hx c
    apply weight_eq_zero_or_one hp
    · simpa using hcoord 1 (by simp)
    · exact hcoord 7 (by simp)
  let ones := s.filter fun i => w i = 1
  have hcard : (ones.card : ZMod p) = 1 := by
    calc (ones.card : ZMod p) = ∑ i ∈ s, if w i = 1 then 1 else 0 := by simp [ones]
      _ = ∑ i ∈ s, w i := sum_congr rfl fun i hi => by rcases hweight i hi with h | h <;> simp [h]
      _ = 1 := hw
  have hlt : ones.card < p := lt_of_le_of_lt (by simpa using card_le_univ ones) hk
  have hone : ones.card = 1 := by
    simpa [ZMod.val_natCast_of_lt hlt, ZMod.val_one'' (by omega : p ≠ 1)] using
      congrArg ZMod.val hcard
  obtain ⟨i, hi⟩ := card_eq_one.mp hone
  have himem : i ∈ ones := hi ▸ mem_singleton_self i
  obtain ⟨his, hwi⟩ := mem_filter.mp himem
  refine ⟨i, ?_⟩
  rw [hcomb, sum_eq_single_of_mem i his, hwi, one_smul]
  intro j hj hji
  have hjout : j ∉ ones := by simp [hi, hji]
  have hwj : w j = 0 := (hweight j hj).resolve_right fun h => hjout (mem_filter.mpr ⟨hj, h⟩)
  rw [hwj, zero_smul]

/-- Intersecting the affine span with the image of the whole digit box
recovers exactly the set of defining rows. -/
theorem affineSpan_inter_box_eq [Fact p.Prime] (hp : 49 < p) (hk : k < p)
    {a : Fin k → Fin r → Fin 8} (ha : HasAxisColumns a) :
    (affineSpan (ZMod p) (Set.range fun i => modRow p (a i)) : Set (Fin r → ZMod p)) ∩
      Set.range (modRow p) = Set.range fun i => modRow p (a i) := by
  ext x
  constructor
  · rintro ⟨hspan, row, rfl⟩
    apply (mem_affineSpan_iff_of_hasAxisColumns hp hk ha ?_).mp hspan
    intro c
    change ((row c).val : ZMod p).val < 8
    rw [ZMod.val_natCast_of_lt ((row c).isLt.trans (by omega : 8 < p))]
    exact (row c).isLt
  · rintro ⟨i, rfl⟩
    exact ⟨subset_affineSpan _ _ (Set.mem_range_self i), ⟨a i, rfl⟩⟩

/-- Ordered tuples from `X` that omit at least one of the required columns. -/
def exceptionalTuples (k : ℕ) (X : Finset (Fin r → Fin 8)) :
    Finset (Fin k → Fin r → Fin 8) :=
  (Fintype.piFinset fun _ : Fin k => X).filter fun a => ¬ HasAxisColumns a

/-- Transposition gives exactly one choice from the other `8^k − 1` words
in each coordinate when the specified column is absent. -/
theorem card_omit_column (w : Fin k → Fin 8) :
    (univ.filter fun a : Fin k → Fin r → Fin 8 => w ∉ univ.image (Function.swap a)).card =
      (8 ^ k - 1) ^ r := by
  calc
    _ = (Fintype.piFinset fun _ : Fin r => univ.erase w).card := by
      apply card_nbij' Function.swap Function.swap _ _ (fun _ _ => rfl) (fun _ _ => rfl)
      · intro a ha
        apply Fintype.mem_piFinset.mpr
        intro c
        apply mem_erase.mpr
        exact ⟨fun h => (mem_filter.mp ha).2 (mem_image.mpr ⟨c, mem_univ c, h⟩), mem_univ _⟩
      · intro b hb
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rintro h
        obtain ⟨c, _, hc⟩ := mem_image.mp h
        exact (mem_erase.mp (Fintype.mem_piFinset.mp hb c)).1 hc
    _ = _ := by simp [card_erase_of_mem]

/-- A union bound over the two required column words per row. The same
absolute bound applies to tuples in every subset of the digit box. -/
theorem card_exceptionalTuples_le (k : ℕ) (X : Finset (Fin r → Fin 8)) :
    (exceptionalTuples k X).card ≤ 2 * k * (8 ^ k - 1) ^ r := by
  let labels := (univ : Finset (Fin k)) ×ˢ ({1, 7} : Finset (Fin 8))
  let missing (t : Fin k × Fin 8) := univ.filter fun a : Fin k → Fin r → Fin 8 =>
    axisWord t.1 t.2 ∉ univ.image (Function.swap a)
  have hcover : exceptionalTuples k X ⊆ labels.biUnion missing := by
    intro a ha
    by_contra hout
    apply (mem_filter.mp ha).2
    intro i d hd
    by_contra hmiss
    exact hout (mem_biUnion.mpr ⟨(i, d), mem_product.mpr ⟨mem_univ _, hd⟩,
      mem_filter.mpr ⟨mem_univ _, hmiss⟩⟩)
  calc
    _ ≤ (labels.biUnion missing).card := card_le_card hcover
    _ ≤ ∑ t ∈ labels, (missing t).card := card_biUnion_le
    _ = ∑ _t ∈ labels, (8 ^ k - 1) ^ r := sum_congr rfl fun t _ => card_omit_column _
    _ = _ := by simp [labels, card_product, mul_comm k 2]

private theorem missing_word_ratio (k : ℕ) :
    ((8 ^ k - 1 : ℕ) : ℝ) / (8 : ℝ) ^ k = 1 - 1 / (8 : ℝ) ^ k := by
  have hbase : 1 ≤ (8 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hbase, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, sub_div,
    div_self (by positivity)]

/-- With density at least `1/M` in the full box, this finite bound for the
fraction of exceptional ordered tuples depends only on `M`, `k` and `r`. -/
theorem exceptional_fraction_le (k M : ℕ) (X : Finset (Fin r → Fin 8))
    (hX : 8 ^ r ≤ M * X.card) :
    (exceptionalTuples k X).card / (X.card : ℝ) ^ k ≤
      2 * k * (M : ℝ) ^ k * (1 - 1 / (8 : ℝ) ^ k) ^ r := by
  have hpos : 0 < X.card := by
    by_contra! h
    simp [show X.card = 0 by omega] at hX
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hpos
  have hratio : (8 : ℝ) ^ r / X.card ≤ M := by
    apply (div_le_iff₀ hXpos).2
    exact_mod_cast hX
  have hcount : ((exceptionalTuples k X).card : ℝ) ≤
      2 * k * ((8 ^ k - 1 : ℕ) : ℝ) ^ r := by exact_mod_cast card_exceptionalTuples_le k X
  calc
    _ ≤ 2 * k * ((8 ^ k - 1 : ℕ) : ℝ) ^ r / (X.card : ℝ) ^ k :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = 2 * k * (1 - 1 / (8 : ℝ) ^ k) ^ r * ((8 : ℝ) ^ r / X.card) ^ k := by
      rw [← missing_word_ratio]
      simp only [div_pow, ← pow_mul, Nat.mul_comm k r]
      field_simp
    _ ≤ 2 * k * (1 - 1 / (8 : ℝ) ^ k) ^ r * (M : ℝ) ^ k := by
      rw [← missing_word_ratio]
      gcongr
    _ = _ := by ring

/-- The explicit upper bound tends to zero for polynomial density loss
`M = C r^m + b`. In particular one can take `M = 49r+1`. -/
theorem tendsto_exceptional_fraction_bound (k C m b : ℕ) :
    Tendsto (fun r : ℕ => 2 * k * ((C * r ^ m + b : ℕ) : ℝ) ^ k *
      (1 - 1 / (8 : ℝ) ^ k) ^ r) atTop (𝓝 0) := by
  let q := 1 - 1 / (8 : ℝ) ^ k
  have hq : 0 ≤ q := by dsimp [q]; rw [← missing_word_ratio]; positivity
  have hq' : q < 1 := by dsimp [q]; exact sub_lt_self _ (by positivity)
  have hlim : Tendsto (fun r : ℕ => (2 * k * (C + b) ^ k : ℝ) * ((r : ℝ) ^ (m * k) * q ^ r))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one (m * k) hq hq').const_mul
      (2 * k * (C + b) ^ k : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun r => by
    change 0 ≤ 2 * k * ((C * r ^ m + b : ℕ) : ℝ) ^ k * q ^ r
    positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hpow : 1 ≤ (r : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hr)
  have hpoly : C * (r : ℝ) ^ m + b ≤ (C + b) * (r : ℝ) ^ m := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg b) hpow)
  calc
    _ ≤ 2 * k * ((C + b) * (r : ℝ) ^ m) ^ k * q ^ r := by push_cast; gcongr
    _ = _ := by rw [mul_pow, ← pow_mul]; ring

/-- For fixed tuple length and polynomial density loss, a single dimension
threshold controls the exceptional fraction in every eligible subset.
The fraction uses all ordered tuples, with replacement. -/
theorem eventually_exceptional_fraction_lt (k C m b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ X : Finset (Fin r → Fin 8), 8 ^ r ≤ (C * r ^ m + b) * X.card →
      (exceptionalTuples k X).card / (X.card : ℝ) ^ k < ε := by
  filter_upwards [(tendsto_exceptional_fraction_bound k C m b).eventually_lt_const hε] with r hr
  exact fun X hX => (exceptional_fraction_le k _ X hX).trans_lt hr

/-- The digit vectors whose base-16 encodings make up `digitLevel r t`. -/
def levelRows (r t : ℕ) : Finset (Fin r → Fin 8) :=
  univ.filter fun row => ∑ c, (row c).val ^ 2 = t

/-- Reading the coordinates as digits preserves the cardinality of the
accepted base-16 level. -/
theorem card_levelRows (r t : ℕ) :
    (levelRows r t).card = (Erdos530DigitLevel.digitLevel r t).card := by
  rw [Erdos530DigitLevel.card_digitLevel]
  apply card_bij (fun row _ c => (row c).val)
  · intro row hrow
    exact mem_filter.mpr ⟨Behrend.mem_box.mpr fun c => (row c).isLt, (mem_filter.mp hrow).2⟩
  · intro row _ row' _ h
    exact funext fun c => Fin.ext (congrFun h c)
  · intro v hv
    have hbox := Behrend.mem_box.mp (Behrend.sphere_subset_box hv)
    exact ⟨fun c => ⟨v c, hbox c⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩, rfl⟩

/-- One dimension threshold applies to every largest squared-norm level,
including ties. -/
theorem eventually_exceptional_fraction_lt_of_max_digitLevel (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ t, (∀ s, (Erdos530DigitLevel.digitLevel r s).card ≤
        (Erdos530DigitLevel.digitLevel r t).card) →
      (exceptionalTuples k (levelRows r t)).card / ((levelRows r t).card : ℝ) ^ k < ε := by
  filter_upwards [eventually_exceptional_fraction_lt k 49 1 1 hε] with r hfrac
  intro t hmax
  apply hfrac
  obtain ⟨s, _, _, hs⟩ := Erdos530DigitLevel.exists_max_digitLevel r
  rw [pow_one, card_levelRows]
  exact hs.trans (Nat.mul_le_mul_left _ (hmax s))

end ErdosSwarm.Erdos530DigitTuple
