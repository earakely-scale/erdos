import ErdosSwarm.Erdos955MovingTargets
import ErdosSwarm.Erdos955SmallOutputs
import ErdosSwarm.Erdos955SparseBlocks

/-!
# Finite targets and full fibres for Erdős problem 955

The density-zero preimage conjecture is equivalent to a uniform bound on the
number of inputs whose outputs lie in a small finite set. It is also equivalent
to a uniform bound on the number of inputs in large fibres of the aliquot sum.
In both bounds the cutoff for the inputs is inclusive and the outputs are unrestricted.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology

/-- At each sufficiently large cutoff, every finite target of size at most
`δ * X` catches at most `η * X` positive inputs up to and including `X`. -/
def FiniteTargetBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ B : Finset ℕ,
    (B.card : ℝ) ≤ δ * X → (((Ioc 0 X).filter fun n => s n ∈ B).card : ℝ) ≤ η * X

/-- For each tolerance, one fixed threshold controls the number of inputs
belonging to fibres larger than that threshold. -/
def HeavyFiberBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ᶠ X : ℕ in atTop,
    (((Ioc 0 X).filter fun n => K < aliquotFiberCard X (s n)).card : ℝ) ≤ η * X

/-- A small upper density bounds the count through the inclusive endpoint `C * X`.
For positive `X`, the strict cutoff `C * X + 1` is at most `(C + 1) * X`. -/
theorem eventually_card_below_linear_le_of_upperDensity_lt {A : Set ℕ}
    {C : ℕ} (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) (hA : A.upperDensity < δ / (C + 1 : ℝ)) :
    ∀ᶠ X : ℕ in atTop, (((range (C * X + 1)).filter (· ∈ A)).card : ℝ) ≤ δ * X := by
  have hlim : Tendsto (fun X : ℕ => C * X + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun X => (Nat.le_mul_of_pos_left X hC).trans
      (Nat.le_succ _)) tendsto_id
  have hpos : 0 < (C : ℝ) + 1 := by positivity
  filter_upwards [hlim.eventually (eventually_lt_of_limsup_lt hA
    (isBoundedUnder_of ⟨1, A.partialDensity_le_one Set.univ⟩)),
    eventually_gt_atTop (0 : ℕ)] with X hd hX
  change A.partialDensity Set.univ (C * X + 1) < δ / (C + 1 : ℝ) at hd
  rw [partialDensity_eq_filter] at hd
  calc
    _ ≤ δ / (C + 1 : ℝ) * ↑(C * X + 1) :=
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < ↑(C * X + 1))).mp hd).le
    _ ≤ δ / (C + 1 : ℝ) * (((C : ℝ) + 1) * X) := by
      apply mul_le_mul_of_nonneg_left _ (div_pos hδ hpos).le
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add le_rfl (by exact_mod_cast hX : 1 ≤ (X : ℝ))
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hpos.ne']

private theorem eventually_card_below_linear_le {A : Set ℕ} (hA : A.HasDensity 0)
    {C : ℕ} (hC : 0 < C) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (((range (C * X + 1)).filter (· ∈ A)).card : ℝ) ≤ δ * X :=
  eventually_card_below_linear_le_of_upperDensity_lt hC hδ
    (hA.limsup_eq.trans_lt (div_pos hδ (by positivity)))

private theorem finiteTargetBound_of_erdos_955 (h : type_of% @_root_.Erdos955.erdos_955) :
    FiniteTargetBound := by
  intro η hη
  obtain ⟨D, hD, houtside⟩ := exists_multiplier_card_aliquot_outside_le (half_pos hη)
  by_contra hnone
  -- A failure at scale 1 / (D * 2^k) gives a block of the required size.
  have hfail (k : ℕ) : ∃ᶠ X : ℕ in atTop, ∃ B : Finset ℕ,
      B.card * (D * 2 ^ k) ≤ X ∧ η * X < (((Ioc 0 X).filter fun n => s n ∈ B).card : ℝ) := by
    let M := D * 2 ^ k
    have hM : (0 : ℝ) < M := by
      dsimp [M]
      positivity
    have hf := not_eventually.mp (fun he => hnone ⟨(M : ℝ)⁻¹, inv_pos.mpr hM, he⟩)
    refine hf.mono fun X hX => ?_
    push Not at hX
    obtain ⟨B, hsize, hcount⟩ := hX
    refine ⟨B, ?_, hcount⟩
    rw [← div_eq_inv_mul] at hsize
    exact_mod_cast (le_div_iff₀ hM).mp hsize
  obtain ⟨X, hmono, hwitness⟩ := extraction_forall_of_frequently hfail
  choose B hsize hcount using hwitness
  let F (k : ℕ) := (B k).filter fun a => X k < D * a
  have hsparse (k : ℕ) (a : ℕ) (ha : a ∈ F k) : 2 ^ k * (F k).card ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      D * (2 ^ k * (F k).card) ≤ D * (2 ^ k * (B k).card) :=
        Nat.mul_le_mul_left D (Nat.mul_le_mul_left _ (card_filter_le ..))
      _ = (B k).card * (D * 2 ^ k) := by ring
      _ ≤ X k := hsize k
      _ ≤ D * a := (mem_filter.mp ha).2.le
  let A := ⋃ k, (F k : Set ℕ)
  have hpre : {n | s n ∈ A}.HasDensity 0 := h A (hasDensity_zero_iUnion_sparse_blocks hsparse)
  have hin : ∀ᶠ x : ℕ in atTop,
      (((range (x + 1)).filter fun n => s n ∈ A).card : ℝ) ≤ η / 2 * x := by
    simpa only [one_mul, Set.mem_ofPred_eq] using
      eventually_card_below_linear_le hpre (C := 1) Nat.one_pos (half_pos hη)
  obtain ⟨k, htail, hinside⟩ := (hmono.tendsto_atTop.eventually (houtside.and hin)).exists
  -- Every hit either lies in the lower output tail or has its output in the union.
  have hsub : (Ioc 0 (X k)).filter (fun n => s n ∈ B k) ⊆
      (Ioc 0 (X k)).filter (fun n => D * s n ≤ X k ∨ D * X k < s n) ∪
        (range (X k + 1)).filter (fun n => s n ∈ A) := by
    intro n hn
    obtain ⟨hnX, hnB⟩ := mem_filter.mp hn
    by_cases hlo : D * s n ≤ X k
    · exact mem_union_left _ (mem_filter.mpr ⟨hnX, Or.inl hlo⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (mem_Ioc.mp hnX).2), Set.mem_iUnion.mpr
          ⟨k, mem_filter.mpr ⟨hnB, lt_of_not_ge hlo⟩⟩⟩)
  have hle := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hsub).trans (card_union_le ..))
  rw [Nat.cast_add] at hle
  linarith [hcount k]

private theorem erdos_955_of_finiteTargetBound (h : FiniteTargetBound) :
    type_of% @_root_.Erdos955.erdos_955 := by
  intro A hA
  apply preimage_hasDensity_zero_of_truncated_counts
  intro C hC
  refine tendsto_order.2 ⟨fun a ha => .of_forall (fun X => ha.trans_le (by positivity)), ?_⟩
  intro η hη
  obtain ⟨δ, hδ, huniform⟩ := h (η / 2) (half_pos hη)
  filter_upwards [huniform, eventually_card_below_linear_le hA hC hδ,
    eventually_gt_atTop (0 : ℕ)] with X huniformX hsize hX
  let B := (range (C * X + 1)).filter (· ∈ A)
  -- The truncated count uses inputs below X. Its output condition excludes input zero.
  have hsub : (range X).filter (fun n => 1 < s n ∧ s n < C * X + 1 ∧ s n ∈ A) ⊆
      (Ioc 0 X).filter (fun n => s n ∈ B) := by
    intro n hn
    obtain ⟨hnX, hlarge, hcut, hnA⟩ := mem_filter.mp hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero fun he => by
      subst n
      exact (by decide : ¬ 1 < s 0) hlarge
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnpos, (mem_range.mp hnX).le⟩,
      mem_filter.mpr ⟨mem_range.mpr hcut, hnA⟩⟩
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hX : (0 : ℝ) < X)).mpr
    ((Nat.cast_le.mpr (card_le_card hsub)).trans (huniformX B hsize))).trans_lt (half_lt_self hη)

/-- The Erdős–Granville–Pomerance–Spiro conjecture is equivalent to uniform
control of preimages of arbitrary small finite targets. -/
theorem erdos_955_iff_finiteTargetBound :
    (type_of% @_root_.Erdos955.erdos_955) ↔ FiniteTargetBound :=
  ⟨finiteTargetBound_of_erdos_955, erdos_955_of_finiteTargetBound⟩

private theorem heavyFiberBound_of_finiteTargetBound (h : FiniteTargetBound) : HeavyFiberBound := by
  intro η hη
  obtain ⟨δ, hδ, huniform⟩ := h η hη
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hinv : ((K : ℝ) + 1)⁻¹ ≤ δ := by
    rw [← one_div, div_le_iff₀ (by positivity)]
    nlinarith [(div_lt_iff₀ hδ).mp hK]
  refine ⟨K, ?_⟩
  filter_upwards [huniform] with X hX
  let B := ((Ioc 0 X).image s).filter fun a => K < aliquotFiberCard X a
  have hmass : B.card * (K + 1) ≤ X := calc
    _ = ∑ _ ∈ B, (K + 1) := by simp
    _ ≤ ∑ a ∈ B, aliquotFiberCard X a := sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ = ((Ioc 0 X).filter fun n => s n ∈ B).card := sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ X := by
      simpa only [Nat.card_Ioc, Nat.sub_zero] using (card_filter_le (Ioc 0 X) (fun n => s n ∈ B))
  have hsize : (B.card : ℝ) ≤ δ * X := calc
    _ ≤ (X : ℝ) / (K + 1 : ℝ) := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hmass)
    _ ≤ δ * X := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg X)
  have heq : (Ioc 0 X).filter (fun n => K < aliquotFiberCard X (s n)) =
      (Ioc 0 X).filter (fun n => s n ∈ B) :=
    filter_congr fun n hn => by simp [B, mem_image_of_mem s hn]
  rw [heq]
  exact hX B hsize

private theorem card_preimage_le_heavy_add (X K : ℕ) (B : Finset ℕ) :
    ((Ioc 0 X).filter fun n => s n ∈ B).card ≤
      ((Ioc 0 X).filter fun n => K < aliquotFiberCard X (s n)).card + B.card * K := by
  let L := B.filter fun a => aliquotFiberCard X a ≤ K
  have hlight : ((Ioc 0 X).filter fun n => s n ∈ L).card ≤ B.card * K := calc
    _ = ∑ a ∈ L, aliquotFiberCard X a := (sum_card_fiberwise_eq_card_filter _ _ _).symm
    _ ≤ ∑ _ ∈ L, K := sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ = L.card * K := by simp
    _ ≤ B.card * K := Nat.mul_le_mul_right K (card_filter_le ..)
  have hsub : (Ioc 0 X).filter (fun n => s n ∈ B) ⊆
      (Ioc 0 X).filter (fun n => K < aliquotFiberCard X (s n)) ∪
        (Ioc 0 X).filter (fun n => s n ∈ L) := by
    intro n hn
    obtain ⟨hnX, hnB⟩ := mem_filter.mp hn
    rcases lt_or_ge K (aliquotFiberCard X (s n)) with hh | hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hnX, hh⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnX, mem_filter.mpr ⟨hnB, hl⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hlight _))

private theorem finiteTargetBound_of_heavyFiberBound (h : HeavyFiberBound) : FiniteTargetBound := by
  intro η hη
  obtain ⟨K, hK⟩ := h (η / 2) (half_pos hη)
  have hpos : 0 < (K : ℝ) + 1 := by positivity
  refine ⟨η / 2 / (K + 1 : ℝ), div_pos (half_pos hη) hpos, ?_⟩
  filter_upwards [hK] with X hheavy
  intro B hB
  have hlight : (B.card : ℝ) * K ≤ η / 2 * X := calc
    _ ≤ (B.card : ℝ) * ((K : ℝ) + 1) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
    _ ≤ (η / 2 / (K + 1 : ℝ) * X) * (K + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hB hpos.le
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hpos.ne']
  have hle := (Nat.cast_le (α := ℝ)).mpr (card_preimage_le_heavy_add X K B)
  rw [Nat.cast_add, Nat.cast_mul] at hle
  linarith

/-- The conjecture is equivalent to having arbitrarily few inputs in full
fibres larger than a fixed threshold chosen before the input cutoff. -/
theorem erdos_955_iff_heavyFiberBound :
    (type_of% @_root_.Erdos955.erdos_955) ↔ HeavyFiberBound :=
  erdos_955_iff_finiteTargetBound.trans
    ⟨heavyFiberBound_of_finiteTargetBound, finiteTargetBound_of_heavyFiberBound⟩

end ErdosSwarm.Erdos955
