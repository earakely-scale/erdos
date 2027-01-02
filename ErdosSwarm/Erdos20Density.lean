import ErdosSwarm.Erdos20Sampling
import ErdosSwarm.Erdos20Amplification

/-!
# An exact probability formulation of the sunflower conjecture

Independent products square the witness probability and double the rank,
so the factor depending only on k in the sampling estimate disappears.
Conversely the uniform law on a free family counts just the constant tuples.
The equivalence preserves the base and does not establish its existence.
-/

namespace ErdosSwarm.Erdos20

open Finset Filter
open _root_.Erdos20 (f)
open scoped Classical

variable {I α : Type} [Fintype I] {n k C : ℕ}

omit [Fintype I] in
private theorem pair_tuple (A : I → Set α) (x : Fin k → I × I) :
    FlowerTuple (fun i => Set.sumEquiv.symm (A (x i).1, A (x i).2)) ↔
      FlowerTuple (fun i => A (x i).1) ∧ FlowerTuple (fun i => A (x i).2) := by
  constructor
  · rintro ⟨R, h⟩
    have both (i j) (ne : i ≠ j) :
        (A (x i).1 ∩ A (x j).1, A (x i).2 ∩ A (x j).2) = Set.sumEquiv R := by
      rw [← h i j ne]
      apply Set.sumEquiv.symm.injective
      rw [OrderIso.symm_apply_apply]
      exact map_inf Set.sumEquiv.symm (A (x i).1, A (x i).2) (A (x j).1, A (x j).2)
    exact ⟨⟨_, fun i j ne => congrArg Prod.fst (both i j ne)⟩,
      ⟨_, fun i j ne => congrArg Prod.snd (both i j ne)⟩⟩
  · rintro ⟨⟨R, hr⟩, ⟨S, hs⟩⟩
    refine ⟨Set.sumEquiv.symm (R, S), fun i j ne => ?_⟩
    rw [← hr i j ne, ← hs i j ne]
    exact (map_inf Set.sumEquiv.symm (A (x i).1, A (x i).2)
      (A (x j).1, A (x j).2)).symm

/-- Tag the two coordinates separately so that intersections project exactly. -/
theorem flowerMass_square (A : I → Set α) (w : I → ℝ) (k : ℕ) :
    flowerMass k (fun i : I × I => Set.sumEquiv.symm (A i.1, A i.2))
      (fun i => w i.1 * w i.2) = flowerMass k A w ^ 2 := by
  unfold flowerMass
  rw [sq, Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => I))
  intro x
  change (if FlowerTuple (fun i => Set.sumEquiv.symm (A (x i).1, A (x i).2))
      then ∏ i, w (x i).1 * w (x i).2 else 0) =
    (if FlowerTuple (fun i => A (x i).1) then ∏ i, w (x i).1 else 0) *
    (if FlowerTuple (fun i => A (x i).2) then ∏ i, w (x i).2 else 0)
  rw [pair_tuple, prod_mul_distrib]
  split_ifs <;> simp_all

/-- A probability inequality at all positive ranks for one fixed base. -/
def FlowerDensity (k C : ℕ) : Prop :=
  ∀ n ≥ 1, ∀ (I α : Type) [Fintype I] (A : I → Set α), (∀ i, (A i).ncard = n) →
    ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
      1 ≤ ((C : ℝ) ^ n) ^ (k - 1) * flowerMass k A w

private theorem iterated_sampling (hk : 2 ≤ k) (hC : 1 ≤ C)
    (h : ∀ d ≥ 1, f d k ≤ C ^ d + 1) (t : ℕ)
    (hn : 1 ≤ n) (A : I → Set α) (hu : ∀ i, (A i).ncard = n)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    1 ≤ (k : ℝ) ^ k * (((C : ℝ) ^ n) ^ (k - 1) * flowerMass k A w) ^ (2 ^ t) := by
  induction t generalizing I α n with
  | zero =>
    rw [pow_zero, pow_one, ← mul_assoc]
    exact_mod_cast one_le_mul_flowerMass hn hk (Nat.one_le_pow n C hC) (h n hn) A hu w hw hs
  | succ t ih =>
    let B (i : I × I) := Set.sumEquiv.symm (A i.1, A i.2)
    let v (i : I × I) := w i.1 * w i.2
    have fin (i) := Set.finite_of_ncard_pos (show 0 < (A i).ncard by rw [hu]; exact hn)
    have hb (i) : (B i).ncard = n + n := by
      unfold B
      rw [Set.sumEquiv_symm_apply, Set.ncard_union_eq Set.disjoint_image_inl_image_inr
        ((fin i.1).image _) ((fin i.2).image _), Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_image_of_injective _ Sum.inr_injective, hu, hu]
    have hv : ∑ i, v i = 1 := by
      rw [Fintype.sum_prod_type]
      unfold v
      rw [← Fintype.sum_mul_sum, hs, one_mul]
    have hp := ih (by omega : 1 ≤ n + n) B hb v (fun i => mul_nonneg (hw i.1) (hw i.2)) hv
    rw [show flowerMass k B v = _ from flowerMass_square A w k, pow_add,
      ← sq, pow_right_comm _ 2 (k - 1), ← mul_pow, ← pow_mul, ← pow_succ'] at hp
    exact hp

/-- Tensor powers absorb the entire sampling loss. -/
theorem density_of_f_le (hk : 2 ≤ k) (hC : 1 ≤ C)
    (h : ∀ n ≥ 1, f n k ≤ C ^ n + 1) : FlowerDensity k C := by
  intro n hn I α _ A hu w hw hs
  by_contra! hsmall
  have h0 := mul_nonneg (show (0 : ℝ) ≤ ((C : ℝ) ^ n) ^ (k - 1) by positivity)
    (flowerMass_nonneg hw k A)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 hsmall).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  obtain ⟨t, ht'⟩ := ((ht.const_mul ((k : ℝ) ^ k)).eventually_lt_const
    (show (k : ℝ) ^ k * 0 < 1 by simp)).exists
  exact ht'.not_ge (iterated_sampling hk hC h t hn A hu w hw hs)

private theorem constant_of_free (hn : 1 ≤ n) {F : Set (Set α)}
    (hu : ∀ A ∈ F, A.ncard = n) (hf : ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S)
    (x : Fin k → F) (hx : FlowerTuple (Subtype.val ∘ x)) : ∃ A, x = fun _ => A := by
  obtain ⟨R, hR⟩ := hx
  by_cases hinj : Function.Injective x
  · exfalso
    apply hf
    refine ⟨Set.range (Subtype.val ∘ x), Set.range_subset_iff.mpr (fun i => (x i).property),
      ?_, R, ?_⟩
    · rw [Set.ncard_range_of_injective (Subtype.val_injective.comp hinj)]
      simp
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ne
      exact hR i j (fun e => ne (by rw [e]))
  unfold Function.Injective at hinj
  push Not at hinj
  obtain ⟨i, j, eq, ne⟩ := hinj
  have core : (x i).val = R := by simpa [Function.comp_def, ← eq] using hR i j ne
  refine ⟨x i, funext fun l => ?_⟩
  by_cases e : i = l
  · rw [e]
  symm
  apply Subtype.ext
  apply Set.eq_of_subset_of_ncard_le
  · rw [core, ← hR i l e]
    exact Set.inter_subset_right
  · rw [hu _ (x l).property, hu _ (x i).property]
  · exact Set.finite_of_ncard_pos ((show 0 < n from hn).trans_eq (hu _ (x l).property).symm)

/-- Only the diagonal remains for a free family, even with nonuniform weights. -/
theorem flowerMass_of_free (hn : 1 ≤ n) (hk : 2 ≤ k) {F : Set (Set α)} [Fintype F]
    (hu : ∀ A ∈ F, A.ncard = n) (hf : ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S)
    (w : F → ℝ) : flowerMass k Subtype.val w = ∑ A, w A ^ k := by
  unfold flowerMass
  rw [← sum_filter]
  symm
  apply sum_bij (fun A _ _ => A)
  · intro A _
    exact mem_filter.mpr ⟨mem_univ _, A.val, fun _ _ _ => Set.inter_self _⟩
  · intro A _ B _ e
    exact congrFun e ⟨0, by omega⟩
  · intro x hx
    obtain ⟨A, rfl⟩ := constant_of_free hn hu hf x (mem_filter.mp hx).2
    exact ⟨A, mem_univ _, rfl⟩
  · intro A _
    simp [drawWeight]

/-- No change in the base is needed in either direction. -/
theorem f_le_pow_add_one_iff_density (hk : 2 ≤ k) (hC : 1 ≤ C) :
    (∀ n ≥ 1, f n k ≤ C ^ n + 1) ↔ FlowerDensity k C := by
  refine ⟨density_of_f_le hk hC, ?_⟩
  intro h n hn
  by_contra! hbig
  obtain ⟨α, F, hu, hc, hf⟩ := (lt_f_iff_exists_sunflower_free hn hk).mp hbig
  have hpos : 0 < F.ncard := by omega
  let := (Set.finite_of_ncard_pos hpos).fintype
  have hp : 0 < (F.ncard : ℝ) := by exact_mod_cast hpos
  let w := fun _ : F => (F.ncard : ℝ)⁻¹
  have hs : ∑ i, w i = 1 := by
    rw [sum_const, card_univ, Set.fintypeCard_eq_ncard, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  have b := h n hn F α Subtype.val (fun i => hu _ i.property) w
    (fun _ => inv_nonneg.mpr hp.le) hs
  unfold w at b
  rw [flowerMass_of_free hn hk hu hf, sum_const, card_univ,
    Set.fintypeCard_eq_ncard, nsmul_eq_mul] at b
  have cancel : (F.ncard : ℝ) * ((F.ncard : ℝ)⁻¹) ^ k =
      ((F.ncard : ℝ) ^ (k - 1))⁻¹ := by
    rw [← inv_pow, show ((F.ncard : ℝ)⁻¹) ^ k =
      (F.ncard : ℝ)⁻¹ * ((F.ncard : ℝ)⁻¹) ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)], ← mul_assoc, mul_inv_cancel₀ hp.ne',
      one_mul]
  rw [cancel, ← div_eq_mul_inv, one_le_div (by positivity),
    pow_le_pow_iff_left₀ hp.le (by positivity) (by omega)] at b
  have : F.ncard ≤ C ^ n := by exact_mod_cast b
  omega

/-- The fixed-petal conjecture as an inequality for independent samples. -/
theorem erdos_20_iff_density :
    (type_of% @_root_.Erdos20.erdos_20) ↔
      ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ FlowerDensity k C := by
  rw [erdos_20_iff_frequently_f_le_pow_add_one]
  apply forall_congr'
  intro k
  apply forall_congr'
  intro hk
  apply exists_congr
  intro C
  exact and_congr_right fun hC =>
    (frequently_f_le_pow_add_one_iff hk hC).trans (f_le_pow_add_one_iff_density hk hC)

end ErdosSwarm.Erdos20
