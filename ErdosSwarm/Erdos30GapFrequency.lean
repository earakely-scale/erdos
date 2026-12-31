import ErdosSwarm.Erdos30CyclicGap

/-!
# Gap frequencies of a cyclic set over its unit dilates

For `S : Finset (ZMod m)` let `gapFrequency S d` be the number of units `u` such that `d` is a
gap of the dilate `u * S`. We prove that `gapFrequency S (a * d) ≤ gapFrequency S d` for `a`
coprime to `m`, and compute the sum and the first moment of the frequencies of a Sidon set.

The statements were proposed by cx-north-wren for Erdős #30 (task t-1af2502023). They are finite
inputs only: no bound for `Erdos30.h` is proved here, and Problem 30 stays open.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The dilate of a cyclic set by a unit. -/
def dilate {m : ℕ} (u : (ZMod m)ˣ) (S : Finset (ZMod m)) : Finset (ZMod m) :=
  S.image fun x => (u : ZMod m) * x

theorem card_dilate {m : ℕ} (u : (ZMod m)ˣ) (S : Finset (ZMod m)) :
    (dilate u S).card = S.card :=
  card_image_of_injective _ u.isUnit.mul_right_injective

theorem isSidon_dilate {m : ℕ} (u : (ZMod m)ˣ) {S : Finset (ZMod m)}
    (hS : IsSidon (S : Set (ZMod m))) : IsSidon (dilate u S : Set (ZMod m)) := by
  rw [dilate, coe_image]
  exact (isSidon_image_iff_of_injective (AddMonoidHom.mulLeft (u : ZMod m))
    u.isUnit.mul_right_injective).mpr hS

theorem dilate_mul {m : ℕ} (u v : (ZMod m)ˣ) (S : Finset (ZMod m)) :
    dilate (u * v) S = dilate u (dilate v S) := by
  simp only [dilate, image_image, Function.comp_def, Units.val_mul, mul_assoc]

/-- The number of units `u` for which `d` is a gap of the dilate of `S` by `u`. -/
def gapFrequency {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (d : ℕ) : ℕ :=
  (univ.filter fun u : (ZMod m)ˣ => d ∈ cyclicGaps (dilate u S)).card

/-- A gap `a * d` after multiplication by `a` coprime to the modulus comes from a gap `d`.
This generalizes `mem_cyclicGaps_of_double`, and `a` may exceed the modulus. -/
theorem mem_cyclicGaps_of_mul {m a : ℕ} [NeZero m] (ha : a.Coprime m)
    {S : Finset (ZMod m)} {d : ℕ}
    (hd : a * d ∈ cyclicGaps (S.image fun x => (a : ZMod m) * x)) : d ∈ cyclicGaps S := by
  have hinj : Function.Injective (fun x : ZMod m => (a : ZMod m) * x) :=
    ((ZMod.isUnit_iff_coprime a m).mpr ha).mul_right_injective
  obtain ⟨hpos, hlt, -⟩ := cut_of_mem_cyclicGaps hd
  have ha0 : 0 < a := Nat.pos_of_mul_pos_right hpos
  obtain ⟨x', hx', y', hy', hne, hval, hmin⟩ := mem_cyclicGaps_iff.mp hd
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
  have hdiff : y - x = (d : ZMod m) := by
    apply hinj
    simpa [mul_sub] using congrArg (Nat.cast : ℕ → ZMod m) hval
  have hv : (y - x).val = d :=
    hdiff ▸ ZMod.val_natCast_of_lt ((Nat.le_mul_of_pos_left d ha0).trans_lt hlt)
  refine mem_cyclicGaps_iff.mpr ⟨x, hx, y, hy, fun h => hne (by rw [h]), hv, ?_⟩
  intro c hc hcx
  have h := hmin (a * c) (mem_image_of_mem _ hc) (hinj.ne hcx)
  have hle : ((a : ZMod m) * (c - x)).val ≤ a * (c - x).val := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    exact Nat.mod_le _ _
  rw [← mul_sub] at h
  exact Nat.le_of_mul_le_mul_left (h.trans hle) ha0

/-- **Gap frequencies decrease under multiplication by integers coprime to the modulus.** -/
theorem gapFrequency_mul_le {m a : ℕ} [NeZero m] (ha : a.Coprime m)
    (S : Finset (ZMod m)) (d : ℕ) : gapFrequency S (a * d) ≤ gapFrequency S d := by
  let v := ZMod.unitOfCoprime a ha
  refine card_le_card_of_injOn (fun u => v⁻¹ * u) (fun u hu => ?_)
    (mul_right_injective v⁻¹).injOn
  have h := (mem_filter.mp (mem_coe.mp hu)).2
  rw [← mul_inv_cancel_left v u, dilate_mul] at h
  exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, mem_cyclicGaps_of_mul ha h⟩)

/-- Exchange of sums: a weighted sum of frequencies is a sum over all dilates. -/
private theorem sum_mul_gapFrequency {m G : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hG : ∀ u : (ZMod m)ˣ, ∀ g ∈ cyclicGaps (dilate u S), g ≤ G) (w : ℕ → ℕ) :
    ∑ d ∈ range (G + 1), w d * gapFrequency S d =
      ∑ u : (ZMod m)ˣ, ∑ d ∈ cyclicGaps (dilate u S), w d := by
  simp only [gapFrequency, card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_filter]
  refine sum_congr (Finset.ext fun d => ?_) fun _ _ => rfl
  rw [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hG u d h), h⟩⟩

/-- The frequencies of a Sidon set add up to the number of units times its size. -/
theorem sum_gapFrequency {m G : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card)
    (hG : ∀ u : (ZMod m)ˣ, ∀ g ∈ cyclicGaps (dilate u S), g ≤ G) :
    ∑ d ∈ range (G + 1), gapFrequency S d = Fintype.card (ZMod m)ˣ * S.card := by
  have h := sum_mul_gapFrequency S hG fun _ => 1
  simp only [one_mul, ← card_eq_sum_ones] at h
  rw [h, sum_congr rfl fun u _ => (card_sum_cyclicGaps (dilate u S) (isSidon_dilate u hS)
    (by rwa [card_dilate])).1.trans (card_dilate u S), sum_const, card_univ, smul_eq_mul]

/-- The first moment of the frequencies of a Sidon set is the number of units times the
modulus. -/
theorem sum_mul_gapFrequency_eq {m G : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card)
    (hG : ∀ u : (ZMod m)ˣ, ∀ g ∈ cyclicGaps (dilate u S), g ≤ G) :
    ∑ d ∈ range (G + 1), d * gapFrequency S d = Fintype.card (ZMod m)ˣ * m := by
  rw [sum_mul_gapFrequency S hG fun d => d, sum_congr rfl fun u _ => (card_sum_cyclicGaps
    (dilate u S) (isSidon_dilate u hS) (by rwa [card_dilate])).2, sum_const, card_univ,
    smul_eq_mul]

end ErdosSwarm.Erdos30
