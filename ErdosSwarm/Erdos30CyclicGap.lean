import ErdosSwarm.Erdos530SidonImage
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith

/-!
# Cutting a cyclic Sidon set at a large gap

The successive clockwise gaps are distinct directed differences. Their sum is the modulus,
so their maximum exceeds the mean by at least half the number of remaining gaps.
This argument was proposed by cx-north-wren in the Erdős #30 discussion (entry 5816).

For odd modulus we also compare gaps before and after doubling (entry 98867).
An even gap of length `2 * d` after doubling forces an original gap of length `d`.
This file establishes the finite gap statements only.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The largest possible sum of `k` distinct integers at most `G` is
`G + (G - 1) + ⋯ + (G - k + 1)`. -/
private theorem sum_distinct_le (s : Finset ℕ) (G : ℕ) (hG : ∀ x ∈ s, x ≤ G) :
    2 * (∑ x ∈ s, x) + s.card * (s.card - 1) ≤ 2 * s.card * G := by
  suffices h : 2 * (∑ x ∈ s, x) + s.card ^ 2 ≤ 2 * s.card * G + s.card by
    have := Nat.le_mul_self s.card
    rw [pow_two] at h
    rw [Nat.mul_sub_one]
    omega
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s hmin ih =>
    have hs (x) (hx : x ∈ s) := hG x (mem_insert_of_mem hx)
    have ha : a ≤ G := hG a (mem_insert_self ..)
    have hsub : s ⊆ Ioc a G := fun x hx => mem_Ioc.mpr ⟨hmin x hx, hs x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ioc] at hc
    have hac : a + s.card ≤ G := by omega
    have hnot : a ∉ s := fun ha => (lt_irrefl a) (hmin a ha)
    rw [sum_insert hnot, card_insert_of_notMem hnot]
    nlinarith only [ih hs, hac]

private theorem val_sub_of_val_lt {m : ℕ} [NeZero m] {x y : ZMod m} (h : x.val < y.val) :
    (x - y).val = m + x.val - y.val := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun he => h.ne (congrArg ZMod.val he.symm))
  rw [← neg_sub y x, ZMod.neg_val, if_neg hne, ZMod.val_sub h.le]
  have := y.val_lt
  omega

/-- For each gap, crossing the last index contributes one turn. Cutting immediately after the
gap leaves every point at clockwise distance at most the length of the complementary arc. -/
private theorem cyclic_gap_bounds {m n : ℕ} [NeZero m] (hn : 0 < n)
    (point : Fin (n + 1) → ZMod m) (horder : StrictMono (fun i => (point i).val))
    (i : Fin (n + 1)) :
    let j := finRotate (n + 1) i
    let g := (point j - point i).val
    0 < g ∧ g + (point i).val = (point j).val + (if i = Fin.last n then m else 0) ∧
      ∀ u, (point u - point j).val + g ≤ m := by
  dsimp only
  by_cases hi : i = Fin.last n
  · subst i
    have hfirst : (point 0).val < (point (Fin.last n)).val :=
      horder (show (0 : Fin (n + 1)) < Fin.last n from hn)
    rw [finRotate_last, if_pos rfl, val_sub_of_val_lt hfirst]
    have hlast := (point (Fin.last n)).val_lt
    refine ⟨by omega, by omega, fun u => ?_⟩
    rw [ZMod.val_sub (horder.monotone (Fin.zero_le u))]
    have hu : (point u).val ≤ (point (Fin.last n)).val := horder.monotone (Fin.le_last u)
    have hzero : (point 0).val ≤ (point u).val := horder.monotone (Fin.zero_le u)
    omega
  · have hij := (lt_finRotate_iff_ne_last i).mpr hi
    have hval : (point i).val < (point (finRotate (n + 1) i)).val := horder hij
    rw [if_neg hi, ZMod.val_sub hval.le]
    refine ⟨by omega, by omega, fun u => ?_⟩
    by_cases hju : finRotate (n + 1) i ≤ u
    · have hle := horder.monotone hju
      rw [ZMod.val_sub hle]
      have := (point u).val_lt
      omega
    · have huj : u < finRotate (n + 1) i := lt_of_not_ge hju
      have hui : u ≤ i := by
        have hnext := coe_finRotate_of_ne_last hi
        change u.val < (finRotate (n + 1) i).val at huj
        change u.val ≤ i.val
        omega
      rw [val_sub_of_val_lt (horder huj)]
      have hbefore : (point u).val ≤ (point i).val := horder.monotone hui
      have hmod := (point (finRotate (n + 1) i)).val_lt
      omega

/-- Positive clockwise distances between consecutive points, with no multiplicities. -/
def cyclicGaps {m : ℕ} (S : Finset (ZMod m)) : Finset ℕ :=
  ((S ×ˢ S).filter fun p =>
    p.2 ≠ p.1 ∧ ∀ c ∈ S, c ≠ p.1 → (p.2 - p.1).val ≤ (c - p.1).val).image
    fun p => (p.2 - p.1).val

theorem mem_cyclicGaps_iff {m : ℕ} {S : Finset (ZMod m)} {g : ℕ} :
    g ∈ cyclicGaps S ↔ ∃ a ∈ S, ∃ b ∈ S, b ≠ a ∧ (b - a).val = g ∧
      ∀ c ∈ S, c ≠ a → g ≤ (c - a).val := by
  constructor
  · intro hg
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hg
    obtain ⟨hab, hne, hmin⟩ := mem_filter.mp hp
    exact ⟨a, (mem_product.mp hab).1, b, (mem_product.mp hab).2, hne, rfl, hmin⟩
  · rintro ⟨a, ha, b, hb, hne, rfl, hmin⟩
    exact mem_image.mpr ⟨(a, b), mem_filter.mpr
      ⟨mem_product.mpr ⟨ha, hb⟩, hne, hmin⟩, rfl⟩

/-- A clockwise arc from a point `a` to `b` has empty interior precisely when cutting at
`b` leaves all points in the complementary closed arc. -/
private theorem gap_iff_cut {m : ℕ} [NeZero m] (S : Finset (ZMod m)) (a b : ZMod m) :
    (∀ c ∈ S, c ≠ a → (b - a).val ≤ (c - a).val) ↔
      ∀ c ∈ S, (c - b).val + (b - a).val ≤ m := by
  have he (c : ZMod m) : c - b = (c - a) - (b - a) := (sub_sub_sub_cancel_right ..).symm
  constructor
  · intro h c hc
    rw [he]
    by_cases hle : (b - a).val ≤ (c - a).val
    · rw [ZMod.val_sub hle, Nat.sub_add_cancel hle]
      exact (c - a).val_lt.le
    · have hca : c = a := by_contra fun hne => hle (h c hc hne)
      rw [val_sub_of_val_lt (lt_of_not_ge hle), hca, sub_self, ZMod.val_zero]
      have := (b - a).val_lt
      omega
  · intro h c hc hca
    by_contra hlt
    have hcut := h c hc
    rw [he, val_sub_of_val_lt (lt_of_not_ge hlt)] at hcut
    have := ZMod.val_pos.mpr (sub_ne_zero.mpr hca)
    omega

/-- Cut at the end of any gap, including a gap crossing zero. -/
theorem cut_of_mem_cyclicGaps {m : ℕ} [NeZero m] {S : Finset (ZMod m)} {g : ℕ}
    (hg : g ∈ cyclicGaps S) :
    0 < g ∧ g < m ∧ ∃ t : ZMod m, ∀ x ∈ S, (x + t).val < m + 1 - g := by
  obtain ⟨a, _, b, _, hne, rfl, hmin⟩ := mem_cyclicGaps_iff.mp hg
  refine ⟨ZMod.val_pos.mpr (sub_ne_zero.mpr hne), ZMod.val_lt _, -b, fun x hx => ?_⟩
  have := (gap_iff_cut S a b).mp hmin x hx
  rw [← sub_eq_add_neg]
  omega

/-- In a cyclic Sidon set of size at least two, different starting points give different
gaps, and the sum of their lengths is one full turn. -/
theorem card_sum_cyclicGaps {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    (cyclicGaps S).card = S.card ∧ ∑ g ∈ cyclicGaps S, g = m := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show S.card ≠ 0 by omega)
  have hnpos : 0 < n := by omega
  let : LinearOrder (ZMod m) := LinearOrder.lift' ZMod.val (ZMod.val_injective m)
  let point := S.orderEmbOfFin hn
  have horder : StrictMono (fun i => (point i).val) := point.strictMono
  have hmem (i) : point i ∈ S := S.orderEmbOfFin_mem hn i
  let next := finRotate (n + 1)
  let gap (i : Fin (n + 1)) := (point (next i) - point i).val
  have hgap := cyclic_gap_bounds hnpos point horder
  have hinj : Function.Injective gap := by
    intro i j hij
    have he := (ZMod.val_injective m) hij
    rcases hS _ (hmem (next i)) _ (hmem (next j)) _ (hmem j) _ (hmem i)
        (sub_eq_sub_iff_add_eq_add.mp he) with h | h
    · exact point.injective h.2.symm
    · have hpos : 0 < gap i := (hgap i).1
      simp [gap, h.1] at hpos
  have hsum : ∑ i, gap i = m := by
    have h := sum_congr (s₁ := univ) rfl (fun i _ => (hgap i).2.1)
    rw [sum_add_distrib, sum_add_distrib,
      Equiv.sum_comp (finRotate (n + 1)) (fun i => (point i).val)] at h
    simpa only [sum_ite_eq', mem_univ, if_true, add_comm (∑ i, (point i).val) m,
      Nat.add_right_cancel_iff] using h
  have hsurj : Set.range point = (S : Set (ZMod m)) := S.range_orderEmbOfFin hn
  have hne (i) : point (next i) ≠ point i :=
    sub_ne_zero.mp (ZMod.val_pos.mp (hgap i).1)
  have hmin (i) : ∀ c ∈ S, c ≠ point i → gap i ≤ (c - point i).val := by
    apply (gap_iff_cut S (point i) (point (next i))).mpr
    intro c hc
    obtain ⟨j, rfl⟩ := hsurj.symm ▸ (show c ∈ (S : Set (ZMod m)) from hc)
    exact (hgap i).2.2 j
  have heq : cyclicGaps S = univ.image gap := by
    ext g
    constructor
    · intro hg
      obtain ⟨a, ha, b, hb, hba, rfl, hab⟩ := mem_cyclicGaps_iff.mp hg
      obtain ⟨i, rfl⟩ := hsurj.symm ▸ (show a ∈ (S : Set (ZMod m)) from ha)
      exact mem_image.mpr ⟨i, mem_univ _, le_antisymm (hmin i b hb hba)
        (hab _ (hmem (next i)) (hne i))⟩
    · intro hg
      obtain ⟨i, _, rfl⟩ := mem_image.mp hg
      exact mem_cyclicGaps_iff.mpr ⟨_, hmem i, _, hmem (next i), hne i, rfl, hmin i⟩
  rw [heq, sum_image hinj.injOn, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin, hn, hsum]
  exact ⟨rfl, rfl⟩

/-- Cutting at the largest gap fits a translate into `[0, L)`. The gap spans `m + 1 - L`
steps and contains `m - L` empty residues strictly between its endpoints. For `k = S.card`,
its length is at least `m/k + (k-1)/2` in real units. -/
theorem exists_translate_val_lt_of_isSidon {m : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : 2 ≤ S.card) :
    ∃ t : ZMod m, ∃ L : ℕ, L ≤ m ∧ (∀ x ∈ S, (x + t).val < L) ∧
      2 * m + S.card * (S.card - 1) ≤ 2 * S.card * (m + 1 - L) := by
  obtain ⟨hcard, hsum⟩ := card_sum_cyclicGaps S hS hk
  have hnonempty : (cyclicGaps S).Nonempty := card_pos.mp (by omega)
  obtain ⟨g, hg, hmax⟩ := (cyclicGaps S).exists_max_image id hnonempty
  obtain ⟨hpos, hlt, t, ht⟩ := cut_of_mem_cyclicGaps hg
  have hbound := sum_distinct_le (cyclicGaps S) g hmax
  rw [hsum, hcard] at hbound
  refine ⟨t, m + 1 - g, by omega, ht, ?_⟩
  rwa [show m + 1 - (m + 1 - g) = g by omega]

/-- Dilation of a cyclic set by two. -/
def doubleSet {m : ℕ} (S : Finset (ZMod m)) : Finset (ZMod m) :=
  S.image fun x => 2 * x

private theorem double_injective {m : ℕ} (hm : Odd m) :
    Function.Injective (fun x : ZMod m => 2 * x) := by
  have h : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
  exact h.mul_right_injective

theorem card_doubleSet {m : ℕ} (hm : Odd m) (S : Finset (ZMod m)) :
    (doubleSet S).card = S.card :=
  card_image_of_injective _ (double_injective hm)

theorem isSidon_doubleSet {m : ℕ} (hm : Odd m) {S : Finset (ZMod m)}
    (hS : IsSidon (S : Set (ZMod m))) : IsSidon (doubleSet S : Set (ZMod m)) := by
  rw [doubleSet, coe_image]
  exact (isSidon_image_iff_of_injective (AddMonoidHom.mulLeft 2) (double_injective hm)).mpr hS

/-- An even gap after doubling comes from a gap of half its length. Odd modulus makes
doubling injective, and any point strictly inside the original arc would map inside
the doubled arc. The reverse implication need not hold. -/
theorem mem_cyclicGaps_of_double {m : ℕ} [NeZero m] (hm : Odd m)
    {S : Finset (ZMod m)} {d : ℕ} (hd : 2 * d ∈ cyclicGaps (doubleSet S)) :
    d ∈ cyclicGaps S := by
  obtain ⟨a', ha', b', hb', hne, hval, hmin⟩ := mem_cyclicGaps_iff.mp hd
  obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hb'
  have hlt : 2 * d < m := hval ▸ ZMod.val_lt _
  have hdiff : b - a = (d : ZMod m) := by
    apply double_injective hm
    simpa [mul_sub] using congrArg (Nat.cast : ℕ → ZMod m) hval
  have hv : (b - a).val = d := hdiff ▸ ZMod.val_natCast_of_lt (by omega)
  refine mem_cyclicGaps_iff.mpr ⟨a, ha, b, hb, fun h => hne (by rw [h]), hv, ?_⟩
  intro c hc hca
  have h := hmin (2 * c) (mem_image_of_mem _ hc) ((double_injective hm).ne hca)
  rw [← mul_sub, two_mul (c - a)] at h
  have := ZMod.val_add_le (c - a) (c - a)
  omega

end ErdosSwarm.Erdos30
