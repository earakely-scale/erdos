import ErdosSwarm.Erdos30CoverHoles
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Minimal

/-!
# A cover and its shift

Suppose every family missing exactly one point needs at least `B` translates.
A minimal cover and any cover omitting one of its translates then have at
least `B + 2` indices between them. Apply this to a minimal subcover and its
shift by a generator. A proper nonempty set of indices cannot be invariant
under that shift.

For the Singer sets of `exists_singer_sidon_cover` one can take `B = 2 * q - 1`.
-/

namespace ErdosSwarm.Erdos30

open Finset

section
variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] {S T U : Finset A}

private theorem hit_of_cover (h : coverHoles S T = ∅) (x : A) : ∃ t ∈ T, x + t ∈ S := by
  by_contra! hh
  exact not_nonempty_iff_eq_empty.mpr h ⟨x, mem_coverHoles.mpr hh⟩

/-- A minimal cover and a second cover missing one of its indices have large union. -/
theorem card_union_of_minimal_cover (hS : IsSidon (S : Set A)) (hk : 2 ≤ S.card) {B : ℕ}
    (hc : ∀ (V : Finset A) (z : A), (∀ x, (∀ t ∈ V, x + t ∉ S) ↔ x = z) → B ≤ V.card)
    (hT : Minimal (fun V => coverHoles S V = ∅) T)
    (hU : coverHoles S U = ∅) (hdiff : ¬ T ⊆ U) :
    B + 2 ≤ (T ∪ U).card := by
  obtain ⟨a, ha, hout⟩ := not_subset.mp hdiff
  let R := T.erase a
  have hn : (coverHoles S R).Nonempty :=
    nonempty_iff_ne_empty.mpr fun h => hT.not_lt h (erase_ssubset ha)
  have hr := coverHoles_bound hS hk hc R hn
  -- Each newly exposed point lies on S − a.
  have on_line (x) (hx : x ∈ coverHoles S R) : x + a ∈ S := by
    obtain ⟨b, hb, hx'⟩ := hit_of_cover hT.prop x
    by_cases he : b = a
    · rwa [← he]
    exact False.elim (mem_coverHoles.mp hx b (mem_erase.mpr ⟨he, hb⟩) hx')
  -- Its covering translate from U is outside T and can hit no other exposed point.
  have extra (x) (hx : x ∈ coverHoles S R) : ∃ b ∈ (T ∪ U) \ T, x + b ∈ S := by
    obtain ⟨b, hb, hx'⟩ := hit_of_cover hU x
    refine ⟨b, mem_sdiff.mpr ⟨mem_union_right _ hb, ?_⟩, hx'⟩
    intro ht
    exact mem_coverHoles.mp hx _ (mem_erase.mpr ⟨fun he => hout (he ▸ hb), ht⟩) hx'
  choose! f hf hg using extra
  have hle : (coverHoles S R).card ≤ ((T ∪ U) \ T).card := by
    apply card_le_card_of_injOn f hf
    intro x hx y hy he
    have hy' : y + f x ∈ S := he.symm ▸ hg y hy
    rcases hS _ (on_line x hx) _ (on_line y hy) _ hy' _ (hg x hx) (by abel) with e | e
    · exact add_right_cancel e.1
    · exact False.elim ((mem_sdiff.mp (hf x hx)).2 ((add_left_cancel e.1) ▸ ha))
  have hcard : R.card + 1 = T.card := card_erase_add_one ha
  have hu := card_sdiff_add_card_eq_card (show T ⊆ T ∪ U from subset_union_left)
  omega

end

variable {m : ℕ} [NeZero m]

private theorem exists_outside_shift (T : Finset (ZMod m)) (hn : T.Nonempty)
    (ht : T.card < m) {d : ZMod m} (hd : IsUnit d) :
    ∃ a ∈ T, a ∉ T.image (· + d) := by
  obtain ⟨z, hz⟩ := hn
  by_contra! h
  have step (n : ℕ) : z - n * d ∈ T := by
    induction n with
    | zero => simpa using hz
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := mem_image.mp (h _ ih)
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub, ← he, add_sub_cancel_right]
      exact hy
  have hall : univ ⊆ T := by
    intro x _
    obtain ⟨u, rfl⟩ := hd
    specialize step ((z - x) * (↑u⁻¹ : ZMod m)).val
    simpa only [ZMod.natCast_zmod_val, mul_assoc, Units.inv_mul, mul_one,
      sub_sub_cancel] using step
  have := card_le_card hall
  rw [card_univ, ZMod.card] at this
  omega

/-- A bound on the union with one generating shift guarantees holes,
and then the one-hole theorem gives their number. -/
theorem coverHoles_of_shift_union {S : Finset (ZMod m)} (hS : IsSidon (S : Set (ZMod m)))
    (hk : 2 ≤ S.card) {B : ℕ}
    (hc : ∀ (U : Finset (ZMod m)) (z : ZMod m),
      (∀ x, (∀ t ∈ U, x + t ∉ S) ↔ x = z) → B ≤ U.card)
    (T : Finset (ZMod m)) {d : ZMod m} (hd : IsUnit d)
    (hb : (T ∪ T.image (· + d)).card ≤ B + 1)
    (hm : (T ∪ T.image (· + d)).card < m) :
    (coverHoles S T).Nonempty ∧ B + 1 ≤ T.card + (coverHoles S T).card := by
  suffices hn : (coverHoles S T).Nonempty from ⟨hn, coverHoles_bound hS hk hc T hn⟩
  by_contra h
  obtain ⟨C, hCT, hC⟩ := exists_minimal_le_of_wellFoundedLT
    (fun V => coverHoles S V = ∅) T (not_nonempty_iff_eq_empty.mp h)
  obtain ⟨t, ht, -⟩ := hit_of_cover hC.prop 0
  have hlt : C.card < m :=
    (card_le_card (show C ⊆ T ∪ T.image (· + d) from
      Subset.trans hCT subset_union_left)).trans_lt hm
  have hshift : coverHoles S (C.image (· + d)) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    obtain ⟨c, hc', hx'⟩ := hit_of_cover hC.prop (x + d)
    rw [add_assoc, add_comm d] at hx'
    exact mem_coverHoles.mp hx _ (mem_image_of_mem (fun t => t + d) hc') hx'
  have hdiff := not_subset.mpr (exists_outside_shift C ⟨t, ht⟩ hlt hd)
  have hlow := card_union_of_minimal_cover hS hk hc hC hshift hdiff
  have hu : C ∪ C.image (· + d) ⊆ T ∪ T.image (· + d) :=
    union_subset_union hCT (image_mono _ hCT)
  exact Nat.not_succ_le_self _ (hlow.trans ((card_le_card hu).trans hb))

end ErdosSwarm.Erdos30
