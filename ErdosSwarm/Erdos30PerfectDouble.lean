import ErdosSwarm.Erdos530SidonSubSelf
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Doubling a perfect difference set of even order

A translate of the doubled set meets the original set by an odd-cardinality
involution. If a translate of the original set contains two doubled points,
it contains all of them, by counting the translates through any missing point.

This is a finite step toward a lower bound for Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset
open scoped Pointwise

variable {m : ℕ} {S : Finset (ZMod m)}

private theorem double_meets_translate (hS : IsSidon (S : Set (ZMod m)))
    (ho : Odd S.card) (hd : ∀ d, ∃ b ∈ S, ∃ c ∈ S, b - c = d) (t : ZMod m) :
    ∃ a ∈ S, 2*a-t ∈ S := by
  by_cases ht : t ∈ S
  · exact ⟨t, ht, by rwa [two_mul, add_sub_cancel_right]⟩
  choose b hb c hc he using fun a => hd (t-a)
  have hswap (a : ZMod m) (ha : a ∈ S) : b (b a) = a := by
    have h : b (b a) - c (b a) = a - c a := by
      rw [he, sub_eq_iff_eq_add.mp (he a)]
      abel
    have hne : b (b a) ≠ c (b a) := by
      intro heq
      exact ht ((sub_eq_zero.mp ((he (b a)).symm.trans (sub_eq_zero.mpr heq))).symm ▸ hb a)
    have hne' : a ≠ c a := sub_ne_zero.mp (h ▸ sub_ne_zero.mpr hne)
    have hp : (b (b a), c (b a)) = (a, c a) :=
      isSidon_iff_injOn_sub.mp hS ⟨hb _, hc _, hne⟩ ⟨ha, hc _, hne'⟩ h
    exact congrArg Prod.fst hp
  by_contra! hn
  have hsum : ∑ _a ∈ S, (1 : ZMod 2) = 0 := by
    refine sum_involution (fun a _ => b a) (fun _ _ => by decide) ?_ (fun a _ => hb a) hswap
    intro a ha _ heq
    have h := he a
    rw [heq] at h
    have heq' : 2*a-t = c a := by rw [two_mul, sub_eq_iff_eq_add.mp h.symm]; abel
    exact hn a ha (heq'.symm ▸ hc a)
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hsum
  exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hsum)

/-- If two doubled points are on a translate, no point of the translate can be
missing from the doubled set. Through such a missing point each double lies on
exactly one translate, and all translates have to be hit. -/
private theorem translate_subset_double (hS : IsSidon (S : Set (ZMod m)))
    (ho : Odd S.card) (hd : ∀ d, ∃ b ∈ S, ∃ c ∈ S, b - c = d)
    {a b z : ZMod m} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (ha' : 2*a-z ∈ S) (hb' : 2*b-z ∈ S) (s : ZMod m) (hs : s ∈ S) :
    ∃ x ∈ S, 2*x-z = s := by
  by_contra! hn
  choose f hf g hg he using fun x => hd (s+z-2*x)
  have unique (x : ZMod m) (hx : x ∈ S) (u : ZMod m) (hu : u ∈ S)
      (hv : 2*x-(s+z-u) ∈ S) : f x = u := by
    have h : f x - g x = u - (2*x-(s+z-u)) := by rw [he]; abel
    have hne : f x ≠ g x := by
      intro heq
      have h₀ := sub_eq_zero.mp ((he x).symm.trans (sub_eq_zero.mpr heq))
      exact hn x hx (sub_eq_iff_eq_add.mpr h₀.symm)
    have hne' : u ≠ 2*x-(s+z-u) := sub_ne_zero.mp (h ▸ sub_ne_zero.mpr hne)
    have hp : (f x, g x) = (u, 2*x-(s+z-u)) :=
      isSidon_iff_injOn_sub.mp hS ⟨hf _, hg _, hne⟩ ⟨hu, hv, hne'⟩ h
    exact congrArg Prod.fst hp
  have hsurj : Set.SurjOn f (S : Set (ZMod m)) S := by
    intro u hu
    obtain ⟨x, hx, hv⟩ := double_meets_translate hS ho hd (s+z-u)
    exact ⟨x, hx, unique x hx u hu hv⟩
  have hi := injOn_of_surjOn_of_card_le f (fun x _ => hf x) hsurj le_rfl
  exact hab (hi ha hb ((unique a ha s hs (by rwa [add_sub_cancel_left])).trans
    (unique b hb s hs (by rwa [add_sub_cancel_left])).symm))

/-- For an even order perfect difference set, doubling is a translation. -/
theorem exists_double_translate {q : ℕ} (hq : 2 ≤ q) (he : Even q)
    (S : Finset (ZMod (q^2+q+1))) (hc : S.card = q+1)
    (hS : IsSidon (S : Set (ZMod (q^2+q+1)))) : ∃ z, ∀ x ∈ S, 2*x-z ∈ S := by
  let m := q^2+q+1
  have : NeZero m := ⟨by unfold m; omega⟩
  have hd (d : ZMod m) : ∃ b ∈ S, ∃ c ∈ S, b-c = d := by
    have hall : S - S = univ := by
      apply eq_univ_of_card
      rw [card_sub_self_of_isSidon hS (card_pos.mp (by omega)), ZMod.card, hc]
      simp only [Nat.add_sub_cancel]
      ring
    exact mem_sub.mp (hall.symm ▸ mem_univ d)
  have ho : Odd S.card := by rw [hc]; exact he.add_one
  have hlt : (univ : Finset (ZMod m)).card < (S ×ˢ S).card := by
    rw [card_univ, ZMod.card, card_product, hc]
    unfold m
    nlinarith
  obtain ⟨⟨a,c⟩, hp, ⟨b,d⟩, hq', hne, h⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to hlt
      (f := fun p => 2*p.1-p.2) (fun _ _ => mem_univ _)
  change 2*a-c = 2*b-d at h
  obtain ⟨ha, hc'⟩ := mem_product.mp hp
  obtain ⟨hb, hd'⟩ := mem_product.mp hq'
  have hab : a ≠ b := fun e => hne (Prod.ext e (sub_right_inj.mp (by rwa [e] at h)))
  let z := 2*a-c
  have hz : Set.SurjOn (fun x => 2*x-z) (S : Set (ZMod m)) S :=
    translate_subset_double hS ho hd ha hb hab (by rwa [sub_sub_cancel])
      (by unfold z; rwa [h, sub_sub_cancel])
  refine ⟨z, ?_⟩
  have hsub : S ⊆ S.image (fun x => 2*x-z) := fun s hs => mem_image.mpr (hz hs)
  have heq := eq_of_subset_of_card_le hsub card_image_le
  intro x hx
  rw [heq]
  exact mem_image_of_mem _ hx

end ErdosSwarm.Erdos30
