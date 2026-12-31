import ErdosSwarm.Erdos30UniqueGap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Five excluded cyclic gaps in a doubling orbit with an order-seven point

Given the specified two points and the unique-omission covering bound,
we obtain a conditional lower bound for the integer Sidon extremal function.
-/

namespace ErdosSwarm.Erdos30

open Finset

private theorem gap_ne_of_interior {m g h : ℕ} [NeZero m] {S : Finset (ZMod m)}
    (hs : IsSidon (S : Set (ZMod m))) (hg : g ∈ cyclicGaps S)
    {a b c : ZMod m} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hp : 0 < h) (hlt : h < g) (hab : b - a = (h : ZMod m))
    (hac : c - a = (g : ZMod m)) : False := by
  obtain ⟨x, hx, y, hy, hne, hval, hmin⟩ := mem_cyclicGaps_iff.mp hg
  have he : y - x = c - a := by rw [hac, ← hval, ZMod.natCast_zmod_val]
  rcases hs _ hy _ hc _ ha _ hx (sub_eq_sub_iff_add_eq_add.mp he) with heq | heq
  · have hh : (b - x).val = h := by
      rw [← heq.2, hab, ZMod.val_natCast_of_lt (hlt.trans (hval ▸ (y-x).val_lt))]
    have hbx : b ≠ x := sub_ne_zero.mp (ZMod.val_pos.mp (hh.symm ▸ hp))
    exact hlt.not_ge (hh ▸ hmin b hb hbx)
  · exact hne heq.1

variable {n q : ℕ} {S : Finset (ZMod (q^2+q+1))} {R : ZMod (q^2+q+1)}

/-- Five triples with the middle point strictly inside the indicated arc. -/
theorem five_gap_exclusion (hn : q = 2^n) (hq : 4 ≤ q) (h7 : q % 7 = 2)
    (hs : IsSidon (S : Set (ZMod (q^2+q+1)))) (hd : ∀ x ∈ S, 2*x ∈ S)
    (hL : ↑((q^2+q+1)/7 : ℕ) ∈ S) (hr : R ∈ S) (hi : (1-2*q)*R = 1)
    {g : ℕ} (hg : g ∈ cyclicGaps S) (hle : 2*q ≤ g) : 2*q+5 ≤ g := by
  let m := q^2+q+1
  have : NeZero m := ⟨by unfold m; omega⟩
  have hm : (q : ZMod m)^2 + q + 1 = 0 := by
    have e : (↑(q^2+q+1 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    push_cast at e
    exact e
  have mulq (x : ZMod m) (hx : x ∈ S) : q*x ∈ S := by
    have aux (k : ℕ) : (2 : ZMod m)^k*x ∈ S := by
      induction k with
      | zero => simpa using hx
      | succ k ih => rw [pow_succ' (2 : ZMod m) k, mul_assoc]; exact hd _ ih
    rw [show (q : ZMod m) = 2^n by simpa using congrArg (Nat.cast : ℕ → ZMod m) hn]
    exact aux n
  have hqR := mulq R hr
  have h2q := hd _ hqR
  have h2qq := hd _ (mulq _ hqR)
  have h4qq := hd _ h2qq
  have h4 := hd _ (hd _ hr)
  have h8 := hd _ h4
  have h16q := hd _ (hd _ (hd _ h2q))
  have hbase : 2*(q*R) - 2*(2*(q*(q*R))) = ↑(2*q : ℕ) := by
    push_cast
    linear_combination 2*q*hi
  by_contra! hsmall
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hk : k < 5 := by omega
  interval_cases k
  · let j := q/7
    have hqj : q = 7*j+2 := by unfold j; omega
    have hLj : m/7 = 7*j^2+5*j+1 := by
      have he : m = 7*(7*j^2+5*j+1) := by
        unfold m
        rw [hqj]
        ring
      omega
    refine gap_ne_of_interior (h := 12*j+4) hs hg h4qq hL h2q (by omega) (by omega) ?_ hbase
    change (↑(m/7) : ZMod m) - _ = _
    rw [hLj]
    push_cast
    have eq : (q : ZMod m) = 7*j+2 := by
      simpa using congrArg (Nat.cast : ℕ → ZMod m) hqj
    have em : (7 : ZMod m)*(7*j^2+5*j+1) = 0 := by
      rw [eq] at hm
      linear_combination hm
    have cancel {x y : ZMod m} (e : x*(1-2*q) = y*(1-2*q)) : x = y := by
      have e' := congrArg (· * R) e
      rwa [mul_assoc, mul_assoc, hi, mul_one, mul_one] at e'
    apply cancel
    rw [eq] at hi ⊢
    linear_combination -4*(7*j+2)^2*hi - (2*j+1)*em
  · apply gap_ne_of_interior (h := 2*q) hs hg h4qq h2q hr (by omega) (by omega) hbase
    push_cast
    linear_combination (2*q+1)*hi
  · apply gap_ne_of_interior (h := q) hs hg h2qq hqR h4 (by omega) (by omega)
    · linear_combination q*hi
    · push_cast
      linear_combination (2*q+2)*hi + 2*R*hm
  · apply gap_ne_of_interior (h := 2*q-5) hs hg hr h16q h8 (by omega) (by omega)
    · rw [Nat.cast_sub (by omega : 5 ≤ 2*q)]
      push_cast
      linear_combination (2*q-5)*hi + 4*R*hm
    · push_cast
      linear_combination (2*q+3)*hi + 4*R*hm
  · apply gap_ne_of_interior (h := 1) hs hg h2q hr h8 (by omega) (by omega)
    · push_cast
      linear_combination hi
    · push_cast
      linear_combination (2*q+4)*hi + 4*R*hm

/-- Combining the excluded lengths with the covering premise gives a shorter interval. -/
theorem card_le_h_of_five_gaps (hn : q = 2^n) (hq : 4 ≤ q) (h7 : q % 7 = 2)
    (hs : IsSidon (S : Set (ZMod (q^2+q+1)))) (hd : ∀ x ∈ S, 2*x ∈ S)
    (hL : ↑((q^2+q+1)/7 : ℕ) ∈ S) (hr : R ∈ S) (hi : (1-2*q)*R = 1)
    (hk : 2 ≤ S.card) (hcover : ∀ (T : Finset (ZMod (q^2+q+1))) (z : ZMod (q^2+q+1)),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2*q ≤ T.card + 1) :
    S.card ≤ _root_.Erdos30.h (q^2-q-3) := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  have hne : (cyclicGaps S).Nonempty := card_pos.mp (by
    rw [(card_sum_cyclicGaps S hs hk).1]
    omega)
  obtain ⟨g, hg, hmax⟩ := (cyclicGaps S).exists_max_image id hne
  obtain ⟨T, hT, z, hz⟩ := exists_unique_empty_translate S hs hk hg hmax
  have hle := five_gap_exclusion hn hq h7 hs hd hL hr hi hg ((hcover T z hz).trans_eq hT)
  obtain ⟨-, -, t, ht⟩ := cut_of_mem_cyclicGaps hg
  exact card_le_h_of_translate_val_lt S hs t fun x hx => (ht x hx).trans_le (by omega)

end ErdosSwarm.Erdos30
