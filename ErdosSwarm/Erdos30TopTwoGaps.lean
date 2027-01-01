import ErdosSwarm.Erdos30CoverHoles
import ErdosSwarm.Erdos30GapWindows
import ErdosSwarm.Erdos30RuzsaGap
import ErdosSwarm.Erdos530SidonSubSelf
import ErdosSwarm.Singer

/-!
# Sum of the two largest Singer gaps

Take a window as long as the second largest gap. Only the largest gap
contributes holes. If there are at least three, three consecutive holes
rule out containment in a translate of a Sidon set. The stronger of the
two cover bounds then applies.
-/

namespace ErdosSwarm.Erdos30

open Finset
open scoped Pointwise

/-- If G is a gap and every other gap is at most H < G, then G + H ≥ 4q − 2. -/
theorem top_two_gaps_bound {q : ℕ} (hq : 2 ≤ q) (S : Finset (ZMod (q^2+q+1)))
    (hk : S.card = q+1) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hc : ∀ (T : Finset (ZMod (q^2+q+1))) (z : ZMod (q^2+q+1)),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2*q ≤ T.card + 1)
    {G H : ℕ} (hG : G ∈ cyclicGaps S) (hlt : H < G)
    (hH : ∀ g ∈ cyclicGaps S, g ≠ G → g ≤ H) :
    4*q ≤ G + H + 2 := by
  let m := q^2+q+1
  have : NeZero m := ⟨by unfold m; omega⟩
  have : Fact (1 < m) := ⟨by unfold m; omega⟩
  have hs : 2 ≤ S.card := by omega
  let T := (Ioc 0 H).image (Nat.cast : ℕ → ZMod m)
  have hT : T.card ≤ H := card_image_le.trans (by simp)
  have hwindow : coverHoles S T = gapWindows S H := by
    ext x
    rw [mem_coverHoles, gapWindows, mem_filter, and_iff_right (mem_univ _)]
    exact forall_mem_image
  have hcount : (coverHoles S T).card = G-H := by
    rw [hwindow, card_gapWindows S H hS hs, sum_eq_single_of_mem G hG]
    exact fun g hg hne => Nat.sub_eq_zero_of_le (hH g hg hne)
  have hb (U : Finset (ZMod m)) (z : ZMod m)
      (hz : ∀ x, (∀ t ∈ U, x + t ∉ S) ↔ x = z) : 2*q-1 ≤ U.card := by
    have := hc U z hz
    omega
  by_cases hshort : G ≤ H + 2
  · have := coverHoles_bound hS hs hb T (card_pos.mp (by omega))
    omega
  have hd (d : ZMod m) : ∃ a ∈ S, ∃ b ∈ S, a - b = d := by
    have hall : S - S = univ := by
      apply eq_univ_of_card
      rw [card_sub_self_of_isSidon hS (card_pos.mp (by omega)), ZMod.card, hk]
      simp only [Nat.add_sub_cancel]
      ring
    exact mem_sub.mp (hall.symm ▸ mem_univ d)
  obtain ⟨a, ha, b, hb', hba, he, hmin⟩ := mem_cyclicGaps_iff.mp hG
  have hnc (t : ZMod m) : ∃ x ∈ coverHoles S T, x + t ∉ S := by
    by_contra! hall
    have hm (j : ℕ) (hj : j ≤ 2) : a + (j : ZMod m) + t ∈ S := by
      apply hall
      rw [hwindow]
      exact (mem_gapWindows_iff S H hs _).mpr
        ⟨a, ha, b, hb', hba, by rwa [he], j, by omega, rfl⟩
    have h0 : a+t ∈ S := by simpa using hm 0 (by decide)
    have h1 : a+1+t ∈ S := by simpa using hm 1 (by decide)
    have h2 : a+2+t ∈ S := by simpa using hm 2 (by decide)
    have hne : a+t ≠ a+1+t := by simp
    rcases hS _ h0 _ h1 _ h2 _ h1 (by ring) with h | h <;> exact hne h.1
  have := coverHoles_bound_of_noncollinear hS hs hd hb T hnc
  omega

/-- A small second gap forces a longer cut at the first gap. -/
theorem cut_of_small_second_gap {q : ℕ} (hq : 2 ≤ q) (S : Finset (ZMod (q^2+q+1)))
    (hk : S.card = q+1) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hc : ∀ (T : Finset (ZMod (q^2+q+1))) (z : ZMod (q^2+q+1)),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2*q ≤ T.card + 1)
    {G H k : ℕ} (hG : G ∈ cyclicGaps S) (hlt : H < G)
    (hH : ∀ g ∈ cyclicGaps S, g ≠ G → g ≤ H) (hsmall : H + k + 2 ≤ 2*q) :
    q+1 ≤ _root_.Erdos30.h (q^2-q+2-k) := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  have h := top_two_gaps_bound hq S hk hS hc hG hlt hH
  obtain ⟨-, -, t, ht⟩ := cut_of_mem_cyclicGaps hG
  rw [← hk]
  exact card_le_h_of_translate_val_lt S hS t fun x hx => (ht x hx).trans_le (by omega)

/-- For each prime power there is a Singer set whose two largest gaps
have sum at least 4q − 2. -/
theorem exists_singer_top_two_gaps (q : ℕ) (hq : IsPrimePow q) :
    ∃ S : Finset (ZMod (q^2+q+1)), S.card = q+1 ∧ IsSidon (S : Set (ZMod (q^2+q+1))) ∧
      ∃ G ∈ cyclicGaps S, ∃ H ∈ cyclicGaps S, H < G ∧
        (∀ g ∈ cyclicGaps S, g ≠ G → g ≤ H) ∧ 4*q ≤ G + H + 2 := by
  have hq2 : 2 ≤ q := hq.one_lt
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  obtain ⟨S, hk, hS, hc⟩ := exists_singer_sidon_cover q hq
  have hcard := (card_sum_cyclicGaps S hS (by omega)).1
  obtain ⟨G, hG, hmax⟩ := (cyclicGaps S).exists_max_image id (card_pos.mp (by omega))
  have := card_erase_add_one hG
  obtain ⟨H, hH, hnext⟩ := ((cyclicGaps S).erase G).exists_max_image id (card_pos.mp (by omega))
  obtain ⟨hne, hH⟩ := mem_erase.mp hH
  have hlt : H < G := lt_of_le_of_ne (hmax H hH) hne
  have hall (g) (hg : g ∈ cyclicGaps S) (hne : g ≠ G) : g ≤ H :=
    hnext g (mem_erase.mpr ⟨hne, hg⟩)
  exact ⟨S, hk, hS, G, hG, H, hH, hlt, hall, top_two_gaps_bound hq2 S hk hS hc hG hlt hall⟩

end ErdosSwarm.Erdos30
