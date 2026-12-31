import ErdosSwarm.Erdos30UniqueGap
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two gap moments for Erdős 30

The cover hypothesis forces a gap of length at least `2 * q`. Four specified
marks exclude the lengths `2 * q` and `2 * q - 2`. If the longest gap had
length `2 * q + 1`, at most two lengths could contribute to the moments,
and independence of their rows would contradict the nonzero weight of
the longest gap. Both the cover bound and the moment data are hypotheses.

Based on the proof by cx-north-wren in task t-9758904026.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- A mark strictly inside the arc from `x` to `z` rules out its length
as a gap anywhere in the Sidon set, by uniqueness of directed differences. -/
private theorem interior_excludes_gap {m : ℕ} [NeZero m] {S : Finset (ZMod m)}
    (hs : IsSidon (S : Set (ZMod m))) {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (hx : (x : ZMod m) ∈ S) (hy : (y : ZMod m) ∈ S) (hz : (z : ZMod m) ∈ S) :
    z - x ∉ cyclicGaps S := by
  intro hg
  obtain ⟨a, ha, b, hb, hne, hval, hmin⟩ := mem_cyclicGaps_iff.mp hg
  have he : b - a = (z : ZMod m) - x := by
    rw [← Nat.cast_sub (hxy.trans hyz).le, ← hval, ZMod.natCast_zmod_val]
  have hlt : z - x < m := hval ▸ (b - a).val_lt
  rcases hs _ hb _ hz _ hx _ ha (sub_eq_sub_iff_add_eq_add.mp he) with h | h
  · have hv : ((y : ZMod m) - a).val = y - x := by
      rw [← h.2, ← Nat.cast_sub hxy.le, ZMod.val_natCast_of_lt (by omega)]
    have hyne : (y : ZMod m) ≠ a := sub_ne_zero.mp (ZMod.val_pos.mp (by omega))
    have := hmin _ hy hyne
    omega
  · exact hne h.1

/-- Eliminate the row at `x` from the two zero sums. If the only remaining
row is at `y` and its weight is nonzero, the determinant must vanish.
The row at `x` need not actually occur. -/
private theorem det_eq_zero_of_two_moments {K : Type*} [Field K]
    {D : Finset ℕ} {x y : ℕ} (hy : y ∈ D) (hrest : ∀ g ∈ D, g ≠ y → g = x)
    {a b w : ℕ → K} (hw : w y ≠ 0)
    (ha : ∑ g ∈ D, w g * a g = 0) (hb : ∑ g ∈ D, w g * b g = 0) :
    a x * b y = b x * a y := by
  have h := congrArg₂ (fun u v : K => a x * u - b x * v) hb ha
  simp only [mul_zero, sub_zero, mul_sum, ← sum_sub_distrib] at h
  rw [sum_eq_single_of_mem y hy] at h
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ hw
    rw [mul_zero, mul_sub, mul_left_comm (w _) (a _), mul_left_comm (w _) (b _)]
    exact h
  · intro g hg hne
    rw [hrest g hg hne, mul_left_comm, mul_left_comm (b _), mul_comm (a _), sub_self]

/-- Cut at a gap of length at least `2 * q + 2`, using two moment equations
and a nonzero determinant at lengths `2 * q - 1` and `2 * q + 1`. -/
theorem card_le_h_of_two_gap_moments {K : Type*} [Field K] {q r : ℕ}
    (hr : 1 < r) (hrq : r < q) (S : Finset (ZMod (q ^ 2 + q + 1)))
    (hs : IsSidon (S : Set (ZMod (q ^ 2 + q + 1)))) (hc : S.card = q + 1)
    (h0 : 0 ∈ S) (h2 : 2 ∈ S) (hr2 : ↑(2 * r : ℕ) ∈ S) (hq2 : ↑(2 * q : ℕ) ∈ S)
    (hcover : ∀ (T : Finset (ZMod (q ^ 2 + q + 1))) (z : ZMod (q ^ 2 + q + 1)),
      (∀ x, (∀ t ∈ T, x + t ∉ S) ↔ x = z) → 2 * q ≤ T.card + 1)
    (a b w : ℕ → K) (hw : ∀ g ∈ cyclicGaps S, 2 * q - 2 ≤ g → w g ≠ 0)
    (ha : ∑ g ∈ (cyclicGaps S).filter (2 * q - 2 ≤ ·), w g * a g = 0)
    (hb : ∑ g ∈ (cyclicGaps S).filter (2 * q - 2 ≤ ·), w g * b g = 0)
    (hd : a (2 * q - 1) * b (2 * q + 1) ≠ b (2 * q - 1) * a (2 * q + 1)) :
    q + 1 ≤ _root_.Erdos30.h (q ^ 2 - q) := by
  have : NeZero (q ^ 2 + q + 1) := ⟨by omega⟩
  have hk : 2 ≤ S.card := by omega
  have hnonempty : (cyclicGaps S).Nonempty :=
    card_pos.mp (by rw [(card_sum_cyclicGaps S hs hk).1]; omega)
  obtain ⟨G, hG, hmax⟩ := (cyclicGaps S).exists_max_image id hnonempty
  change ∀ g ∈ cyclicGaps S, g ≤ G at hmax
  obtain ⟨T, hT, z, hz⟩ := exists_unique_empty_translate S hs hk hG hmax
  have hle : 2 * q ≤ G := (hcover T z hz).trans_eq hT
  have hbig : 2 * q + 2 ≤ G := by
    have htop : 2 * q ∉ cyclicGaps S := by
      simpa using interior_excludes_gap hs (show 0 < 2 by decide)
        (show 2 < 2 * q by omega) (by simpa using h0) (by simpa using h2) hq2
    have hlow : 2 * q - 2 ∉ cyclicGaps S :=
      interior_excludes_gap hs (show 2 < 2 * r by omega) (by omega) (by simpa using h2) hr2 hq2
    by_contra! hsmall
    have hne : G ≠ 2 * q := fun he => htop (he ▸ hG)
    have he : G = 2 * q + 1 := by omega
    rw [he] at hG hmax
    have hy : 2 * q + 1 ∈ (cyclicGaps S).filter (2 * q - 2 ≤ ·) := mem_filter.mpr ⟨hG, by omega⟩
    apply hd
    refine det_eq_zero_of_two_moments hy ?_ (hw _ hG (by omega)) ha hb
    intro g hg hne'
    obtain ⟨hgap, hbound⟩ := mem_filter.mp hg
    have := hmax _ hgap
    have hn : g ≠ 2 * q - 2 := fun e => hlow (e ▸ hgap)
    have hn' : g ≠ 2 * q := fun e => htop (e ▸ hgap)
    omega
  obtain ⟨-, -, t, ht⟩ := cut_of_mem_cyclicGaps hG
  rw [← hc]
  exact card_le_h_of_translate_val_lt S hs t fun x hx => (ht x hx).trans_le (by omega)

end ErdosSwarm.Erdos30
