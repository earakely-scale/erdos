import ErdosSwarm.Erdos30LongGaps
import ErdosSwarm.Erdos30RetainedArcs

/-!
# More than one Singer gap in 43 exceeds q

For q+1 marks around a circle of length q²+q+1, gaps above the
mean are exactly those exceeding q. On a normalized Singer line
the empty-window lower bound forces a large total excess. Counting
arcs of one through six steps made out of the remaining gaps gives
a lower bound on their sum, so the excess needs many long gaps.
-/

namespace ErdosSwarm.Erdos30

open Finset

private theorem six_widths {q r : ℕ} (S : Finset (ZMod (q^2+q+1)))
    (hS : IsSidon (S : Set (ZMod (q^2+q+1)))) (hc : S.card = q+1)
    {C : Finset ℕ} (hC : C ⊆ cyclicGaps S) (hr : C.card+r = q+1)
    (hpos : 0 < r) (hle : 43*r ≤ q+7) :
    let R := 6*(q+1)-21*r
    R*(R+1) + 280*r^2 + 70*r ≤ 42*∑ g ∈ C, g := by
  have h := retained_gap_sum S hS (by omega) hC (r := r) (J := 6)
    (by omega) (by omega) (by omega)
  rw [hc] at h
  norm_num [sum_range_succ] at h
  have he : (q+1-r)+(q+1-2*r)+(q+1-3*r)+(q+1-4*r)+(q+1-5*r)+(q+1-6*r) =
      6*(q+1)-21*r := by omega
  rw [he] at h
  dsimp only
  nlinarith only [h]

private theorem incompatible {q r X W : ℕ} (hpos : 0 < r) (hle : 43*r ≤ q+7)
    (heq : X+r*q+W = q^2+q+1) (hw : q^2 ≤ 4*W+1)
    (hh : let R := 6*(q+1)-21*r
          R*(R+1) + 280*r^2 + 70*r ≤ 42*X) : False := by
  let R := 6*(q+1)-21*r
  have hr' : R + 21*r = 6*(q+1) := by unfold R; omega
  let d := q+7-43*r
  have hd : q+7 = 43*r+d := by unfold d; omega
  have hsq : R + 36 = 237*r + 6*d := by omega
  change R*(R+1) + 280*r^2 + 70*r ≤ 42*X at hh
  have hrd : d ≤ r*d := Nat.le_mul_of_pos_left _ hpos
  linarith only [hh, heq, hw, hd, hsq, congrArg (· ^ 2) hd, congrArg (· ^ 2) hsq,
    congrArg (· * r) hd, hpos, hrd, Nat.zero_le (r^2), Nat.zero_le (d^2), Nat.zero_le d]

/-- The proportion of gaps above the mean on a normalized Singer line
is strictly greater than 1/43, including at small orders. -/
theorem singer_gaps_above_mean {K : Type*} [Field K] {q G : ℕ} {t : K}
    (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (S : Finset (ZMod (q^2+q+1))) (hS : IsSidon (S : Set (ZMod (q^2+q+1))))
    (hs : ∀ i : ℕ, ↑i ∈ S ↔ 1+t^i+t^((q+1)*i) = 0)
    (hG : G ∈ cyclicGaps S) (hmax : ∀ g ∈ cyclicGaps S, g ≤ G)
    (hc : S.card = q+1) :
    q+7 < 43 * #{g ∈ cyclicGaps S | q < g} := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  let A := cyclicGaps S
  let C := A.filter fun g => ¬ q < g
  let r := #{g ∈ A | q < g}
  let W := ∑ g ∈ A, (g-q)
  have hk : 2 ≤ S.card := by omega
  obtain ⟨hcard,htot⟩ := card_sum_cyclicGaps S hS hk
  have hr : C.card+r = q+1 := by
    rw [← hc, ← hcard, add_comm]
    exact card_filter_add_card_filter_not (s := A) (fun g => q < g)
  have heq : (∑ g ∈ C, g) + r*q + W = q^2+q+1 := by
    rw [← htot]
    change (∑ g ∈ C, g) + r*q + W = ∑ g ∈ A, g
    unfold C r W
    rw [← smul_eq_mul, ← sum_const, sum_filter, sum_filter, ← sum_add_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun g _ => by split_ifs <;> omega
  let e := q/2-1
  let L := q + q%2
  have he : (e+1)*(e+2) ≤ W := by
    apply (long_gap_excess hq ht S hS hs hG hmax hk
      (e := e) (L := L) (by unfold e L; omega)).trans
    exact sum_le_sum fun _ _ => Nat.sub_le_sub_left (by unfold L; omega) _
  have hw : q^2 ≤ 4*W+1 := by
    have hq' : q ≤ 2*e+3 := by unfold e; omega
    nlinarith only [he, Nat.pow_le_pow_left hq' 2]
  have hpos : 0 < r := by
    apply card_pos.mpr
    by_contra hn
    have hw0 : W = 0 := sum_eq_zero fun g hg =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hg' => hn ⟨g,mem_filter.mpr ⟨hg,hg'⟩⟩)
    have := Nat.pow_le_pow_left hq 2
    omega
  by_contra! hle
  change 43*r ≤ q+7 at hle
  have hh := six_widths S hS hc (filter_subset _ _) hr hpos hle
  exact incompatible hpos hle heq hw hh

end ErdosSwarm.Erdos30
