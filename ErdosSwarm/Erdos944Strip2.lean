import ErdosSwarm.Erdos944Square
import ErdosSwarm.Erdos944Strip

/-!
# Two columns of square tiles for Erdős #944

On a cycle of order `2*b*s^2+1`, the offsets from a common nonneighbor lift to integers.
For `b ≥ 3`, three short offsets have total absolute value less than the cycle order.
The forbidden integer differences in the two-tile strip therefore give graph edges.
Together with the strip count, this gives at least `s` edges on any `s^2+1` sites.
The puncture coloring comes from the square construction in
`experiments/erdos944/large-k/large-k.tex` (the tiling lemma).
-/

namespace ErdosSwarm.Erdos944.LargeK

private theorem strip_offset_bound {s : ℕ} {i j : ℤ} (hi : |i| < s) (hj : |j| < s) :
    |i + 2 * (s : ℤ) * j| ≤ (2 * (s : ℤ) + 1) * (s - 1) := by
  calc
    _ ≤ |i| + (2 * (s : ℤ)) * |j| := by
      simpa only [abs_mul, abs_of_nonneg (show 0 ≤ 2 * (s : ℤ) by positivity)] using
        abs_add_le i (2 * (s : ℤ) * j)
    _ ≤ ((s : ℤ) - 1) + (2 * (s : ℤ)) * (s - 1) :=
      add_le_add (by omega) (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    _ = _ := by ring

private theorem strip_offset_not_modEq {s : ℕ} {i j : ℤ} (hi : |i| < s) :
    ¬ (i + 2 * (s : ℤ) * j) ≡ (s : ℤ) [ZMOD 2 * s] := by
  intro h
  have hm : i ≡ (s : ℤ) [ZMOD 2 * s] := by
    simpa only [Int.ModEq, Int.add_mul_emod_self_left] using h
  rw [abs_lt] at hi
  have hgap : |(s : ℤ) - i| < 2 * s := by rw [abs_lt]; omega
  have hzero := Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp hm) hgap
  omega

private theorem two_strip_lift {s b : ℕ} (hs : 2 ≤ s) (hb : 3 ≤ b)
    (S : Finset (SquareSite s 2 b)) (u : SquareSite s 2 b)
    (hclean : ∀ x ∈ S, ¬ (squareGraph s 2 b).Adj u x) :
    ∃ z : SquareSite s 2 b → ℤ, Set.InjOn z S ∧
      ∀ x ∈ S, ∀ y ∈ S, ((2 * (s : ℤ) + 1) * (s - 1) < |z x - z y| ∨
        z x - z y ≡ (s : ℤ) [ZMOD 2 * s]) → (squareGraph s 2 b).Adj x y := by
  classical
  choose! i j hi hj hrepr using fun x hx =>
    (squareGraph_not_adj_iff (by omega : 0 < s)).mp (hclean x hx)
  let z (x : SquareSite s 2 b) : ℤ := i x + 2 * (s : ℤ) * j x
  have hz (x) (hx : x ∈ S) : (z x : SquareSite s 2 b) = x - u := (hrepr x hx).symm
  let D := (2 * (s : ℤ) + 1) * (s - 1)
  have hbound (x) (hx : x ∈ S) : |z x| ≤ D := strip_offset_bound (hi x hx) (hj x hx)
  have hnowrap : 3 * D < ((2 * b * s ^ 2 + 1 : ℕ) : ℤ) := by
    have harea : 3 * (s : ℤ) ^ 2 ≤ b * (s : ℤ) ^ 2 := by
      exact_mod_cast Nat.mul_le_mul_right (s ^ 2) hb
    dsimp [D]
    nlinarith
  refine ⟨z, ?_, ?_⟩
  · intro x hx y hy hxy
    exact sub_left_injective (show x - u = y - u by rw [← hz x hx, ← hz y hy, hxy])
  · intro x hx y hy hfar
    by_contra hxy
    obtain ⟨p, q, hp, hq, hpq⟩ :=
      (squareGraph_not_adj_iff (by omega : 0 < s)).mp (fun h => hxy h.symm)
    let d := p + 2 * (s : ℤ) * q
    have hd : |d| ≤ D := strip_offset_bound hp hq
    have hcast : ((z x - z y - d : ℤ) : SquareSite s 2 b) = 0 := by
      rw [Int.cast_sub, Int.cast_sub, hz x hx, hz y hy,
        show (d : SquareSite s 2 b) = x - y from hpq.symm]
      abel
    have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
    have hsmall : |z x - z y - d| < ((2 * b * s ^ 2 + 1 : ℕ) : ℤ) := by
      have hxbound := hbound x hx
      have hybound := hbound y hy
      rw [abs_le] at hxbound hybound hd
      rw [abs_lt]
      omega
    have heq := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdiv hsmall)
    rw [heq] at hfar
    exact hfar.elim (not_lt_of_ge hd) (strip_offset_not_modEq hp)

/-- An array of `2*b` tiles gives `2*b` colors after each vertex deletion and an independence
bound of `s^2` after any `s-1` edge deletions. -/
theorem squareGraph_two_hyp944 {s b : ℕ} (hs : 2 ≤ s) (hb : 3 ≤ b) :
    Hyp944 (squareGraph s 2 b) (s ^ 2) (2 * b) (s - 1) := by
  refine ⟨?_, indep_le_of_edges _ _ _ ?_, square_colorable (by omega) (by decide)⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
    ring
  · intro t ht
    have h := spanned_ge_of_strip_lift (squareGraph s 2 b) hs
      (fun S _ u _ hu => two_strip_lift hs hb S u hu) t ht
    omega

end ErdosSwarm.Erdos944.LargeK
