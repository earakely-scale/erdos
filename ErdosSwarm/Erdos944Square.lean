import ErdosSwarm.Erdos944Box
import Mathlib.Tactic.LinearCombination

/-!
# Square tiles for Erdős #944

The cyclic grid has `a * b * s^2 + 1` sites. A displacement `i + (a*s)*j` with
`|i|, |j| < s` gives a nonedge. Removing a vertex leaves an `(a*s) × (b*s)`
rectangle, partitioned into `a*b` independent squares of side `s`.

For `a,b ≥ 3`, the displacement coordinates near a common site lift to integers:
a relation involving three short displacements cannot wrap around the cycle.
The dimension-two case of `spanned_ge_of_lift` then gives at least `s` edges
in every set of `s^2+1` sites. These are the square components in Theorem 9
of `experiments/erdos944/large-k/large-k.tex` (the lifting and tiling lemmas).
-/

namespace ErdosSwarm.Erdos944.LargeK

open SimpleGraph

/-- The mixed-radix rectangle has one additional site for the puncture. -/
abbrev SquareSite (s a b : ℕ) := ZMod (a * b * s ^ 2 + 1)

private def ShortOffset {s a b : ℕ} (u v : SquareSite s a b) : Prop :=
  ∃ i j : ℤ, |i| < s ∧ |j| < s ∧ v - u = ((i + (a * s : ℤ) * j : ℤ) : SquareSite s a b)

private instance {s a b : ℕ} (u v : SquareSite s a b) : Decidable (ShortOffset u v) :=
  decidable_of_iff
    (∃ i ∈ Finset.Ioo (-(s : ℤ)) s, ∃ j ∈ Finset.Ioo (-(s : ℤ)) s,
      v - u = ((i + (a * s : ℤ) * j : ℤ) : SquareSite s a b)) (by
      simp only [ShortOffset, Finset.mem_Ioo, abs_lt]
      exact ⟨fun ⟨i, hi, j, hj, h⟩ => ⟨i, j, hi, hj, h⟩,
        fun ⟨i, j, hi, hj, h⟩ => ⟨i, hi, j, hj, h⟩⟩)

private theorem ShortOffset.symm {s a b : ℕ} {u v : SquareSite s a b}
    (h : ShortOffset u v) : ShortOffset v u := by
  obtain ⟨i, j, hi, hj, he⟩ := h
  refine ⟨-i, -j, by simpa using hi, by simpa using hj, ?_⟩
  push_cast at he ⊢
  linear_combination -he

/-- Distinct sites are joined when their difference has no short square displacement. -/
def squareGraph (s a b : ℕ) : SimpleGraph (SquareSite s a b) where
  Adj u v := u ≠ v ∧ ¬ ShortOffset u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hz => h.2 hz.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (s a b : ℕ) : DecidableRel (squareGraph s a b).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ¬ ShortOffset u v))

/-- At arbitrary side length, the diagonal and the short displacements are the nonedges. -/
theorem squareGraph_not_adj_iff_eq_or {s a b : ℕ} {u v : SquareSite s a b} :
    ¬ (squareGraph s a b).Adj u v ↔ u = v ∨
      ∃ i j : ℤ, |i| < s ∧ |j| < s ∧
        v - u = ((i + (a * s : ℤ) * j : ℤ) : SquareSite s a b) := by
  change ¬ (u ≠ v ∧ ¬ ShortOffset u v) ↔ u = v ∨ ShortOffset u v
  tauto

/-- For positive side length, the zero displacement already includes the diagonal. -/
theorem squareGraph_not_adj_iff {s a b : ℕ} (hs : 0 < s) {u v : SquareSite s a b} :
    ¬ (squareGraph s a b).Adj u v ↔ ∃ i j : ℤ, |i| < s ∧ |j| < s ∧
      v - u = ((i + (a * s : ℤ) * j : ℤ) : SquareSite s a b) := by
  rw [squareGraph_not_adj_iff_eq_or]
  apply or_iff_right_of_imp
  rintro rfl
  have h : |(0 : ℤ)| < s := by simpa using hs
  exact ⟨0, 0, h, h, by simp⟩

/- Lifting near a common site. -/

private theorem short_relation {s a b : ℕ} {i j : ℤ}
    (hi : |i| < (a * s : ℤ)) (hj : |j| < (b * s : ℤ))
    (h : ((i + (a * s : ℤ) * j : ℤ) : SquareSite s a b) = 0) : i = 0 ∧ j = 0 := by
  have hw : 0 < (a * s : ℤ) := (abs_nonneg i).trans_lt hi
  have hsize : |i + (a * s : ℤ) * j| < ((a * b * s ^ 2 + 1 : ℕ) : ℤ) := calc
    _ ≤ |i| + (a * s : ℤ) * |j| := by
      simpa only [abs_mul, abs_of_nonneg hw.le] using abs_add_le i ((a * s : ℤ) * j)
    _ ≤ ((a * s : ℤ) - 1) + (a * s : ℤ) * ((b * s : ℤ) - 1) :=
      add_le_add (by omega) (mul_le_mul_of_nonneg_left (by omega) hw.le)
    _ < _ := by push_cast; nlinarith
  have hz := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hsize
  have hd : (a * s : ℤ) ∣ i := ⟨-j, by linear_combination hz⟩
  have hi0 := Int.eq_zero_of_abs_lt_dvd hd hi
  rw [hi0, zero_add, mul_eq_zero] at hz
  exact ⟨hi0, hz.resolve_left hw.ne'⟩

private theorem triple_lt_radix {s k : ℕ} (hk : 3 ≤ k) {x y z : ℤ}
    (hx : |x| < s) (hy : |y| < s) (hz : |z| < s) : |x - y - z| < (k * s : ℤ) := by
  have hks : 3 * (s : ℤ) ≤ k * s := by exact_mod_cast Nat.mul_le_mul_right s hk
  simp only [abs_lt] at *
  omega

private theorem square_lift {s a b : ℕ} (hs : 0 < s) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (t : Finset (SquareSite s a b)) (u : SquareSite s a b)
    (hu : ∀ x ∈ t, ¬ (squareGraph s a b).Adj u x) :
    ∃ f : SquareSite s a b → (Fin 2 → ℤ), Set.InjOn f t ∧
      ∀ x ∈ t, ∀ y ∈ t, (∃ k, (s : ℤ) ≤ |f x k - f y k|) → (squareGraph s a b).Adj x y := by
  classical
  choose! i j hi hj hrepr using fun x hx => (squareGraph_not_adj_iff hs).mp (hu x hx)
  let f (x : SquareSite s a b) : Fin 2 → ℤ := ![i x, j x]
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy hxy
    have h₀ : i x = i y := congrFun hxy 0
    have h₁ : j x = j y := congrFun hxy 1
    have he : x - u = y - u := by rw [hrepr x hx, hrepr y hy, h₀, h₁]
    exact sub_left_injective he
  · rintro x hx y hy ⟨k, hk⟩
    by_contra hxy
    obtain ⟨p, q, hp, hq, hdiff⟩ := (squareGraph_not_adj_iff hs).mp hxy
    have hzero : (((i y - i x - p) + (a * s : ℤ) * (j y - j x - q) : ℤ) :
        SquareSite s a b) = 0 := by
      have hx' := hrepr x hx
      have hy' := hrepr y hy
      push_cast at hx' hy' hdiff ⊢
      linear_combination hx' - hy' + hdiff
    obtain ⟨h₀, h₁⟩ := short_relation (triple_lt_radix ha (hi y hy) (hi x hx) hp)
      (triple_lt_radix hb (hj y hy) (hj x hx) hq) hzero
    fin_cases k
    · change (s : ℤ) ≤ |i x - i y| at hk
      rw [abs_sub_comm, sub_eq_zero.mp h₀] at hk
      exact hp.not_ge hk
    · change (s : ℤ) ≤ |j x - j y| at hk
      rw [abs_sub_comm, sub_eq_zero.mp h₁] at hk
      exact hq.not_ge hk

/- Coloring the punctured rectangle. -/

private def tilePoint {s a b : ℕ} (v : SquareSite s a b) (c : Fin a × Fin b) (p : Fin s × Fin s) :
    SquareSite s a b :=
  v + 1 + ((s * c.1.val + p.1.val + (a * s) * (s * c.2.val + p.2.val) : ℕ) : SquareSite s a b)

private theorem exists_tilePoint {s a b : ℕ} (hs : 0 < s) (ha : 0 < a)
    {v x : SquareSite s a b} (hx : x ≠ v) :
    ∃ (c : Fin a × Fin b) (p : Fin s × Fin s), x = tilePoint v c p := by
  let z := x - v
  let t := z.val - 1
  have hz : 0 < z.val := ZMod.val_pos.mpr (sub_ne_zero.mpr hx)
  have hsucc : t + 1 = z.val := Nat.sub_add_cancel hz
  have ht : t < a * b * s ^ 2 := by
    have hmod : z.val < a * b * s ^ 2 + 1 := z.val_lt
    omega
  let w := a * s
  have hw : 0 < w := Nat.mul_pos ha hs
  let col := t % w
  let row := t / w
  have hcol : col < a * s := Nat.mod_lt t hw
  have hrow : row < b * s := (Nat.div_lt_iff_lt_mul hw).mpr (by
    calc t < a * b * s ^ 2 := ht
         _ = b * s * w := by dsimp [w]; ring)
  let c : Fin a × Fin b := (⟨col / s, (Nat.div_lt_iff_lt_mul hs).mpr hcol⟩,
    ⟨row / s, (Nat.div_lt_iff_lt_mul hs).mpr hrow⟩)
  let p : Fin s × Fin s := (⟨col % s, Nat.mod_lt _ hs⟩, ⟨row % s, Nat.mod_lt _ hs⟩)
  refine ⟨c, p, ?_⟩
  have hc : s * c.1.val + p.1.val = col := Nat.div_add_mod col s
  have hr : s * c.2.val + p.2.val = row := Nat.div_add_mod row s
  have ht' : col + (a * s) * row = t := Nat.mod_add_div t w
  unfold tilePoint
  rw [hc, hr, ht']
  have hcast := congrArg (fun n : ℕ => (n : SquareSite s a b)) hsucc
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at hcast
  dsimp only [z] at hcast
  linear_combination -hcast

private theorem tilePoint_not_adj {s a b : ℕ} (v : SquareSite s a b) (c : Fin a × Fin b)
    (p q : Fin s × Fin s) : ¬ (squareGraph s a b).Adj (tilePoint v c p) (tilePoint v c q) := by
  have digit (i j : Fin s) : |(i.val : ℤ) - j.val| < s := by
    have hi := i.isLt
    have hj := j.isLt
    rw [abs_lt]
    omega
  apply squareGraph_not_adj_iff_eq_or.mpr
  right
  refine ⟨(q.1.val : ℤ) - p.1.val, (q.2.val : ℤ) - p.2.val, digit _ _, digit _ _, ?_⟩
  unfold tilePoint
  push_cast
  ring

private theorem square_colorable {s a b : ℕ} (hs : 0 < s) (ha : 0 < a) (v : SquareSite s a b) :
    ((squareGraph s a b).induce {v}ᶜ).Colorable (a * b) := by
  classical
  choose c p hpos using fun x : ({v}ᶜ : Set (SquareSite s a b)) =>
    exists_tilePoint hs ha (show x.val ≠ v from x.property)
  refine ⟨Coloring.mk (fun x => finProdFinEquiv (c x)) ?_⟩
  intro x y hxy heq
  change (squareGraph s a b).Adj x.val y.val at hxy
  rw [hpos x, hpos y, finProdFinEquiv.injective heq] at hxy
  exact tilePoint_not_adj _ _ _ _ hxy

/-- The square-tile family has `a*b*s²+1` sites, at most `s²` independent sites after
any `s-1` edge deletions, and an `a*b`-coloring after each vertex deletion. -/
theorem squareGraph_hyp944 {s a b : ℕ} (hs : 2 ≤ s) (ha : 3 ≤ a) (hb : 3 ≤ b) :
    Hyp944 (squareGraph s a b) (s ^ 2) (a * b) (s - 1) := by
  refine ⟨?_, indep_le_of_edges _ _ _ ?_, square_colorable (by omega) (by omega)⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
    ring
  · intro t ht
    have h := spanned_ge_of_lift (squareGraph s a b) (D := 2) hs (by decide)
      (fun t _ u _ hu => square_lift (by omega) ha hb t u hu) t ht
    simp only [Nat.reduceSub, pow_one] at h
    omega

end ErdosSwarm.Erdos944.LargeK
