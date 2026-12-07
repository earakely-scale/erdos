import FormalConjectures.ErdosProblems.«667»

/-!
# Erdős Problem 667: the growth exponent `c(p, q)` is monotone in `q`

FC's `Erdos667.c p q` is `liminf_n log H(n; p, q) / log n`, where `H(n; p, q)` is the largest `m`
such that every `(p, q)`-locally dense graph on `n` vertices contains a `K_m`.

Raising `q` makes local density a stronger hypothesis (`locallyDense_mono`), so it leaves fewer
graphs to check and `H(n; p, q)` can only grow (`H_mono`). Since `0 ≤ H(n; p, q) ≤ n`, every term
`log H / log n` lies in `[0, 1]` (`ratio_nonneg`, `ratio_le_one`), so the liminfs are taken over
bounded sequences and inherit the termwise order (`c_mono`). This gives FC's textbook variant
`erdos_667.variants.monotoneOn`: `c p` is monotone on `[1, C(p-1, 2) + 1]` (in fact on all of `ℕ`).

* `locallyDense_mono`: `q ≤ q'` and `(p, q')`-locally dense imply `(p, q)`-locally dense.
* `H_mono`: `q ≤ q' → H p q n ≤ H p q' n`.
* `c_mono`: `Monotone (c p)`.
* `monotoneOn`: FC's `erdos_667.variants.monotoneOn`.
-/

namespace ErdosSwarm.Erdos667

open Filter _root_.Erdos667

/-- A larger edge requirement `q'` is a stronger local density condition. -/
theorem locallyDense_mono {p q q' n : ℕ} (hq : q ≤ q') {G : SimpleGraph (Fin n)}
    (hG : LocallyDense p q' G) : LocallyDense p q G :=
  fun s hs => hq.trans (hG s hs)

/-- `H(n; p, q)` is monotone in `q`. -/
theorem H_mono {p q q' : ℕ} (hq : q ≤ q') (n : ℕ) : H p q n ≤ H p q' n := by
  classical
  unfold H
  exact Nat.findGreatest_mono_left
    (fun _ hm G hG => hm G (locallyDense_mono hq hG)) n

theorem H_le (p q n : ℕ) : H p q n ≤ n := by
  classical
  unfold H
  exact Nat.findGreatest_le n

/-- The terms `log H(n) / log n` are nonnegative. -/
theorem ratio_nonneg (p q n : ℕ) : 0 ≤ Real.log (H p q n) / Real.log n :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

/-- The terms `log H(n) / log n` are at most `1`. -/
theorem ratio_le_one (p q n : ℕ) : Real.log (H p q n) / Real.log n ≤ 1 := by
  rcases Nat.eq_zero_or_pos (H p q n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero, zero_div]
    exact zero_le_one
  · refine div_le_one_of_le₀ ?_ (Real.log_natCast_nonneg _)
    exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast H_le p q n)

/-- `log` is monotone on the naturals (with `log 0 = 0`). -/
theorem log_natCast_mono {a b : ℕ} (hab : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hab)

/-- The growth exponent `c(p, q)` is monotone in `q`. -/
theorem c_mono (p : ℕ) : Monotone (c p) := by
  intro q q' hq
  unfold c
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_) ?_ ?_
  · exact div_le_div_of_nonneg_right (log_natCast_mono (H_mono hq n))
      (Real.log_natCast_nonneg _)
  · exact isBoundedUnder_of ⟨0, fun n => ratio_nonneg p q n⟩
  · exact isCoboundedUnder_ge_of_le atTop (fun n => ratio_le_one p q' n)

/-- FC's `erdos_667.variants.monotoneOn`: `c(p, ·)` is monotone on `[1, C(p-1, 2) + 1]`. -/
theorem monotoneOn (p : ℕ) :
    MonotoneOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) :=
  (c_mono p).monotoneOn _

end ErdosSwarm.Erdos667
