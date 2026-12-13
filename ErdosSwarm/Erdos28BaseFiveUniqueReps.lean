import ErdosSwarm.Erdos28BaseFiveIntervalCounts

/-!
# Targets with a unique representation in the base-five example for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie
in `{0, 1, 3}`. Reading the digits of `n` from low to high, `R(n)` is the first coordinate
of the carry pair reached from `(1, 0)` (`sumRep_baseFive_eq_foldl`).

* No digit lowers the first coordinate: the steps send `a` to `a`, `2a + b`, `a + 2b`,
  `2a + b` and `2a + 2b` (`le_foldl_baseFiveStep_fst`).
* From `(1, 0)` the digits `0` and `2` keep the pair `(1, 0)`, while the digits `1`, `3`
  and `4` send it to `(2, 1)`, `(2, 0)` and `(2, 0)`.

So `R(n) = 1` exactly when every base-five digit of `n` is `0` or `2`
(`sumRep_baseFive_eq_one_iff`). There are `2^k` such `n` below `5^k`, matching the
count `baseFiveSmallCount_one` of targets with `R ≤ 1`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- No base-five carry step lowers the first coordinate of the pair. -/
theorem le_baseFiveStep_fst (r : ℕ) (p : ℕ × ℕ) : p.1 ≤ (baseFiveStep r p).1 := by
  unfold baseFiveStep
  split <;> simp only <;> omega

/-- Running any word of carry steps does not lower the first coordinate. -/
theorem le_foldl_baseFiveStep_fst (w : List ℕ) (p : ℕ × ℕ) :
    p.1 ≤ (w.foldl (fun p r => baseFiveStep r p) p).1 := by
  induction w generalizing p with
  | nil => simp
  | cons r w ih =>
    rw [List.foldl_cons]
    exact (le_baseFiveStep_fst r p).trans (ih _)

/-- From `(1, 0)`, a word reaches first coordinate `1` iff all its letters are `0` or `2`. -/
theorem foldl_baseFiveStep_one_zero_fst_eq_one_iff (w : List ℕ) :
    (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1 = 1 ↔ ∀ r ∈ w, r = 0 ∨ r = 2 := by
  induction w with
  | nil => simp
  | cons r w ih =>
    rw [List.foldl_cons, List.forall_mem_cons]
    by_cases hr : r = 0 ∨ r = 2
    · have hstep : baseFiveStep r (1, 0) = (1, 0) := by
        rcases hr with rfl | rfl <;> rfl
      rw [hstep, ih]
      exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
    · have hstep : 2 ≤ (baseFiveStep r (1, 0)).1 := by
        unfold baseFiveStep
        split <;> simp_all
      have hle := le_foldl_baseFiveStep_fst w (baseFiveStep r (1, 0))
      constructor
      · intro h
        omega
      · intro h
        exact absurd h.1 hr

/-- `R(n) = 1` exactly when every base-five digit of `n` is `0` or `2`. -/
theorem sumRep_baseFive_eq_one_iff (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 1 ↔ ∀ r ∈ Nat.digits 5 n, r = 0 ∨ r = 2 := by
  rw [ErdosSwarm.Erdos28BaseFiveIntervals.sumRep_baseFive_eq_foldl]
  exact foldl_baseFiveStep_one_zero_fst_eq_one_iff _

end ErdosSwarm.Erdos28Windows
