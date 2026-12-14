import ErdosSwarm.Erdos28BaseFiveBlockSwap
import ErdosSwarm.Erdos28BaseFiveAdjacent

/-!
# The two non-singleton two-digit carry classes for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie
in `{0, 1, 3}`. Put a two-digit block `s = w₁ + 5 w₂` above `k` low digits `u` and below an
arbitrary high part `h`. The block acts on the incoming carry pair `(a, b)` by its carry map.
Nine of the twenty-five codes fall into two non-singleton classes:

* `{3, 13, 18, 23}` send `(a, b)` to `c · (2a + b, 0)` with `c = 1, 1, 2, 2`;
* `{4, 14, 15, 19, 24}` send `(a, b)` to `c · (2a + 2b, 0)` with `c = 1, 1, 1, 2, 2`.

Since the carry transitions are linear (`sumRep_baseFive_word_swap`), the counts in every
context are in the same ratios: `R(13) = R(3)`, `R(18) = R(23) = 2 R(3)`, and
`R(14) = R(15) = R(4)`, `R(19) = R(24) = 2 R(4)`, where `R(s)` abbreviates
`R(u + 5^k (s + 25 h))`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- Two two-digit words whose carry maps differ by the factor `c` on every incoming pair give
counts that differ by the factor `c` in every context. -/
theorem sumRep_baseFive_twoDigit_swap {x y x' y' : ℕ} (hx : x < 5) (hy : y < 5)
    (hx' : x' < 5) (hy' : y' < 5) (c : ℕ)
    (hfold : ∀ p : ℕ × ℕ, [x, y].foldl (fun p r => baseFiveStep r p) p =
      (c * ([x', y'].foldl (fun p r => baseFiveStep r p) p).1,
        c * ([x', y'].foldl (fun p r => baseFiveStep r p) p).2))
    {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (x + 5 * y + 25 * h)) =
      c * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (x' + 5 * y' + 25 * h)) := by
  have hw : ∀ r ∈ [x, y], r < 5 := by simp [hx, hy]
  have hw' : ∀ r ∈ [x', y'], r < 5 := by simp [hx', hy']
  have hswap := sumRep_baseFive_word_swap hw hw' hu c (hfold _) h
  simpa [Nat.ofDigits, Nat.add_assoc] using hswap

/-- The class of `3`: the blocks `13`, `18` and `23` count `1`, `2` and `2` times the block
`3` in every context. -/
theorem sumRep_baseFive_twoDigit_class_three {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (13 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (18 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (23 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (3 + 25 * h)) := by
  have h13 := sumRep_baseFive_twoDigit_swap (x := 3) (y := 2) (x' := 3) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 1 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  have h18 := sumRep_baseFive_twoDigit_swap (x := 3) (y := 3) (x' := 3) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 2 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  have h23 := sumRep_baseFive_twoDigit_swap (x := 3) (y := 4) (x' := 3) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 2 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  norm_num only at h13 h18 h23
  exact ⟨h13.trans (one_mul _), h18, h23⟩

/-- The class of `4`: the blocks `14`, `15`, `19` and `24` count `1`, `1`, `2` and `2` times
the block `4` in every context. -/
theorem sumRep_baseFive_twoDigit_class_four {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (14 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (15 + 25 * h)) =
        sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (19 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) ∧
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (24 + 25 * h)) =
        2 * sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (4 + 25 * h)) := by
  have h14 := sumRep_baseFive_twoDigit_swap (x := 4) (y := 2) (x' := 4) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 1 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  have h15 := sumRep_baseFive_twoDigit_swap (x := 0) (y := 3) (x' := 4) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 1 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  have h19 := sumRep_baseFive_twoDigit_swap (x := 4) (y := 3) (x' := 4) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 2 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  have h24 := sumRep_baseFive_twoDigit_swap (x := 4) (y := 4) (x' := 4) (y' := 0)
    (by decide) (by decide) (by decide) (by decide) 2 (fun p => by
      simp only [List.foldl_cons, List.foldl_nil, baseFiveStep]; ext <;> ring) hu h
  norm_num only at h14 h15 h19 h24
  exact ⟨h14.trans (one_mul _), h15.trans (one_mul _), h19, h24⟩

end ErdosSwarm.Erdos28Windows
