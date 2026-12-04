import ErdosSwarm.Erdos588
import ErdosSwarm.Erdos588Monotone

/-!
# Erdős #588: the finite pair-counting bound for the upstream maximum `f_k(n)`

`ncard_linesWithPointsFor_mul_le` (in `ErdosSwarm/Erdos588.lean`) bounds the number of lines with
exactly `k` points of one finite set `S`: each such line carries `k (k - 1)` ordered pairs of
points of `S`, and an ordered pair lies on one line. Here the bound is lifted to the upstream
`Erdos588.numLinesWithPointsMax k n` (the `sSup` over admissible `n`-point sets), in natural-number
arithmetic and for every `k` and `n`:

* `numLinesWithPointsMax_mul_le`: `f_k(n) * (k * (k - 1)) ≤ n * (n - 1)`;
* `numLinesWithPointsMax_eq_zero_of_lt`: `f_k(n) = 0` for `n < k`;
* `numLinesWithPointsMax_le_div`: `f_k(n) ≤ n (n - 1) / (k (k - 1))` (floor division) for `k ≥ 2`;
* `numLinesWithPointsMax_self`: `f_k(k) = 1` for `k ≥ 2` (`k` points on a line);
* `numLinesWithPointsMax_pos_iff`: `f_k(n) > 0` exactly when `2 ≤ k ≤ n` (with the accepted
  monotonicity in `n`).

These are trivial-range and counting facts. They say nothing about the open question
`f_k(n) = o(n²)` for `k ≥ 4`.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos588

/-- `f_k(n)` is at most any natural-number bound that holds for every admissible `n`-point set.
When there is no admissible set, `f_k(n) = 0`. -/
theorem numLinesWithPointsMax_le_of_forall_nat (k n B : ℕ)
    (h : ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor (k + 1) S →
      (linesWithPointsFor k S).ncard ≤ B) :
    _root_.Erdos588.numLinesWithPointsMax k n ≤ B := by
  rcases Set.eq_empty_or_nonempty {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} with hE | hne
  · have h0 : _root_.Erdos588.numLinesWithPointsMax k n = 0 := by
      unfold _root_.Erdos588.numLinesWithPointsMax
      rw [hE, csSup_empty]
      rfl
    rw [h0]
    exact Nat.zero_le _
  · obtain ⟨S, hn, hS, hnc, hm⟩ := Nat.sSup_mem hne (bddAbove_lines k n)
    calc _root_.Erdos588.numLinesWithPointsMax k n
        = (linesWithPointsFor k S).ncard := hm.symm
      _ ≤ B := h S hn hS hnc

/-- **The pair-counting bound for the upstream maximum**: `f_k(n) * (k * (k - 1)) ≤ n * (n - 1)`
for every `k` and `n` (natural-number arithmetic; for `k ≤ 1` and for `n = 0` both sides are
`0`). -/
theorem numLinesWithPointsMax_mul_le (k n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n * (k * (k - 1)) ≤ n * (n - 1) := by
  rcases Nat.eq_zero_or_pos (k * (k - 1)) with h0 | hpos
  · rw [h0, mul_zero]
    exact Nat.zero_le _
  · rw [← Nat.le_div_iff_mul_le hpos]
    refine numLinesWithPointsMax_le_of_forall_nat k n _ fun S hn hS _ ↦ ?_
    rw [Nat.le_div_iff_mul_le hpos, ← hn]
    exact ncard_linesWithPointsFor_mul_le k hS

/-- `f_k(n) ≤ ⌊n (n - 1) / (k (k - 1))⌋` for `k ≥ 2`. -/
theorem numLinesWithPointsMax_le_div {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n ≤ n * (n - 1) / (k * (k - 1)) := by
  have hpos : 0 < k * (k - 1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.le_div_iff_mul_le hpos]
  exact numLinesWithPointsMax_mul_le k n

/-- **Trivial range**: with fewer than `k` points no line has `k` of them, so `f_k(n) = 0` for
`n < k`. -/
theorem numLinesWithPointsMax_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    _root_.Erdos588.numLinesWithPointsMax k n = 0 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · exact numLinesWithPointsMax_eq_zero_of_lt_two hk n
  · have h1 := numLinesWithPointsMax_le_div hk n
    have hlt : n * (n - 1) < k * (k - 1) :=
      Nat.mul_lt_mul_of_lt_of_le h (by omega) (by omega)
    rw [Nat.div_eq_of_lt hlt] at h1
    omega

/-- `k` points span at most one line with `k` points: `f_k(k) ≤ 1`. -/
theorem numLinesWithPointsMax_self_le_one (k : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k k ≤ 1 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [numLinesWithPointsMax_eq_zero_of_lt_two hk k]
    exact Nat.zero_le _
  · have h1 := numLinesWithPointsMax_le_div hk k
    rwa [Nat.div_self (Nat.mul_pos (by omega) (by omega))] at h1

/-- **The first nontrivial value**: `f_k(k) = 1` for `k ≥ 2`. The `k` points `(0, 0), …,
(k - 1, 0)` have no `k + 1` collinear points (there are only `k`), and the horizontal axis
contains exactly `k` of them. -/
theorem numLinesWithPointsMax_self {k : ℕ} (hk : 2 ≤ k) :
    _root_.Erdos588.numLinesWithPointsMax k k = 1 := by
  refine le_antisymm (numLinesWithPointsMax_self_le_one k) ?_
  let f : ℕ → ℝ² := fun i ↦ !₂[(i : ℝ), 0]
  have hinj : Function.Injective f := fun i j h ↦ by
    have h0 : (i : ℝ) = j := by simpa [f] using congrArg (fun p : ℝ² ↦ p 0) h
    exact_mod_cast h0
  have hSfin : (f '' Set.Iio k).Finite := (Set.finite_Iio k).image f
  have hcard : (f '' Set.Iio k).ncard = k := by
    rw [Set.ncard_image_of_injective _ hinj, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  have hnc : NonCollinearFor (k + 1) (f '' Set.Iio k) := fun A hA _ hA' _ ↦ by
    have := Set.ncard_le_ncard hA hSfin
    omega
  have hL : line[ℝ, f 0, f 1] ∈ linesWithPointsFor k (f '' Set.Iio k) := by
    refine ⟨⟨f 0, ⟨0, Set.mem_Iio.2 (by omega), rfl⟩, f 1, ⟨1, Set.mem_Iio.2 (by omega), rfl⟩,
      hinj.ne zero_ne_one, rfl⟩, ?_⟩
    have hinter : (line[ℝ, f 0, f 1] : Set ℝ²) ∩ f '' Set.Iio k = f '' Set.Iio k := by
      refine Set.inter_eq_right.2 ?_
      rintro _ ⟨i, -, rfl⟩
      rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(i : ℝ), ?_⟩
      ext j
      fin_cases j <;> simp [f, AffineMap.lineMap_apply]
    rw [hinter, hcard]
  have h1 : 0 < (linesWithPointsFor k (f '' Set.Iio k)).ncard :=
    (Set.ncard_pos (finite_linesWithPointsFor k hSfin)).2 ⟨_, hL⟩
  have h2 := ncard_le_numLinesWithPointsMax k _ hSfin hnc
  rw [hcard] at h2
  omega

/-- **The trivial range, exactly**: `f_k(n) > 0` if and only if `2 ≤ k ≤ n`. -/
theorem numLinesWithPointsMax_pos_iff {k n : ℕ} :
    0 < _root_.Erdos588.numLinesWithPointsMax k n ↔ 2 ≤ k ∧ k ≤ n := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hk
      rw [numLinesWithPointsMax_eq_zero_of_lt_two (by omega) n] at h
      exact lt_irrefl _ h
    · by_contra hn
      rw [numLinesWithPointsMax_eq_zero_of_lt (by omega)] at h
      exact lt_irrefl _ h
  · rintro ⟨hk, hn⟩
    have h := monotone_numLinesWithPointsMax k hn
    rw [numLinesWithPointsMax_self hk] at h
    exact h

end ErdosSwarm.Erdos588
