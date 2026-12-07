import ErdosSwarm.Erdos588Finite
import FormalConjectures.ErdosProblems.«210»

/-!
# Erdős #588: ordinary lines give a strict pair bound for `3 ≤ k < n`

The accepted pair-counting bound (`ncard_linesWithPointsFor_mul_le`, `ErdosSwarm/Erdos588.lean`)
charges each line with exactly `k` points of `S` the `k (k - 1)` ordered pairs of points of `S` on
it; an ordered pair of distinct points lies on one line only. The same charging works for two
different richnesses `j ≠ k` at once (`ncard_linesWithPointsFor_mul_add_le`): a line cannot have
exactly `j` and exactly `k` points of `S`, so the two families of lines are disjoint and so are
their pairs.

Taking `j = 2` brings in the ordinary lines. For a finite configuration `s` the upstream
`EuclideanGeometry.ordinaryLines s` (used by `Erdos210.f`) is exactly `linesWithPointsFor 2 s`
(`coe_ordinaryLines_eq_linesWithPointsFor_two`, `card_ordinaryLines_eq_ncard`).

For `3 ≤ k < n`, an admissible `n`-point set attaining `f_k(n) = Erdos588.numLinesWithPointsMax k n`
has no `k + 1` collinear points, so it is not collinear (it has `n ≥ k + 1` points). Hence it has at
least `Erdos210.f n` ordinary lines (`Erdos210.f_le`), and

* `f_add_choose_two_mul_numLinesWithPointsMax_le`: `f(n) + C(k, 2) f_k(n) ≤ C(n, 2)`;
* `choose_two_mul_numLinesWithPointsMax_lt`: `C(k, 2) f_k(n) < C(n, 2)`, using the upstream proved
  Sylvester–Gallai guarantee `Erdos210.erdos_210.variants.sylvester_gallai` (`1 ≤ f(n)`).

These are finite corrections to the trivial pair bound. They say nothing about the open question
`f_k(n) = o(n²)` for `k ≥ 4`.
-/

open EuclideanGeometry
open scoped Finset

namespace ErdosSwarm.Erdos588

/-- **Ordinary lines are the lines with exactly two points.** For a finite configuration `s`, the
upstream `ordinaryLines s` (a `Finset` of lines) and `linesWithPointsFor 2 s` are the same set of
lines. -/
theorem coe_ordinaryLines_eq_linesWithPointsFor_two (s : Finset ℝ²) :
    ((ordinaryLines s : Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 2 (s : Set ℝ²) := by
  classical
  ext L
  rw [Finset.mem_coe, mem_ordinaryLines]
  have hcount : (s.filter fun p => p ∈ L).card = ((L : Set ℝ²) ∩ (s : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [and_comm]
  rw [hcount]
  constructor
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
    exact ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
  · rintro ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
    exact ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩

/-- The number of ordinary lines of a finite configuration is the number of its lines with exactly
two points. -/
theorem card_ordinaryLines_eq_ncard (s : Finset ℝ²) :
    (ordinaryLines s).card = (linesWithPointsFor 2 (s : Set ℝ²)).ncard := by
  rw [← coe_ordinaryLines_eq_linesWithPointsFor_two, Set.ncard_coe_finset]

/-- **Pair counting with two richnesses.** For `j ≠ k`, the lines with exactly `j` points of a
finite `S` and the lines with exactly `k` points of `S` together carry at most all ordered pairs of
distinct points of `S`: each `r`-point line carries `r (r - 1)` of them, a pair determines its line,
and no line is in both families. -/
theorem ncard_linesWithPointsFor_mul_add_le {j k : ℕ} (hjk : j ≠ k) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor j S).ncard * (j * (j - 1)) +
        (linesWithPointsFor k S).ncard * (k * (k - 1)) ≤ S.ncard * (S.ncard - 1) := by
  classical
  let points := hS.toFinset
  have hfj := finite_linesWithPointsFor j hS
  have hfk := finite_linesWithPointsFor k hS
  let Lj := hfj.toFinset
  let Lk := hfk.toFinset
  let onLine (L : AffineSubspace ℝ ℝ²) := points.filter (· ∈ L)
  let pairs (L : AffineSubspace ℝ ℝ²) := (onLine L).offDiag
  have cardPairs (r : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor r S) :
      #(pairs L) = r * (r - 1) := by
    have coeOnLine : (↑(onLine L) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p
      simp [onLine, points, and_comm]
    have hcard : #(onLine L) = r := by
      rw [← Set.ncard_coe_finset, coeOnLine, hL.2]
    change #((onLine L).offDiag) = _
    rw [Finset.offDiag_card, hcard, Nat.mul_sub_one]
  have spanOfPair (r : ℕ) (L : AffineSubspace ℝ ℝ²) (hL : L ∈ linesWithPointsFor r S)
      {p q : ℝ²} (hpq : (p, q) ∈ pairs L) : affineSpan ℝ {p, q} = L := by
    obtain ⟨⟨a, -, b, -, -, rfl⟩, -⟩ := hL
    simp only [pairs, onLine, Finset.mem_offDiag, Finset.mem_filter] at hpq
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpq.1.2 hpq.2.1.2 hpq.2.2
  have memLj {L : AffineSubspace ℝ ℝ²} (hL : L ∈ Lj) : L ∈ linesWithPointsFor j S := by
    simpa only [Lj, Set.Finite.mem_toFinset] using hL
  have memLk {L : AffineSubspace ℝ ℝ²} (hL : L ∈ Lk) : L ∈ linesWithPointsFor k S := by
    simpa only [Lk, Set.Finite.mem_toFinset] using hL
  let lines := Lj ∪ Lk
  have memRich : ∀ L ∈ lines, ∃ r, L ∈ linesWithPointsFor r S := by
    intro L hL
    rcases Finset.mem_union.1 hL with h | h
    · exact ⟨j, memLj h⟩
    · exact ⟨k, memLk h⟩
  have disjointPairs : ∀ L ∈ lines, ∀ M ∈ lines, L ≠ M → Disjoint (pairs L) (pairs M) := by
    intro L hL M hM hne
    obtain ⟨r, hr⟩ := memRich L hL
    obtain ⟨r', hr'⟩ := memRich M hM
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hpqL hpqM
    exact hne ((spanOfPair r L hr hpqL).symm.trans (spanOfPair r' M hr' hpqM))
  have allPairs : lines.biUnion pairs ⊆ points.offDiag := by
    apply Finset.biUnion_subset.mpr
    intro L _ pq hpq
    simp only [pairs, onLine, Finset.mem_offDiag, Finset.mem_filter] at hpq ⊢
    exact ⟨hpq.1.1, hpq.2.1.1, hpq.2.2⟩
  have hdisj : Disjoint Lj Lk := by
    rw [Finset.disjoint_left]
    intro L hLj hLk
    exact hjk ((memLj hLj).2.symm.trans (memLk hLk).2)
  have sumj : ∑ L ∈ Lj, #(pairs L) = #Lj * (j * (j - 1)) := by
    rw [Finset.sum_congr rfl fun L hL => cardPairs j L (memLj hL), Finset.sum_const, smul_eq_mul]
  have sumk : ∑ L ∈ Lk, #(pairs L) = #Lk * (k * (k - 1)) := by
    rw [Finset.sum_congr rfl fun L hL => cardPairs k L (memLk hL), Finset.sum_const, smul_eq_mul]
  have bound := Finset.card_le_card allPairs
  rw [Finset.card_biUnion disjointPairs, Finset.sum_union hdisj, sumj, sumk, Finset.offDiag_card,
    ← Nat.mul_sub_one] at bound
  simpa only [Set.ncard_eq_toFinset_card _ hfj, Set.ncard_eq_toFinset_card _ hfk,
    Set.ncard_eq_toFinset_card _ hS] using bound

/-- `k (k - 1) = 2 C(k, 2)`. -/
theorem mul_pred_eq_two_mul_choose_two (k : ℕ) : k * (k - 1) = 2 * k.choose 2 := by
  rw [Nat.choose_two_right]
  exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd).symm

/-- **Ordinary and `k`-point lines of one configuration.** For `k ≠ 2` and a finite `S`, the
number of lines with exactly two points of `S` plus `C(k, 2)` times the number of lines with exactly
`k` points of `S` is at most `C(|S|, 2)`. -/
theorem ncard_two_add_choose_two_mul_ncard_le {k : ℕ} (hk : k ≠ 2) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor 2 S).ncard + k.choose 2 * (linesWithPointsFor k S).ncard ≤
      S.ncard.choose 2 := by
  have h := ncard_linesWithPointsFor_mul_add_le (Ne.symm hk) hS
  rw [mul_pred_eq_two_mul_choose_two k, mul_pred_eq_two_mul_choose_two S.ncard] at h
  have e : (linesWithPointsFor k S).ncard * (2 * k.choose 2) =
      2 * (k.choose 2 * (linesWithPointsFor k S).ncard) := by ring
  rw [e] at h
  norm_num at h
  omega

/-- A set with no `k + 1` collinear points and at least `k + 1` points is not collinear. -/
theorem not_collinear_of_nonCollinearFor {k : ℕ} {S : Set ℝ²} (hS : S.Finite)
    (hnc : NonCollinearFor (k + 1) S) (hcard : k + 1 ≤ S.ncard) : ¬ Collinear ℝ S := by
  intro hcol
  obtain ⟨A, hAS, hA⟩ := Set.exists_subset_card_eq hcard
  exact hnc A hAS (hS.subset hAS) hA (hcol.subset hAS)

/-- **The ordinary-line deficit.** For `3 ≤ k < n`,
`Erdos210.f n + C(k, 2) * Erdos588.numLinesWithPointsMax k n ≤ C(n, 2)`: an admissible `n`-point
set attaining `f_k(n)` is not collinear, so it has at least `f(n)` ordinary lines, and these and its
`k`-point lines carry disjoint sets of pairs. -/
theorem f_add_choose_two_mul_numLinesWithPointsMax_le {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    _root_.Erdos210.f n + k.choose 2 * _root_.Erdos588.numLinesWithPointsMax k n ≤
      n.choose 2 := by
  rcases Set.eq_empty_or_nonempty {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} with hE | hne
  · -- No admissible set (this does not happen, but it costs nothing): `f_k(n) = 0`, and any
    -- noncollinear `n`-point configuration has at most `C(n, 2)` ordinary lines.
    have h0 : _root_.Erdos588.numLinesWithPointsMax k n = 0 := by
      unfold _root_.Erdos588.numLinesWithPointsMax
      rw [hE, csSup_empty]
      rfl
    rw [h0, mul_zero, add_zero]
    obtain ⟨s, hs, hcol⟩ := _root_.Erdos210.exists_configuration (n := n) (by omega)
    have h1 := _root_.Erdos210.f_le hs hcol
    rw [card_ordinaryLines_eq_ncard] at h1
    have h2 := ncard_linesWithPointsFor_mul_le 2 s.finite_toSet
    rw [Set.ncard_coe_finset, hs, mul_pred_eq_two_mul_choose_two n] at h2
    norm_num at h2
    omega
  · obtain ⟨S, hn, hS, hnc, hm⟩ := Nat.sSup_mem hne (bddAbove_lines k n)
    have hF : _root_.Erdos588.numLinesWithPointsMax k n = (linesWithPointsFor k S).ncard :=
      hm.symm
    have hcol : ¬ Collinear ℝ S := not_collinear_of_nonCollinearFor hS hnc (by omega)
    have hcoe : ((hS.toFinset : Finset ℝ²) : Set ℝ²) = S := hS.coe_toFinset
    have hcard : hS.toFinset.card = n := by
      rw [← hn, Set.ncard_eq_toFinset_card _ hS]
    have h1 := _root_.Erdos210.f_le hcard (by rwa [hcoe])
    rw [card_ordinaryLines_eq_ncard, hcoe] at h1
    have h2 := ncard_two_add_choose_two_mul_ncard_le (by omega : k ≠ 2) hS
    rw [hn] at h2
    rw [hF]
    omega

/-- **The strict pair bound.** For `3 ≤ k < n`, `C(k, 2) * Erdos588.numLinesWithPointsMax k n <
C(n, 2)`, by the deficit bound and the upstream proved Sylvester–Gallai guarantee `1 ≤ f(n)`. -/
theorem choose_two_mul_numLinesWithPointsMax_lt {k n : ℕ} (hk : 3 ≤ k) (hkn : k < n) :
    k.choose 2 * _root_.Erdos588.numLinesWithPointsMax k n < n.choose 2 := by
  have h := f_add_choose_two_mul_numLinesWithPointsMax_le hk hkn
  have hsg := _root_.Erdos210.erdos_210.variants.sylvester_gallai (n := n) (by omega)
  omega

end ErdosSwarm.Erdos588
