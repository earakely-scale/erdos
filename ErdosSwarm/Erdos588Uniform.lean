import FormalConjectures.ErdosProblems.«588»

/-!
# Erdős #588: reduction to a uniform finite-configuration statement

`Erdos588.erdos_588` asks whether `f_k(n) = o(n²)` for every `k ≥ 4`, where `f_k(n)` is the
`sSup` of the number of `k`-rich lines over admissible `n`-point sets. We prove it is equivalent to
the uniform statement: for every `k ≥ 4` and `ε > 0` there is `N` such that every finite
`S ⊆ ℝ²` with no `k + 1` collinear points and `|S| ≥ N` spans at most `ε |S|²` lines with exactly
`k` points of `S`.

The only input is a crude per-configuration bound `|linesWithPointsFor k S| ≤ |S|²`
(`ncard_linesWithPointsFor_le_sq`), which gives `BddAbove` for the `sSup`; the empty case of the
`sSup` (value `0`) is handled separately.
-/

open EuclideanGeometry Filter Asymptotics

namespace ErdosSwarm.Erdos588

/-- Crude per-configuration bound: every counted line is spanned by an ordered pair of points of
`S`, so there are at most `|S|²` of them. -/
theorem ncard_linesWithPointsFor_le_sq (k : ℕ) (S : Set ℝ²) (hS : S.Finite) :
    (linesWithPointsFor k S).ncard ≤ S.ncard ^ 2 := by
  have hsub : linesWithPointsFor k S ⊆
      (fun pq : ℝ² × ℝ² ↦ affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S) := by
    rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  have hfin : (S ×ˢ S).Finite := hS.prod hS
  calc (linesWithPointsFor k S).ncard
      ≤ ((fun pq : ℝ² × ℝ² ↦ affineSpan ℝ {pq.1, pq.2}) '' (S ×ˢ S)).ncard :=
        Set.ncard_le_ncard hsub (hfin.image _)
    _ ≤ (S ×ˢ S).ncard := Set.ncard_image_le hfin
    _ = S.ncard ^ 2 := by rw [Set.ncard_prod, sq]

/-- The set whose `sSup` is `numLinesWithPointsMax k n` is bounded above by `n²`. -/
theorem bddAbove_lines (k n : ℕ) :
    BddAbove {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} := by
  refine ⟨n ^ 2, ?_⟩
  rintro m ⟨S, hn, hS, -, rfl⟩
  exact hn ▸ ncard_linesWithPointsFor_le_sq k S hS

/-- Each admissible configuration is bounded by `f_k(|S|)`. -/
theorem ncard_le_numLinesWithPointsMax (k : ℕ) (S : Set ℝ²) (hS : S.Finite)
    (hnc : NonCollinearFor (k + 1) S) :
    (linesWithPointsFor k S).ncard ≤ Erdos588.numLinesWithPointsMax k S.ncard :=
  le_csSup (bddAbove_lines k S.ncard) ⟨S, rfl, hS, hnc, rfl⟩

/-- `f_k(n)` is at most any real bound that holds for every admissible `n`-point set
(including when there is none, where `f_k(n) = 0`), provided the bound is nonnegative. -/
theorem numLinesWithPointsMax_le_of_forall (k n : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ S : Set ℝ², S.ncard = n → S.Finite → NonCollinearFor (k + 1) S →
      ((linesWithPointsFor k S).ncard : ℝ) ≤ B) :
    (Erdos588.numLinesWithPointsMax k n : ℝ) ≤ B := by
  unfold Erdos588.numLinesWithPointsMax
  set T := {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} with hT
  rcases T.eq_empty_or_nonempty with hE | hne
  · rw [hE, csSup_empty]; simpa using hB
  · obtain ⟨S, hn, hS, hnc, hm⟩ := Nat.sSup_mem hne (bddAbove_lines k n)
    rw [← hm]
    exact h S hn hS hnc

/-- The uniform finite-configuration form of Erdős #588. -/
def UniformStatement : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ S : Set ℝ², S.Finite →
    NonCollinearFor (k + 1) S → N ≤ S.ncard →
      ((linesWithPointsFor k S).ncard : ℝ) ≤ ε * (S.ncard : ℝ) ^ 2

/-- **Erdős #588 is equivalent to the uniform finite-configuration statement.** -/
theorem erdos_588_iff_uniform : type_of% @Erdos588.erdos_588 ↔ UniformStatement := by
  constructor
  · intro h k hk ε hε
    have hb := (h k hk).bound hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 hb
    refine ⟨N, fun S hS hnc hNS ↦ ?_⟩
    have h1 := hN S.ncard hNS
    simp only [Real.norm_natCast, norm_pow] at h1
    calc ((linesWithPointsFor k S).ncard : ℝ)
        ≤ (Erdos588.numLinesWithPointsMax k S.ncard : ℝ) := by
          exact_mod_cast ncard_le_numLinesWithPointsMax k S hS hnc
      _ ≤ ε * (S.ncard : ℝ) ^ 2 := h1
  · intro h k hk
    refine IsLittleO.of_bound fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := h k hk ε hε
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    simp only [Real.norm_natCast, norm_pow]
    exact numLinesWithPointsMax_le_of_forall k n _ (by positivity)
      fun S hSn hS hnc ↦ hSn ▸ hN S hS hnc (hSn ▸ hn)

end ErdosSwarm.Erdos588
