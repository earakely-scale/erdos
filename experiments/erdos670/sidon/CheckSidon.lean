import ErdosSwarm

/-! Integer Sidon sets and the one-dimensional upper bound for Erdős #670. -/

open ErdosSwarm.Erdos670 Filter

example (S : Finset ℕ) (h : IsSidon (S : Set ℕ)) :
    _root_.Erdos670.HasSeparatedDistances (S.map natMark) :=
  (isSidon_iff_hasSeparatedDistances S).mp h

example (S : Finset ℕ) (h : _root_.Erdos670.HasSeparatedDistances (S.map natMark)) :
    IsSidon (S : Set ℕ) :=
  (isSidon_iff_hasSeparatedDistances S).mpr h

-- The distances of {0,1,3} are 1, 2, 3. In {0,1,2} two different pairs have distance 1.
example : _root_.Erdos670.HasSeparatedDistances (({0, 1, 3} : Finset ℕ).map natMark) :=
  (isSidon_iff_hasSeparatedDistances _).mp (by decide)

example : ¬ _root_.Erdos670.HasSeparatedDistances (({0, 1, 2} : Finset ℕ).map natMark) :=
  (isSidon_iff_hasSeparatedDistances _).not.mp (by decide)

example {n N : ℕ} (hn : n ≤ _root_.Erdos30.h N) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n ∧
      _root_.Erdos670.HasSeparatedDistances A ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤ (N - 1 : ℕ) :=
  exists_separated_of_le_h hn

example (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = q + 1 ∧
      _root_.Erdos670.HasSeparatedDistances A ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤
        ((q : ℝ) + 1) ^ 2 - (5 / 2) * (q + 1) + 2 := by
  simpa only [Nat.cast_add, Nat.cast_one] using exists_separated_singer q hq hq3

example : ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = 4 ∧
    _root_.Erdos670.HasSeparatedDistances A ∧
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤ 8 := by
  convert exists_separated_singer 3 Nat.prime_three le_rfl using 1
  norm_num

example : ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = 6 ∧
    _root_.Erdos670.HasSeparatedDistances A ∧
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤ 23 := by
  convert exists_separated_singer 5 (by decide) (by decide) using 1
  norm_num

example : ∃ᶠ n : ℕ in atTop, ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n ∧
    _root_.Erdos670.HasSeparatedDistances A ∧
    Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤ (n : ℝ) ^ 2 - (5 / 2) * n + 2 :=
  frequently_exists_separated_singer

#print axioms natMark
#print axioms isSidon_iff_hasSeparatedDistances
#print axioms exists_separated_of_le_h
#print axioms exists_separated_singer
#print axioms frequently_exists_separated_singer
