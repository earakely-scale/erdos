import ErdosSwarm.Erdos30SingerGap
import ErdosSwarm.Erdos670

/-!
# Integer Sidon sets as separated points on the line

A finite set of natural-number marks has separated distances exactly when its marks form a Sidon
set. Equal positive differences correspond to equal sums with the endpoints interchanged,
and distinct integer distances differ by at least one.

The Singer bound for Erdős #30 puts `n = q + 1` marks in the integer interval
`[1, n² + 3 − 5(n/2)]` for every odd prime `q`. Their diameter is at most
`n² − (5/2)n + 2`. Thus the leading constant one in the one-dimensional bound of
Erdős #670 is attained asymptotically along these cardinalities.
-/

namespace ErdosSwarm.Erdos670

open Finset Filter

/-- The mark with natural coordinate `a` on the Euclidean line. -/
noncomputable def natMark : ℕ ↪ EuclideanSpace ℝ (Fin 1) where
  toFun a := PiLp.single 2 0 (a : ℝ)
  inj' := by
    intro a b h
    have he := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simpa [PiLp.single_apply] using he

private theorem dist_natMark (a b : ℕ) : dist (natMark a) (natMark b) = (Nat.dist a b : ℝ) := by
  change dist (PiLp.single 2 0 (a : ℝ) : EuclideanSpace ℝ (Fin 1))
    (PiLp.single 2 0 (b : ℝ)) = _
  rw [PiLp.dist_single_same, Real.dist_eq]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]

private theorem pair_eq_of_dist_eq {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {a b c d : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (he : Nat.dist a b = Nat.dist c d) : s(a, b) = s(c, d) := by
  apply Sym2.eq_iff.mpr
  have hor : a + d = c + b ∨ a + c = d + b := by
    unfold Nat.dist at he
    omega
  rcases hor with h | h
  · have := hS a ha c hc d hd b hb h
    omega
  · have := hS a ha d hd c hc b hb h
    omega

/-- The natural coordinates of a finite point set are Sidon exactly when distinct unordered
pairs of distinct marks have distances differing by at least one. -/
theorem isSidon_iff_hasSeparatedDistances (S : Finset ℕ) :
    IsSidon (S : Set ℕ) ↔ _root_.Erdos670.HasSeparatedDistances (S.map natMark) := by
  constructor
  · intro hS x hx y hy u hu v hv hxy _ hpairs
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    obtain ⟨c, hc, rfl⟩ := mem_map.mp hu
    obtain ⟨d, hd, rfl⟩ := mem_map.mp hv
    rw [dist_natMark, dist_natMark]
    apply Nat.pairwise_one_le_dist
    intro he
    apply hpairs
    exact congrArg (Sym2.map natMark)
      (pair_eq_of_dist_eq hS ha hb hc hd (fun h => hxy (congrArg natMark h)) he)
  · intro hS a ha b hb c hc d hd hadd
    by_cases hab : a = b
    · exact Or.inl ⟨hab, by omega⟩
    have hdc : d ≠ c := by omega
    -- Since a + c = b + d, the pairs (a,b) and (d,c) have the same distance.
    have hpairs : s(natMark a, natMark b) = s(natMark d, natMark c) := by
      by_contra hne
      have hgap := hS _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
        _ (mem_map_of_mem _ hd) _ (mem_map_of_mem _ hc)
        (natMark.injective.ne hab) (natMark.injective.ne hdc) hne
      rw [dist_natMark, dist_natMark, Nat.dist_eq_intro hadd, sub_self, abs_zero] at hgap
      norm_num at hgap
    simp only [Sym2.eq_iff, EmbeddingLike.apply_eq_iff_eq] at hpairs
    omega

/-- Every lower bound for the Sidon extremal function on `[1,N]` gives a separated set of
that cardinality on the Euclidean line of diameter at most `N - 1`. -/
theorem exists_separated_of_le_h {n N : ℕ} (hn : n ≤ _root_.Erdos30.h N) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n ∧
      _root_.Erdos670.HasSeparatedDistances A ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤ (N - 1 : ℕ) := by
  obtain ⟨F, hFI, hF, hcard⟩ := ErdosSwarm.Erdos30.exists_eq_h N
  obtain ⟨S, hSF, hScard⟩ := exists_subset_card_eq (hn.trans_eq hcard.symm)
  refine ⟨S.map natMark, by simpa using hScard,
    (isSidon_iff_hasSeparatedDistances S).mp (Set.IsSidon.subset hF hSF), ?_⟩
  apply Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _)
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
  have haI := mem_Icc.mp (hFI (hSF ha))
  have hbI := mem_Icc.mp (hFI (hSF hb))
  rw [dist_natMark, Nat.cast_le]
  unfold Nat.dist
  omega

/-- Singer's Sidon construction for an odd prime gives `q + 1` separated marks on the line
with a linear saving from the square of their number. -/
theorem exists_separated_singer (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) :
    ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = q + 1 ∧
      _root_.Erdos670.HasSeparatedDistances A ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤
        ((q + 1 : ℕ) : ℝ) ^ 2 - (5 / 2 : ℝ) * (q + 1 : ℕ) + 2 := by
  obtain ⟨A, hA, hsep, hdiam⟩ :=
    exists_separated_of_le_h (ErdosSwarm.Erdos30.succ_prime_le_h_singer_gap q hq hq3)
  refine ⟨A, hA, hsep, hdiam.trans ?_⟩
  rcases hq.eq_two_or_odd' with htwo | ⟨j, rfl⟩
  · omega
  · have hhalf : (2 * j + 1 + 1) / 2 = j + 1 := by omega
    have hsq : (2 * j + 1 + 1) ^ 2 = 4 * j ^ 2 + 8 * j + 4 := by ring
    have hlen : (2 * j + 1 + 1) ^ 2 + 3 - 5 * ((2 * j + 1 + 1) / 2) - 1 =
        4 * j ^ 2 + 3 * j + 1 := by rw [hsq, hhalf]; omega
    rw [hlen]
    push_cast
    exact le_of_eq (by ring)

/-- For infinitely many `n`, a separated set of `n` points on the Euclidean line has
diameter at most `n² − (5/2)n + 2`. -/
theorem frequently_exists_separated_singer :
    ∃ᶠ n : ℕ in atTop, ∃ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n ∧
      _root_.Erdos670.HasSeparatedDistances A ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) ≤
        (n : ℝ) ^ 2 - (5 / 2) * n + 2 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (max N 3)
  exact ⟨q + 1, by omega, exists_separated_singer q hq (by omega)⟩

end ErdosSwarm.Erdos670
