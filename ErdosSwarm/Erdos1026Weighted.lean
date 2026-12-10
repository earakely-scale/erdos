import ErdosSwarm.Erdos1026Upper

/-!
# Erdős Problem 1026: the weighted Erdős–Szekeres theorem

We prove `Erdos1026.erdos_1026.variants.weighted_erdos_szekeres` (Tidor–Wang–Yang), the main
statement `Erdos1026.erdos_1026` (`c = 1`, with Cambie's upper bound from `Erdos1026Upper`) and
`Erdos1026.erdos_1026.variants.lower_bound`.

The key lemma `exists_sum_sq_le`: for distinct positive `x₁, …, xₙ` some monotonic subsequence
has sum `S` with `∑ xᵢ² ≤ S²`. Let `aᵢ` (resp. `bᵢ`) be the largest sum of an increasing (resp.
decreasing) subsequence ending at `i`, and `M` the largest of all of them. For `i < j`, either
`xᵢ < xⱼ` and `aⱼ ≥ aᵢ + xⱼ`, or `xᵢ > xⱼ` and `bⱼ ≥ bᵢ + xⱼ`. So the squares
`(aᵢ - xᵢ, aᵢ] × (bᵢ - xᵢ, bᵢ]` are pairwise disjoint subsets of `(0, M]²`, and comparing areas
gives `∑ xᵢ² ≤ M²`. Cauchy–Schwarz then gives `(∑ xᵢ)² ≤ n M²`.
-/

namespace ErdosSwarm.Erdos1026Weighted

open Finset MeasureTheory Filter Function

variable {n : ℕ}

open Classical in
/-- The index sets of subsequences that end at `i` and are increasing for the key `y`. -/
noncomputable def ending (y : Fin n → ℝ) (i : Fin n) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powerset.filter
    (fun I => i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ MonotoneOn y (I : Set (Fin n)))

theorem mem_ending {y : Fin n → ℝ} {i : Fin n} {I : Finset (Fin n)} :
    I ∈ ending y i ↔ i ∈ I ∧ (∀ j ∈ I, j ≤ i) ∧ MonotoneOn y (I : Set (Fin n)) := by
  simp [ending]

theorem singleton_mem_ending (y : Fin n → ℝ) (i : Fin n) : {i} ∈ ending y i := by
  refine mem_ending.2 ⟨mem_singleton_self i, fun j hj => (mem_singleton.1 hj).le, ?_⟩
  rw [coe_singleton]
  exact Set.subsingleton_singleton.monotoneOn y

/-- `top x y i`: the largest `x`-sum of a `y`-increasing subsequence ending at `i`. -/
noncomputable def top (x y : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ending y i).sup' ⟨{i}, singleton_mem_ending y i⟩ (fun I => ∑ j ∈ I, x j)

theorem le_top {x y : Fin n → ℝ} {i : Fin n} {I : Finset (Fin n)} (hI : I ∈ ending y i) :
    ∑ j ∈ I, x j ≤ top x y i :=
  le_sup' (fun I => ∑ j ∈ I, x j) hI

theorem self_le_top (x y : Fin n → ℝ) (i : Fin n) : x i ≤ top x y i := by
  simpa using le_top (x := x) (singleton_mem_ending y i)

theorem exists_top (x y : Fin n → ℝ) (i : Fin n) :
    ∃ I ∈ ending y i, ∑ j ∈ I, x j = top x y i := by
  obtain ⟨I, hI, h⟩ :=
    exists_mem_eq_sup' (H := ⟨{i}, singleton_mem_ending y i⟩) (fun I => ∑ j ∈ I, x j)
  exact ⟨I, hI, h.symm⟩

/-- Appending `j` to a best `y`-increasing subsequence ending at `i`. -/
theorem top_add_le {x y : Fin n → ℝ} {i j : Fin n} (hij : i < j) (hy : y i < y j) :
    top x y i + x j ≤ top x y j := by
  classical
  obtain ⟨I, hI, hsum⟩ := exists_top x y i
  obtain ⟨hiI, hle, hmono⟩ := mem_ending.1 hI
  have hjI : j ∉ I := fun h => absurd (hle j h) (not_le.mpr hij)
  have hmem : insert j I ∈ ending y j := by
    refine mem_ending.2 ⟨mem_insert_self _ _, ?_, ?_⟩
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact le_rfl
      · exact (hle l hl).trans hij.le
    · rw [coe_insert]
      intro p hp q hq hpq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · exact le_rfl
      · exact absurd ((hpq.trans (hle q hq)).trans_lt hij) (lt_irrefl _)
      · exact (hmono hp (mem_coe.2 hiI) (hle p hp)).trans hy.le
      · exact hmono hp hq hpq
  have := le_top (x := x) hmem
  rw [sum_insert hjI, hsum] at this
  linarith

/-- The square of side `x i` with upper corner `(top x x i, top x (-x) i)`. -/
def square (x : Fin n → ℝ) (i : Fin n) : Set (ℝ × ℝ) :=
  Set.Ioc (top x x i - x i) (top x x i) ×ˢ Set.Ioc (top x (-x) i - x i) (top x (-x) i)

theorem disjoint_square_of_lt {x : Fin n → ℝ} (hx : Injective x) {i j : Fin n} (hij : i < j) :
    Disjoint (square x i) (square x j) := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, hv1, hv2⟩ ⟨⟨hu3, hu4⟩, hv3, hv4⟩
  rcases lt_or_gt_of_ne (hx.ne hij.ne) with h | h
  · have := top_add_le (x := x) (y := x) hij h
    linarith
  · have := top_add_le (x := x) (y := -x) hij (by simp only [Pi.neg_apply]; linarith)
    linarith

theorem pairwiseDisjoint_square {x : Fin n → ℝ} (hx : Injective x) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (square x) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disjoint_square_of_lt hx h
  · exact (disjoint_square_of_lt hx h).symm

theorem volume_square (x : Fin n → ℝ) (i : Fin n) (h : 0 ≤ x i) :
    volume (square x i) = ENNReal.ofReal (x i ^ 2) := by
  rw [square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
    sub_sub_cancel, sub_sub_cancel, sq, ENNReal.ofReal_mul h]

/-- The area comparison: disjoint squares of sides `x i` inside `(0, M]²`. -/
theorem sum_sq_le {x : Fin n → ℝ} (hx : Injective x) (hpos : ∀ i, 0 < x i) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i, top x x i ≤ M ∧ top x (-x) i ≤ M) : ∑ i, x i ^ 2 ≤ M ^ 2 := by
  have hsub : (⋃ i ∈ (univ : Finset (Fin n)), square x i) ⊆ Set.Ioc 0 M ×ˢ Set.Ioc 0 M := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨i, -, ⟨hu1, hu2⟩, hv1, hv2⟩ := hp
    have h1 := self_le_top x x i
    have h2 := self_le_top x (-x) i
    exact ⟨⟨by linarith, hu2.trans (hM i).1⟩, ⟨by linarith, hv2.trans (hM i).2⟩⟩
  have hvol := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset (pairwiseDisjoint_square hx)
      (fun i _ => measurableSet_Ioc.prod measurableSet_Ioc),
    sum_congr rfl fun i _ => volume_square x i (hpos i).le,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero,
    ← ENNReal.ofReal_mul hM0, ← sq] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (x i)),
    ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)] at hvol
  exact hvol

/-- The key lemma: some monotonic subsequence has sum `S ≥ 0` with `∑ xᵢ² ≤ S²`. -/
theorem exists_sum_sq_le (x : Fin n → ℝ) (hx : Injective x) (hpos : ∀ i, 0 < x i) :
    ∃ S ∈ Erdos1026.monotonicSubsequenceSums x, ∑ i, x i ^ 2 ≤ S ^ 2 ∧ 0 ≤ S := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨∅, Or.inl (by simpa using Set.subsingleton_empty.monotoneOn x), by simp⟩, by simp,
      le_rfl⟩
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  let f : Fin n → ℝ := fun i => max (top x x i) (top x (-x) i)
  obtain ⟨i0, -, hi0⟩ := exists_mem_eq_sup' (H := hne) f
  have hM : ∀ i, top x x i ≤ univ.sup' hne f ∧ top x (-x) i ≤ univ.sup' hne f := fun i =>
    ⟨(le_max_left _ _).trans (le_sup' f (mem_univ i)),
      (le_max_right _ _).trans (le_sup' f (mem_univ i))⟩
  have hM0 : 0 ≤ univ.sup' hne f := (hpos i0).le.trans ((self_le_top x x i0).trans (hM i0).1)
  refine ⟨univ.sup' hne f, ?_, sum_sq_le hx hpos hM0 hM, hM0⟩
  rw [hi0]
  rcases max_choice (top x x i0) (top x (-x) i0) with h | h
  · obtain ⟨I, hI, hsum⟩ := exists_top x x i0
    exact ⟨I, Or.inl (mem_ending.1 hI).2.2, by simp only [f, h, hsum]⟩
  · obtain ⟨I, hI, hsum⟩ := exists_top x (-x) i0
    refine ⟨I, Or.inr fun p hp q hq hpq => ?_, by simp only [f, h, hsum]⟩
    have := (mem_ending.1 hI).2.2 hp hq hpq
    simp only [Pi.neg_apply, neg_le_neg_iff] at this
    exact this

/-- Cauchy–Schwarz: `(∑ xᵢ)² ≤ n ∑ xᵢ²`. -/
theorem sq_sum_le (x : Fin n → ℝ) : (∑ i, x i) ^ 2 ≤ n * ∑ i, x i ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n))) (f := x)

/-- The weighted Erdős–Szekeres theorem (Tidor–Wang–Yang): `k²` distinct positive reals with sum
`1` have a monotonic subsequence with sum at least `1/k`. -/
theorem weighted_erdos_szekeres (k : ℕ) (hk : 0 < k) (x : Fin (k ^ 2) → ℝ)
    (hx : Injective x) (hx' : ∀ i, 0 < x i) (hsum : (∑ i, x i) = 1) :
    ∃ S ∈ Erdos1026.monotonicSubsequenceSums x, 1 / (k : ℝ) ≤ S := by
  obtain ⟨S, hS, hsq, hS0⟩ := exists_sum_sq_le x hx hx'
  refine ⟨S, hS, ?_⟩
  have hcs := sq_sum_le x
  rw [hsum] at hcs
  push_cast at hcs
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk']
  nlinarith [mul_nonneg hS0 hk'.le]

/-- Every `c ≤ 1` is admissible: `(∑ xᵢ)/√n ≤ S`. -/
theorem mem_admissibleConstants {c : ℝ} (hc : c ≤ 1) : c ∈ Erdos1026.admissibleConstants := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 1] with n hn x hx hpos
  obtain ⟨S, hS, hsq, hS0⟩ := exists_sum_sq_le x hx hpos
  refine ⟨S, hS, ?_⟩
  have hcs := sq_sum_le x
  have hsum0 : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => (hpos i).le
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hss := Real.sq_sqrt hn'.le
  have key : ∑ i, x i ≤ S * Real.sqrt n := by
    by_contra! h
    have h0 : 0 ≤ S * Real.sqrt n := mul_nonneg hS0 hsqrt.le
    have : (S * Real.sqrt n) ^ 2 < (∑ i, x i) ^ 2 := by gcongr
    nlinarith
  calc (c - ε) / Real.sqrt n * ∑ i, x i ≤ 1 / Real.sqrt n * ∑ i, x i := by
        gcongr
        linarith
    _ = (∑ i, x i) / Real.sqrt n := by ring
    _ ≤ S := by rw [div_le_iff₀ hsqrt]; exact key

/-- `Erdos1026.erdos_1026`: the best constant is `1`. -/
theorem erdos_1026 : IsGreatest Erdos1026.admissibleConstants 1 :=
  ⟨mem_admissibleConstants le_rfl, ErdosSwarm.Erdos1026.one_mem_upperBounds⟩

/-- `Erdos1026.erdos_1026.variants.lower_bound`: Hanani's constant `1/√2` is admissible. -/
theorem lower_bound : 1 / Real.sqrt 2 ∈ Erdos1026.admissibleConstants := by
  refine mem_admissibleConstants ?_
  rw [div_le_one (by positivity)]
  exact Real.one_le_sqrt.2 (by norm_num)

end ErdosSwarm.Erdos1026Weighted
