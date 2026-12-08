import ErdosSwarm.Erdos28
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Counting sums below a cutoff for Erdős problem 28

Write `F(n) = |A ∩ [0,n)|`. The initial-segment bound in `ErdosSwarm.Erdos28`
counts all unordered pairs in a prefix. Subdividing the prefix of length `q * m`
into `q` blocks uses the extra constraint on the second summand once the block
of the first is known. Partial summation then turns bounds on the prefix counts
at the block endpoints into a bound for the number of representable sums. A strict
mesh margin forces one of those endpoints above the given square-root envelope.
-/

open AdditiveCombinatorics Filter Finset
open scoped Classical Pointwise

namespace ErdosSwarm.Erdos28

/-- Number of elements of `A` strictly below `n`. -/
noncomputable def prefixCount (A : Set ℕ) (n : ℕ) : ℕ := (A ∩ Set.Iio n).ncard

@[simp] theorem prefixCount_zero (A : Set ℕ) : prefixCount A 0 = 0 := by
  simp [prefixCount]

private noncomputable def prefixFinset (A : Set ℕ) (n : ℕ) : Finset ℕ :=
  (range n).filter (· ∈ A)

@[simp] private theorem mem_prefixFinset {A : Set ℕ} {n a : ℕ} :
    a ∈ prefixFinset A n ↔ a ∈ A ∧ a < n := by
  simp [prefixFinset, and_comm]

@[simp] private theorem card_prefixFinset (A : Set ℕ) (n : ℕ) :
    (prefixFinset A n).card = prefixCount A n := by
  rw [← Set.ncard_coe_finset, prefixCount]
  congr 1
  ext
  simp

private theorem prefixFinset_mono (A : Set ℕ) {m n : ℕ} (h : m ≤ n) :
    prefixFinset A m ⊆ prefixFinset A n := by
  intro a ha
  obtain ⟨haA, ham⟩ := mem_prefixFinset.mp ha
  exact mem_prefixFinset.mpr ⟨haA, ham.trans_le h⟩

private theorem prefixCount_mono (A : Set ℕ) : Monotone (prefixCount A) := by
  intro m n h
  simpa using card_le_card (prefixFinset_mono A h)

/-- Summing the counts above two retains their full excess. The deficit at a
singleton representation costs one diagonal, and each missing sum costs two. -/
theorem ordered_pair_cover_with_excess (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (L : ℕ) :
    2 * L + (∑ n ∈ range L, (sumRep A n - 2)) ≤
      (∑ n ∈ range L, sumRep A n) + prefixCount A L + 2 * (A + A)ᶜ.ncard := by
  let diagonal := fun n : ℕ => Even n ∧ n / 2 ∈ A
  have hd : ((range L).filter diagonal).card ≤ prefixCount A L := by
    rw [← card_prefixFinset]
    apply card_le_card_of_injOn (· / 2)
    · intro n hn
      obtain ⟨hnL, _, ha⟩ := mem_filter.mp hn
      exact mem_prefixFinset.mpr ⟨ha, (Nat.div_le_self _ _).trans_lt (mem_range.mp hnL)⟩
    · intro i hi j hj hij
      have hei := Nat.even_iff.mp (mem_filter.mp hi).2.1
      have hej := Nat.even_iff.mp (mem_filter.mp hj).2.1
      change i / 2 = j / 2 at hij
      omega
  have he : ((range L).filter fun n => n ∉ A + A).card ≤ (A + A)ᶜ.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun n hn => hA.mem_toFinset.mpr (mem_filter.mp hn).2
  have hpoint (n : ℕ) : 2 + (sumRep A n - 2) ≤ sumRep A n + (if diagonal n then 1 else 0) +
      (if n ∉ A + A then 2 else 0) := by
    by_cases hn : n ∈ A + A
    · have hpos : 0 < sumRep A n := by
        obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hn
        rw [sumRep_def, card_pos]
        exact ⟨(a, b), by simp [ha, hb, hab]⟩
      by_cases hone : sumRep A n = 1
      · have hdiag : diagonal n := (sumRep_odd_iff A n).mp (hone ▸ odd_one)
        rw [hone, if_pos hdiag, if_neg (not_not_intro hn)]
      · simp only [hn, not_true_eq_false, if_false, add_zero]
        omega
    · simp only [hn, not_false_eq_true, if_true]
      omega
  have hsum := sum_le_sum (s := range L) fun n _ => hpoint n
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hsum
  rw [sum_boole (R := ℕ) diagonal (range L)] at hsum
  simp only [Nat.cast_id, ← sum_filter, sum_const, smul_eq_mul] at hsum
  calc
    2 * L + (∑ n ∈ range L, (sumRep A n - 2)) =
        L * 2 + (∑ n ∈ range L, (sumRep A n - 2)) := by rw [Nat.mul_comm 2 L]
    _ ≤ (∑ n ∈ range L, sumRep A n) + ((range L).filter diagonal).card +
        ((range L).filter fun n => n ∉ A + A).card * 2 := hsum
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left hd _) (by omega)

private theorem ordered_pair_cover (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (L : ℕ) :
    2 * L ≤ (∑ n ∈ range L, sumRep A n) + prefixCount A L + 2 * (A + A)ᶜ.ncard :=
  (Nat.le_add_right ..).trans (ordered_pair_cover_with_excess A hA L)

/-- If the first summand is in block `j`, the second is below `(q - j) * m`.
The resulting staircase bounds the number of ordered pairs with sum below `q * m`. -/
theorem sum_sumRep_le_mesh (A : Set ℕ) (q m : ℕ) :
    (∑ n ∈ range (q * m), sumRep A n) ≤
      ∑ j ∈ range q, (prefixCount A ((j + 1) * m) - prefixCount A (j * m)) *
        prefixCount A ((q - j) * m) := by
  obtain rfl | hm := Nat.eq_zero_or_pos m
  · simp
  let L := q * m
  let pairs := prefixFinset A L ×ˢ prefixFinset A L
  let total := fun p : ℕ × ℕ => p.1 + p.2
  have hfiber (n : ℕ) (hn : n ∈ range L) :
      sumRep A n = (pairs.filter fun p => total p = n).card := by
    rw [sumRep_def]
    congr 1
    ext ⟨a, b⟩
    simp only [pairs, total, mem_filter, mem_antidiagonal, mem_product, mem_prefixFinset]
    have hnL := mem_range.mp hn
    constructor
    · rintro ⟨hs, ha, hb⟩
      exact ⟨⟨⟨ha, by omega⟩, ⟨hb, by omega⟩⟩, hs⟩
    · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hs⟩
      exact ⟨hs, ha, hb⟩
  let block := fun j => prefixFinset A ((j + 1) * m) \ prefixFinset A (j * m)
  let rect := fun j => block j ×ˢ prefixFinset A ((q - j) * m)
  have hcover : (pairs.filter fun p => total p ∈ range L) ⊆ (range q).biUnion rect := by
    rintro ⟨a, b⟩ hp
    obtain ⟨hpairs, hsum⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hpairs
    obtain ⟨haA, haL⟩ := mem_prefixFinset.mp ha
    have hab : a + b < q * m := mem_range.mp hsum
    let j := a / m
    have hj : j < q := (Nat.div_lt_iff_lt_mul hm).mpr haL
    have hlo : j * m ≤ a := Nat.div_mul_le_self a m
    have hhi : a < (j + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self j)
    have hsplit : (q - j) * m + j * m = q * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj.le]
    refine mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_product.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact mem_prefixFinset.mpr ⟨haA, hhi⟩
    · exact fun h => hlo.not_gt (mem_prefixFinset.mp h).2
    · exact mem_prefixFinset.mpr ⟨(mem_prefixFinset.mp hb).1, by omega⟩
  rw [sum_congr rfl hfiber, sum_card_fiberwise_eq_card_filter]
  refine (card_le_card hcover).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro j _
  have hsub := prefixFinset_mono A (Nat.mul_le_mul_right m (Nat.le_succ j))
  simp [rect, block, card_sdiff_of_subset hsub]

/-- The block containing the first summand bounds the admissible second summands.
The last two terms account for diagonal representations and exceptional sums. -/
theorem finite_mesh_bound (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (q m : ℕ) :
    2 * (q * m) ≤
      (∑ j ∈ range q, (prefixCount A ((j + 1) * m) - prefixCount A (j * m)) *
        prefixCount A ((q - j) * m)) + prefixCount A (q * m) + 2 * (A + A)ᶜ.ncard :=
  (ordered_pair_cover A hA (q * m)).trans
    (Nat.add_le_add_right (Nat.add_le_add_right (sum_sumRep_le_mesh A q m) _) _)

/-- The unnormalized upper sum for the quarter-circle area, using the subdivision
points `√(j/q)`. Dividing by `q` normalizes both axes to the unit interval. -/
noncomputable def meshCoeff (q : ℕ) : ℝ :=
  ∑ j ∈ range q, (Real.sqrt (j + 1) - Real.sqrt j) * Real.sqrt (q - j : ℕ)

/-- Partial summation compares the increments of two prefix counts when the
weights decrease. The boundary term records the unused prefix allowance. -/
private theorem sum_increments_le {q : ℕ} {f g w : ℕ → ℝ} (hzero : f 0 = g 0)
    (hfg : ∀ j ≤ q, f j ≤ g j) (hw : Antitone w) (hw₀ : ∀ j, 0 ≤ w j) :
    (∑ j ∈ range q, (f (j + 1) - f j) * w j) ≤
      ∑ j ∈ range q, (g (j + 1) - g j) * w j := by
  have aux (n : ℕ) (hn : n ≤ q) :
      (∑ j ∈ range n, (f (j + 1) - f j) * w j) + (g n - f n) * w n ≤
        ∑ j ∈ range n, (g (j + 1) - g j) * w j := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have hprev := ih ((Nat.le_succ n).trans hn)
      rw [sum_range_succ, sum_range_succ]
      have hstep := mul_le_mul_of_nonneg_left (hw (Nat.le_succ n))
        (sub_nonneg.mpr (hfg (n + 1) hn))
      linarith only [hprev, hstep]
  exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (hfg q le_rfl)) (hw₀ q))).trans
    (aux q le_rfl)

/-- The staircase area obtained from increasing endpoint counts. -/
noncomputable def prefixMeshSum (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range q, (f (j + 1) - f j) * f (q - j)

/-- Increasing the endpoint counts increases the staircase area. The second
factor decreases with the block index, so partial summation handles the first. -/
theorem prefixMeshSum_mono {q : ℕ} {f g : ℕ → ℝ} (hf : Monotone f) (hg : Monotone g)
    (hz : f 0 = g 0) (hg₀ : 0 ≤ g 0) (hfg : ∀ j ≤ q, f j ≤ g j) :
    prefixMeshSum q f ≤ prefixMeshSum q g := by
  classical
  calc
    _ ≤ ∑ j ∈ range q, (f (j + 1) - f j) * g (q - j) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _ (Nat.sub_le _ _))
        (sub_nonneg.mpr (hf (Nat.le_succ j)))
    _ ≤ _ := sum_increments_le hz hfg (fun _ _ h => hg (Nat.sub_le_sub_left h q))
      (fun j => hg₀.trans (hg (Nat.zero_le (q - j))))

/-- Any increasing upper envelope for the prefix counts on a mesh bounds
the total number of ordered representations below its last endpoint. -/
theorem sum_sumRep_le_prefixMeshSum (A : Set ℕ) (q m : ℕ) {g : ℕ → ℝ}
    (hg : Monotone g) (hg₀ : g 0 = 0)
    (hcap : ∀ j ≤ q, (prefixCount A (j * m) : ℝ) ≤ g j) :
    ((∑ n ∈ range (q * m), sumRep A n : ℕ) : ℝ) ≤ prefixMeshSum q g := by
  let f := fun j : ℕ => (prefixCount A (j * m) : ℝ)
  have hf : Monotone f := fun _ _ h =>
    Nat.cast_le.mpr (prefixCount_mono A (Nat.mul_le_mul_right m h))
  have hblocks (j : ℕ) := prefixCount_mono A (Nat.mul_le_mul_right m (Nat.le_succ j))
  calc
    _ ≤ prefixMeshSum q f := by
      simpa only [prefixMeshSum, f, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (hblocks _)] using
        (Nat.cast_le (α := ℝ)).mpr (sum_sumRep_le_mesh A q m)
    _ ≤ _ := prefixMeshSum_mono hf hg (by simp [f, hg₀]) hg₀.ge hcap

private theorem prefix_le_on_mesh {A : Set ℕ} {q m : ℕ} {c : ℝ}
    (hcap : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      (prefixCount A (j * m) : ℝ) ≤ c * Real.sqrt (j * m : ℕ)) {j : ℕ} (hj : j ≤ q) :
    (prefixCount A (j * m) : ℝ) ≤ c * Real.sqrt j * Real.sqrt m := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · simpa only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg j), mul_assoc] using hcap j hjpos hj

/-- A square-root envelope at the positive endpoints bounds the total ordered
representation count through the mesh coefficient. -/
theorem sum_sumRep_le_meshCoeff_of_prefix_le (A : Set ℕ) (q m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hcap : ∀ j : ℕ, 1 ≤ j → j ≤ q →
      (prefixCount A (j * m) : ℝ) ≤ c * Real.sqrt (j * m : ℕ)) :
    ((∑ n ∈ range (q * m), sumRep A n : ℕ) : ℝ) ≤ c ^ 2 * m * meshCoeff q := by
  let g := fun j : ℕ => c * Real.sqrt j * Real.sqrt m
  have hg : Monotone g := by
    intro i j hij
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hij)) hc) (Real.sqrt_nonneg _)
  have hsum := sum_sumRep_le_prefixMeshSum A q m hg (by simp [g])
    (fun j hj => prefix_le_on_mesh hcap (j := j) hj)
  have heval : (∑ j ∈ range q, (g (j + 1) - g j) * g (q - j)) =
      c ^ 2 * (m : ℝ) * meshCoeff q := by
    unfold meshCoeff
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [g]
    rw [Nat.cast_add_one]
    conv_rhs => rw [← Real.sq_sqrt (Nat.cast_nonneg m)]
    ring
  exact hsum.trans_eq heval

/-- At a given block width, if the mesh deficit exceeds the diagonal and exception
terms, at least one of its positive endpoints exceeds the square-root envelope. -/
theorem exists_prefixCount_gt_of_mesh_margin (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {q m : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hmargin : c * Real.sqrt q * Real.sqrt m + 2 * ((A + A)ᶜ.ncard : ℝ) <
      (2 * (q : ℝ) - c ^ 2 * meshCoeff q) * m) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧ c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  by_contra! hcap
  have hcover : 2 * ((q : ℝ) * m) ≤ ((∑ n ∈ range (q * m), sumRep A n : ℕ) : ℝ) +
      (prefixCount A (q * m) : ℝ) + 2 * ((A + A)ᶜ.ncard : ℝ) := by
    exact_mod_cast ordered_pair_cover A hA (q * m)
  linarith only [hcover, sum_sumRep_le_meshCoeff_of_prefix_le A q m hc hcap,
    prefix_le_on_mesh hcap le_rfl, hmargin]

/-- A fixed mesh with positive deficit has a dense endpoint at every sufficiently
large block width. -/
theorem eventually_exists_prefixCount_gt_of_mesh (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (hmesh : c ^ 2 * meshCoeff q < 2 * (q : ℝ)) :
    ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ) := by
  let δ := 2 * (q : ℝ) - c ^ 2 * meshCoeff q
  let exceptionTerm : ℝ := 2 * ((A + A)ᶜ.ncard : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hmesh
  have he : 0 ≤ exceptionTerm := by
    dsimp [exceptionTerm]
    positivity
  have hsqrt : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsqrt.eventually_gt_atTop ((c * Real.sqrt q + exceptionTerm) / δ),
    eventually_ge_atTop q] with m hm hqm
  apply exists_prefixCount_gt_of_mesh_margin A hA hc
  have h₁ : 1 ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hq.trans_le hqm)
  have hpos : 0 < Real.sqrt (m : ℝ) := zero_lt_one.trans_le h₁
  calc
    c * Real.sqrt q * Real.sqrt m + exceptionTerm ≤
        (c * Real.sqrt q + exceptionTerm) * Real.sqrt m := by
      nlinarith only [mul_nonneg he (sub_nonneg.mpr h₁)]
    _ < (Real.sqrt m * δ) * Real.sqrt m :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hm) hpos
    _ = δ * m := by rw [mul_comm (Real.sqrt _) δ, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- A positive endpoint at every sufficiently large block width gives arbitrarily
large prefixes above the same envelope. -/
theorem frequently_prefixCount_gt_of_eventually_endpoints {A : Set ℕ} {q : ℕ} {c : ℝ}
    (h : ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, 1 ≤ j ∧ j ≤ q ∧
      c * Real.sqrt (j * m : ℕ) < (prefixCount A (j * m) : ℝ)) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) := by
  rw [frequently_atTop]
  intro B
  obtain ⟨m, hm, j, hj, _, hcount⟩ := ((eventually_ge_atTop B).and h).exists
  exact ⟨j * m, hm.trans (Nat.le_mul_of_pos_left _ hj), hcount⟩

/-- If the finite-mesh coefficient rules out the envelope `c √n`, arbitrarily
large prefixes of every cofinite additive basis exceed that envelope. -/
theorem frequently_prefixCount_gt_of_mesh (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 ≤ c)
    (hmesh : c ^ 2 * meshCoeff q < 2 * (q : ℝ)) :
    ∃ᶠ n : ℕ in atTop, c * Real.sqrt n < (prefixCount A n : ℝ) :=
  frequently_prefixCount_gt_of_eventually_endpoints
    (eventually_exists_prefixCount_gt_of_mesh A hA hq hc hmesh)

/-- The four-block upper sum before normalization. -/
theorem meshCoeff_four : meshCoeff 4 = 2 + 2 * Real.sqrt 6 - 2 * Real.sqrt 3 := by
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  norm_num [meshCoeff, sum_range_succ]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Every cofinite additive basis exceeds the prefix envelope `(3/2)√n` infinitely often. -/
theorem frequently_three_halves_sqrt_lt_prefixCount (A : Set ℕ) (hA : (A + A)ᶜ.Finite) :
    ∃ᶠ n : ℕ in atTop, (3 / 2 : ℝ) * Real.sqrt n < (prefixCount A n : ℝ) := by
  apply frequently_prefixCount_gt_of_mesh A hA (q := 4) (by decide) (by norm_num)
  rw [meshCoeff_four]
  have h6 : Real.sqrt 6 < (49 : ℝ) / 20 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h3 : (17 : ℝ) / 10 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  norm_num
  linarith

end ErdosSwarm.Erdos28
