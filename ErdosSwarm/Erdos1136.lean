import FormalConjectures.ErdosProblems.«1136»

/-!
# Erdős #1136: sets with no sum `a + b` equal to a power of two

FC `Erdos1136.AvoidsPowersOfTwo A` says `a + b ≠ 2 ^ k` for all `a, b ∈ A` and all `k`.
This module proves the four `research solved` statements of FC `1136.lean`.

* `multiples_of_three`: the multiples of `3` avoid powers of two (`3 ∤ 2 ^ k`) and have
  density `1/3` (`Nat.count_modEq_card`).
* `mueller`: Müller's set `{n | ∃ i, n ≡ 3·2^i [MOD 2^(i+2)]}` is the set of
  `n = 2^i (4q+3)`. Two such numbers `2^i u`, `2^j w` with `i ≤ j` sum to `2^i` times an odd
  number `≥ 3` when `i < j`, and to `2^(i+1)` times an odd number `≥ 3` when `i = j`. So no sum is
  a power of two. The density is `1/2`: the classes `i < K` are disjoint progressions of
  density `2^-(i+2)`, and the rest are multiples of `2^K`. This gives
  `|#(S ∩ [0,b)) - b/2| ≤ b/2^(K+1) + K + 1` for every `K`.
* `erdos_1136`: Müller's set has lower density `1/2 > 1/3`.
* `upper_bound`: if `A` avoids powers of two, then `n ↦ 2^k - n` maps `A ∩ [0, 2^k]` into the
  complement of `A` inside `[0, 2^k]`, so `#(A ∩ [0, 2^k)) ≤ 2^(k-1)`. The partial densities are
  `≤ 1/2` along `b = 2^k`, so the lower density is `≤ 1/2`.

The results are Müller's [Mu11]; the Lean proofs here are the swarm's own.
-/

open Set Filter Finset

namespace ErdosSwarm.Erdos1136

open _root_.Erdos1136

-- ### Density helpers

lemma partialDensity_univ_eq (S : Set ℕ) (b : ℕ) :
    S.partialDensity Set.univ b = ((S ∩ Set.Iio b).ncard : ℝ) / b := by
  simp [Set.partialDensity, Set.ncard_Iio_nat]

lemma ncard_inter_Iio (S : Set ℕ) [DecidablePred (· ∈ S)] (b : ℕ) :
    (S ∩ Set.Iio b).ncard = ((Finset.range b).filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext n
  simp [and_comm]

lemma hasDensity_of_forall_eventually {S : Set ℕ} {c : ℝ}
    (h : ∀ ε > 0, ∀ᶠ b : ℕ in atTop, |((S ∩ Set.Iio b).ncard : ℝ) / b - c| < ε) :
    S.HasDensity c := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h ε hε)
  exact ⟨N, fun b hb => by rw [Real.dist_eq, partialDensity_univ_eq]; exact hN b hb⟩

lemma cast_div_ge (b m : ℕ) (hm : 0 < m) : (b : ℝ) / m - 1 ≤ ((b / m : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod b m
  have h2 := Nat.mod_lt b hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [sub_le_iff_le_add, div_le_iff₀ hm']
  have h3 : (b : ℝ) = m * (b / m : ℕ) + (b % m : ℕ) := by exact_mod_cast h1.symm
  have h4 : ((b % m : ℕ) : ℝ) < m := by exact_mod_cast h2
  nlinarith

/-- An arithmetic progression of modulus `m` has `b/m ± 1` elements below `b`. -/
lemma card_filter_modEq_bounds {m : ℕ} (hm : 0 < m) (v b : ℕ) :
    (b : ℝ) / m - 1 ≤ (((Finset.range b).filter (· ≡ v [MOD m])).card : ℝ) ∧
      (((Finset.range b).filter (· ≡ v [MOD m])).card : ℝ) ≤ (b : ℝ) / m + 1 := by
  have h := Nat.count_modEq_card b hm v
  rw [Nat.count_eq_card_filter_range] at h
  rw [h]
  have h1 := cast_div_ge b m hm
  have h2 : ((b / m : ℕ) : ℝ) ≤ (b : ℝ) / m := Nat.cast_div_le
  split_ifs <;> push_cast <;> constructor <;> linarith

-- ### Multiples of three

theorem avoidsPowersOfTwo_multiples_three : AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} := by
  intro a ha b hb k hk
  have h3 : 3 ∣ 2 ^ k := by rw [← hk]; exact dvd_add ha hb
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem hasDensity_multiples_three : Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) := by
  apply hasDensity_of_forall_eventually
  intro ε hε
  filter_upwards [eventually_gt_atTop ⌈1 / ε⌉₊] with b hb
  have hb' : (1 / ε : ℝ) < b := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hb)
  have hbpos : (0 : ℝ) < b := lt_trans (by positivity) hb'
  have hset : ({n : ℕ | 3 ∣ n} ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (· ≡ 0 [MOD 3])).card := by
    rw [ncard_inter_Iio]
    congr 1
    ext n
    simp [Nat.modEq_zero_iff_dvd]
  obtain ⟨hlo, hhi⟩ := card_filter_modEq_bounds (m := 3) (by norm_num) 0 b
  rw [hset]
  set c := (((Finset.range b).filter (· ≡ 0 [MOD 3])).card : ℝ)
  have hlt : 1 / (b : ℝ) < ε := by
    rw [div_lt_iff₀ hbpos]
    rw [div_lt_iff₀ hε] at hb'
    linarith
  have heq : c / b - 1 / 3 = (c - (b : ℝ) / 3) / b := by field_simp
  rw [heq, abs_div, abs_of_pos hbpos]
  refine lt_of_le_of_lt ?_ hlt
  rw [div_le_div_iff_of_pos_right hbpos, abs_le]
  push_cast at hlo hhi
  constructor <;> linarith

/-- FC `erdos_1136.variants.multiples_of_three`. -/
theorem multiples_of_three :
    AvoidsPowersOfTwo {n : ℕ | 3 ∣ n} ∧ Set.HasDensity {n : ℕ | 3 ∣ n} (1 / 3) :=
  ⟨avoidsPowersOfTwo_multiples_three, hasDensity_multiples_three⟩

-- ### Müller's set

lemma modEq_iff {i n : ℕ} : n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)] ↔ ∃ q, n = 2 ^ i * (4 * q + 3) := by
  constructor
  · intro hi
    have hp : 0 < 2 ^ i := by positivity
    have hlt : 3 * 2 ^ i < 2 ^ (i + 2) := by rw [pow_add]; norm_num; linarith
    have hmod : n % 2 ^ (i + 2) = 3 * 2 ^ i := by
      rw [hi]
      exact Nat.mod_eq_of_lt hlt
    obtain ⟨q, hq⟩ : ∃ q, n / 2 ^ (i + 2) = q := ⟨_, rfl⟩
    have h := Nat.div_add_mod n (2 ^ (i + 2))
    rw [hmod, hq] at h
    refine ⟨q, ?_⟩
    rw [← h, pow_add]
    ring
  · rintro ⟨q, rfl⟩
    unfold Nat.ModEq
    rw [show 2 ^ i * (4 * q + 3) = 3 * 2 ^ i + 2 ^ (i + 2) * q by rw [pow_add]; ring,
      Nat.add_mul_mod_self_left]

lemma mem_muellerSet_iff {n : ℕ} : n ∈ muellerSet ↔ ∃ i q, n = 2 ^ i * (4 * q + 3) := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, modEq_iff.1 hi⟩
  · rintro ⟨i, hq⟩
    exact ⟨i, modEq_iff.2 hq⟩

lemma eq_one_of_odd_of_mul_eq_pow {i m k : ℕ} (hm : Odd m) (h : 2 ^ i * m = 2 ^ k) : m = 1 := by
  have hd : m ∣ 2 ^ k := Dvd.intro_left _ h
  exact Nat.Coprime.eq_one_of_dvd ((Nat.coprime_two_left.mpr hm).symm.pow_right k) hd

lemma sum_ne_pow {i j u w k : ℕ} (hij : i ≤ j) (hu : u % 4 = 3) (hw : w % 4 = 3) :
    2 ^ i * u + 2 ^ j * w ≠ 2 ^ k := by
  intro h
  rcases Nat.lt_or_ge i j with hlt | hge
  · obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
    have h' : 2 ^ i * (u + 2 * (2 ^ d * w)) = 2 ^ k := by rw [← h]; ring
    generalize 2 ^ d * w = X at h'
    have hodd : Odd (u + 2 * X) := Nat.odd_iff.2 (by omega)
    have := eq_one_of_odd_of_mul_eq_pow hodd h'
    omega
  · have hj : j = i := le_antisymm hge hij
    subst hj
    obtain ⟨t, ht⟩ : ∃ t, u + w = 2 * t := ⟨(u + w) / 2, by omega⟩
    have h' : 2 ^ (j + 1) * t = 2 ^ k := by rw [← h, ← mul_add, ht]; ring
    have hodd : Odd t := Nat.odd_iff.2 (by omega)
    have := eq_one_of_odd_of_mul_eq_pow hodd h'
    omega

theorem avoidsPowersOfTwo_muellerSet : AvoidsPowersOfTwo muellerSet := by
  intro a ha b hb k hk
  obtain ⟨i, q, rfl⟩ := mem_muellerSet_iff.1 ha
  obtain ⟨j, r, rfl⟩ := mem_muellerSet_iff.1 hb
  rcases le_total i j with hij | hji
  · exact sum_ne_pow (u := 4 * q + 3) (w := 4 * r + 3) hij (by omega) (by omega) hk
  · exact sum_ne_pow (u := 4 * r + 3) (w := 4 * q + 3) hji (by omega) (by omega)
      (by rw [add_comm]; exact hk)

/-- An element of the class `i` is not divisible by `2^(i+1)`. -/
lemma not_dvd_of_modEq {i n : ℕ} (h : n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]) : ¬ 2 ^ (i + 1) ∣ n := by
  obtain ⟨q, rfl⟩ := modEq_iff.1 h
  rw [pow_succ]
  intro hd
  have := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ i)).1 hd
  omega

lemma pow_dvd_of_modEq {i n : ℕ} (h : n ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)]) : 2 ^ i ∣ n := by
  obtain ⟨q, rfl⟩ := modEq_iff.1 h
  exact dvd_mul_right _ _

lemma sum_geom (x : ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range K, x / 2 ^ (i + 2) = x / 2 - x / 2 ^ (K + 1) := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The class `i` of Müller's set below `b`. -/
def cls (b i : ℕ) : Finset ℕ := (Finset.range b).filter (· ≡ 3 * 2 ^ i [MOD 2 ^ (i + 2)])

lemma cls_disjoint (b : ℕ) : (Set.univ : Set ℕ).PairwiseDisjoint (cls b) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro n hni hnj
  simp only [cls, Finset.mem_filter] at hni hnj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact not_dvd_of_modEq hni.2
      ((Nat.pow_dvd_pow 2 (by omega : i + 1 ≤ j)).trans (pow_dvd_of_modEq hnj.2))
  · exact not_dvd_of_modEq hnj.2
      ((Nat.pow_dvd_pow 2 (by omega : j + 1 ≤ i)).trans (pow_dvd_of_modEq hni.2))

open Classical in
lemma card_mueller_bounds (b K : ℕ) :
    (b : ℝ) / 2 - b / 2 ^ (K + 1) - K ≤
        (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) ∧
      (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ) ≤
        (b : ℝ) / 2 + b / 2 ^ (K + 1) + K + 1 := by
  set M := (Finset.range b).filter (· ∈ muellerSet)
  have hcls : ∀ i, (b : ℝ) / 2 ^ (i + 2) - 1 ≤ ((cls b i).card : ℝ) ∧
      ((cls b i).card : ℝ) ≤ (b : ℝ) / 2 ^ (i + 2) + 1 := by
    intro i
    have := card_filter_modEq_bounds (m := 2 ^ (i + 2)) (by positivity) (3 * 2 ^ i) b
    push_cast at this
    exact this
  have hU : ((Finset.range K).biUnion (cls b)).card = ∑ i ∈ Finset.range K, (cls b i).card :=
    Finset.card_biUnion (fun i _ j _ hij => cls_disjoint b (Set.mem_univ i) (Set.mem_univ j) hij)
  have hsum_lo : (b : ℝ) / 2 - b / 2 ^ (K + 1) - K ≤
      ((∑ i ∈ Finset.range K, (cls b i).card : ℕ) : ℝ) := by
    push_cast
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range K) => (hcls i).1)
    rw [Finset.sum_sub_distrib, sum_geom] at this
    simpa using this
  have hsum_hi : ((∑ i ∈ Finset.range K, (cls b i).card : ℕ) : ℝ) ≤
      (b : ℝ) / 2 - b / 2 ^ (K + 1) + K := by
    push_cast
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.range K) => (hcls i).2)
    rw [Finset.sum_add_distrib, sum_geom] at this
    simpa using this
  -- lower bound: the classes `i < K` lie in `M`
  have hsub : (Finset.range K).biUnion (cls b) ⊆ M := by
    intro n hn
    simp only [Finset.mem_biUnion, cls, Finset.mem_filter] at hn
    obtain ⟨i, -, hnb, hi⟩ := hn
    exact Finset.mem_filter.2 ⟨hnb, i, hi⟩
  -- upper bound: the rest of `M` are multiples of `2^K`
  set G := (Finset.range b).filter (· ≡ 0 [MOD 2 ^ K])
  have hsup : M ⊆ (Finset.range K).biUnion (cls b) ∪ G := by
    intro n hn
    obtain ⟨hnb, i, hi⟩ := Finset.mem_filter.1 hn
    rcases Nat.lt_or_ge i K with hiK | hiK
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hiK, Finset.mem_filter.2 ⟨hnb, hi⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hnb, ?_⟩)
      exact Nat.modEq_zero_iff_dvd.2 ((Nat.pow_dvd_pow 2 hiK).trans (pow_dvd_of_modEq hi))
  have hG := (card_filter_modEq_bounds (m := 2 ^ K) (by positivity) 0 b).2
  push_cast at hG
  have h1 : (((Finset.range K).biUnion (cls b)).card : ℝ) ≤ (M.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (M.card : ℝ) ≤ (((Finset.range K).biUnion (cls b)).card : ℝ) + (G.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsup).trans (Finset.card_union_le _ _)
  rw [hU] at h1 h2
  have hK : (b : ℝ) / 2 ^ K = 2 * (b / 2 ^ (K + 1)) := by rw [pow_succ]; field_simp
  constructor <;> linarith

theorem hasDensity_muellerSet : muellerSet.HasDensity (1 / 2) := by
  classical
  apply hasDensity_of_forall_eventually
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_gt_atTop ⌈2 * (K + 1) / ε⌉₊] with b hb
  have hb' : (2 * (K + 1) / ε : ℝ) < b := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hb)
  have hbpos : (0 : ℝ) < b := lt_trans (by positivity) hb'
  rw [ncard_inter_Iio]
  obtain ⟨hlo, hhi⟩ := card_mueller_bounds b K
  set c := (((Finset.range b).filter (· ∈ muellerSet)).card : ℝ)
  have hKb : (K + 1 : ℝ) < b * (ε / 2) := by
    rw [div_lt_iff₀ hε] at hb'
    linarith
  have hgeom : (b : ℝ) / 2 ^ (K + 1) ≤ b * (ε / 2) := by
    have h1 : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2) ^ K :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [div_eq_mul_one_div (b : ℝ), ← one_div_pow]
    exact mul_le_mul_of_nonneg_left (h1.trans hK.le) hbpos.le
  have heq : c / b - 1 / 2 = (c - (b : ℝ) / 2) / b := by field_simp
  rw [heq, abs_div, abs_of_pos hbpos, div_lt_iff₀ hbpos, abs_lt]
  constructor <;> nlinarith

/-- FC `erdos_1136.variants.mueller`. -/
theorem mueller : AvoidsPowersOfTwo muellerSet ∧ muellerSet.HasDensity (1 / 2) :=
  ⟨avoidsPowersOfTwo_muellerSet, hasDensity_muellerSet⟩

/-- FC `erdos_1136`: Müller's set has lower density `1/2 > 1/3`. -/
theorem erdos_1136 : ∃ A : Set ℕ, (1 / 3 : ℝ) < A.lowerDensity ∧ AvoidsPowersOfTwo A := by
  refine ⟨muellerSet, ?_, avoidsPowersOfTwo_muellerSet⟩
  have : muellerSet.lowerDensity = 1 / 2 := hasDensity_muellerSet.liminf_eq
  rw [this]
  norm_num

-- ### Müller's upper bound

open Classical in
/-- If `A` avoids powers of two then `#(A ∩ [0, 2^k]) ≤ 2^(k-1)` for `k ≥ 1`. -/
lemma card_le_of_avoids {A : Set ℕ} (hA : AvoidsPowersOfTwo A) (k : ℕ) :
    2 * ((Finset.range (2 ^ k + 1)).filter (· ∈ A)).card ≤ 2 ^ k + 1 := by
  set U := (Finset.range (2 ^ k + 1)).filter (· ∈ A)
  have hinj : Set.InjOn (fun n => 2 ^ k - n) U := by
    intro x hx y hy hxy
    simp only [U, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    omega
  have himg : U.image (fun n => 2 ^ k - n) ⊆ Finset.range (2 ^ k + 1) := by
    intro n hn
    simp only [Finset.mem_image] at hn
    obtain ⟨m, -, rfl⟩ := hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.sub_le _ _))
  have hdisj : Disjoint U (U.image (fun n => 2 ^ k - n)) := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, hm, hmn⟩ := Finset.mem_image.1 hn'
    simp only [U, Finset.mem_filter, Finset.mem_range] at hn hm
    refine hA n hn.2 m hm.2 k ?_
    rw [← hmn]
    exact Nat.sub_add_cancel (Nat.lt_succ_iff.1 hm.1)
  have hsub : U ∪ U.image (fun n => 2 ^ k - n) ⊆ Finset.range (2 ^ k + 1) :=
    Finset.union_subset (Finset.filter_subset (· ∈ A) _) himg
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
    Finset.card_range] at hcard
  omega

/-- FC `erdos_1136.variants.upper_bound`. -/
theorem upper_bound (A : Set ℕ) (hA : AvoidsPowersOfTwo A) : A.lowerDensity ≤ 1 / 2 := by
  classical
  unfold Set.lowerDensity
  refine Filter.liminf_le_of_frequently_le ?_ ?_
  · rw [Filter.frequently_atTop]
    intro N
    refine ⟨2 ^ (N + 1), (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num)
      (by omega)), ?_⟩
    rw [partialDensity_univ_eq, ncard_inter_Iio]
    have h := card_le_of_avoids hA (N + 1)
    have hsub : (Finset.range (2 ^ (N + 1))).filter (· ∈ A) ⊆
        (Finset.range (2 ^ (N + 1) + 1)).filter (· ∈ A) :=
      Finset.filter_subset_filter _ (fun x hx => Finset.mem_range.2
        (Nat.lt_succ_of_lt (Finset.mem_range.1 hx)))
    have h2 := Finset.card_le_card hsub
    have hp : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [pow_succ]; ring
    have h3 : ((Finset.range (2 ^ (N + 1))).filter (· ∈ A)).card ≤ 2 ^ N := by omega
    have hpos : (0 : ℝ) < 2 ^ (N + 1) := by positivity
    rw [div_le_iff₀ (by exact_mod_cast hpos)]
    have h4 : (((Finset.range (2 ^ (N + 1))).filter (· ∈ A)).card : ℝ) ≤ 2 ^ N := by
      exact_mod_cast h3
    have hq : (1 / 2 : ℝ) * 2 ^ (N + 1) = 2 ^ N := by ring
    push_cast
    linarith
  · exact Filter.isBoundedUnder_of ⟨0, fun b => by
      rw [partialDensity_univ_eq]; positivity⟩

end ErdosSwarm.Erdos1136
