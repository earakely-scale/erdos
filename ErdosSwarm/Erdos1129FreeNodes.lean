import ErdosSwarm.Erdos1129ThreeNodes

/-!
# Erdős Problem 1129: free node sets do not have a unique minimiser

Formal Conjectures states `erdos_1129.variants.free_nodes_not_unique` ([RaVa15, Theorem 2.5]):
for `n ≥ 3`, the node sets `-1 ≤ x₁ < ⋯ < xₙ ≤ 1` with the smallest Lebesgue constant form an
uncountable set.

* **Existence** (`exists_isMinimiser`). Let `e` be the equispaced canonical nodes and
  `W(z) = ∑_j 1 / ∏_{m ≠ j} |z_j - z_m|`. Every node set has `Λ(x) ≤ 2ⁿ W(x)`
  (`lebesgueConstant_le`). If some pair of nodes of `y` is closer than `δ`, the leading
  coefficient of some `ℓ_i` has absolute value `≥ 1 / (δ 2ⁿ)`. By `Lagrange.coeff_eq_sum` at the
  nodes `e` it is also `≤ Λ(y) W(e)` (`inv_prod_le`). So for small `δ`, every node set outside
  `K_δ = {x ∈ [-1,1]ⁿ | gaps ≥ δ}` has `Λ ≥ 2ⁿ W(e) ≥ Λ(e)`. On the compact set `K_δ`, `Λ` is
  the supremum of a globally continuous function (`G`), so it attains its minimum.
* **Canonical minimiser** (`exists_canonical_minimiser`). The Lebesgue function is affine
  invariant (`lebesgueFunction_affine`), so stretching a minimiser onto `[-1, 1]` does not increase
  `Λ`.
* **Slack at the endpoints** (`one_lt_lebesgueConstant`). For `n ≥ 3`, `ℓ₂ < 0` on `(x₀, x₁)`
  while `∑ ℓ_k = 1`, so `Λ > 1 = L(±1)` for a canonical node set.
* **Shrinking** (`free_nodes_not_unique`). By continuity `L < Λ*` near `±1`, so `c • x*` is
  still a minimiser for all `c` in an interval `[c₀, 1]`, and these node sets are distinct.
-/

namespace ErdosSwarm.Erdos1129

open _root_.Erdos1129 Polynomial Finset

variable {n : ℕ}

-- The Lebesgue function.

lemma eval_basis (x : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    (Lagrange.basis univ x k).eval t = ∏ i ∈ univ.erase k, (t - x i) / (x k - x i) := by
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
  exact prod_congr rfl fun i _ => by rw [div_eq_inv_mul]

lemma lebesgueFunction_eq_abs (x : Fin n → ℝ) (t : ℝ) :
    lebesgueFunction x t = ∑ k, ∏ i ∈ univ.erase k, |t - x i| / |x k - x i| := by
  rw [lebesgueFunction_eq]
  refine sum_congr rfl fun k _ => ?_
  rw [abs_prod]
  exact prod_congr rfl fun i _ => abs_div _ _

lemma bddAbove_lebesgueFunction (x : Fin n → ℝ) :
    BddAbove (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_lebesgueFunction x)).bddAbove

lemma lebesgueConstant_le_of {x : Fin n → ℝ} {B : ℝ}
    (h : ∀ t ∈ Set.Icc (-1 : ℝ) 1, lebesgueFunction x t ≤ B) : lebesgueConstant x ≤ B :=
  csSup_le ((Set.nonempty_Icc.2 (by norm_num)).image _) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

/-- The Lebesgue function is invariant under affine changes of variable. -/
lemma lebesgueFunction_affine (x : Fin n → ℝ) {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    lebesgueFunction (fun i => a * x i + b) (a * t + b) = lebesgueFunction x t := by
  rw [lebesgueFunction_eq, lebesgueFunction_eq]
  refine sum_congr rfl fun k _ => congrArg _ (prod_congr rfl fun i _ => ?_)
  rw [show a * t + b - (a * x i + b) = a * (t - x i) by ring,
    show a * x k + b - (a * x i + b) = a * (x k - x i) by ring, mul_div_mul_left _ _ ha]

/-- The Lebesgue function equals `1` at every node. -/
lemma lebesgueFunction_node {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    lebesgueFunction x (x j) = 1 := by
  unfold lebesgueFunction
  rw [Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j), abs_one]
  · intro k _ hkj
    rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), abs_zero]
  · simp

-- Upper and lower bounds.

/-- `W(z) = ∑_j 1 / ∏_{m ≠ j} |z_j - z_m|`. -/
noncomputable def W (z : Fin n → ℝ) : ℝ := ∑ j, (∏ m ∈ univ.erase j, |z j - z m|)⁻¹

lemma prod_abs_sub_le {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (s : Finset (Fin n)) : ∏ i ∈ s, |t - x i| ≤ 2 ^ n := by
  have h1 : ∏ i ∈ s, |t - x i| ≤ 2 ^ s.card := by
    rw [← prod_const]
    refine prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
    have := hx i
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2, this.1, this.2]
  refine h1.trans (pow_le_pow_right₀ (by norm_num) ?_)
  exact (card_le_univ s).trans (by simp)

/-- Every node set has `Λ(x) ≤ 2ⁿ W(x)`. -/
lemma lebesgueConstant_le {x : Fin n → ℝ} (hx : IsNodeSet x) :
    lebesgueConstant x ≤ 2 ^ n * W x := by
  refine lebesgueConstant_le_of fun t ht => ?_
  rw [lebesgueFunction_eq_abs, W, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [prod_div_distrib, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (prod_abs_sub_le hx.2 ht _)
    (inv_nonneg.2 (prod_nonneg fun _ _ => abs_nonneg _))

lemma coeff_basis (y : Fin n → ℝ) (i : Fin n) :
    (Lagrange.basis univ y i).coeff (n - 1) = ∏ m ∈ univ.erase i, (y i - y m)⁻¹ := by
  have hcard : (univ.erase i).card = n - 1 := by simp
  simp only [Lagrange.basis, Lagrange.basisDivisor]
  rw [prod_mul_distrib, ← map_prod C, coeff_C_mul]
  have hmon : (∏ m ∈ univ.erase i, (X - C (y m))).Monic :=
    monic_prod_of_monic _ _ fun m _ => monic_X_sub_C _
  have hdeg : (∏ m ∈ univ.erase i, (X - C (y m))).natDegree = n - 1 := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  rw [← hdeg, hmon.coeff_natDegree, mul_one]

/-- The leading coefficient of `ℓ_i` is bounded by `Λ(y) W(z)` for any interpolation grid `z`. -/
lemma inv_prod_le {y : Fin n → ℝ} (hy : IsNodeSet y) {z : Fin n → ℝ} (hz : IsNodeSet z)
    (i : Fin n) : (∏ m ∈ univ.erase i, |y i - y m|)⁻¹ ≤ lebesgueConstant y * W z := by
  have hn : 0 < n := Fin.pos i
  have hdeg : (Lagrange.basis univ y i).degree < (univ : Finset (Fin n)).card := by
    refine (degree_le_of_natDegree_le (Lagrange.natDegree_basis hy.1.injective.injOn
      (mem_univ i)).le).trans_lt ?_
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast (show n - 1 < n by omega)
  have key := Lagrange.coeff_eq_sum hz.1.injective.injOn hdeg
  rw [card_univ, Fintype.card_fin, coeff_basis] at key
  have habs : (∏ m ∈ univ.erase i, |y i - y m|)⁻¹ = |∏ m ∈ univ.erase i, (y i - y m)⁻¹| := by
    rw [abs_prod, ← prod_inv_distrib]
    exact prod_congr rfl fun m _ => (abs_inv _).symm
  rw [habs, key, W, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_div, abs_prod, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (prod_nonneg fun _ _ => abs_nonneg _))
  refine le_trans ?_ (le_lebesgueConstant y (hz.2 j))
  unfold lebesgueFunction
  exact single_le_sum (f := fun k => |(Lagrange.basis univ y k).eval (z j)|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

/-- Two nodes closer than `δ` force a large Lebesgue constant. -/
lemma inv_le_of_close {y : Fin n → ℝ} (hy : IsNodeSet y) {z : Fin n → ℝ} (hz : IsNodeSet z)
    {δ : ℝ} (hδ : 0 < δ) {i j : Fin n} (hij : i ≠ j) (hclose : |y i - y j| ≤ δ) :
    (δ * 2 ^ n)⁻¹ ≤ lebesgueConstant y * W z := by
  refine le_trans ?_ (inv_prod_le hy hz i)
  have hpos : 0 < ∏ m ∈ univ.erase i, |y i - y m| :=
    prod_pos fun m hm => abs_pos.2 (sub_ne_zero.2 (hy.1.injective.ne (ne_of_mem_erase hm).symm))
  refine inv_anti₀ hpos ?_
  rw [← mul_prod_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_mul hclose (prod_abs_sub_le hy.2 (hy.2 i) _)
    (prod_nonneg fun _ _ => abs_nonneg _) hδ.le

-- Existence of a minimiser.

/-- The equispaced canonical nodes. -/
noncomputable def equi (n : ℕ) : Fin n → ℝ := fun i => -1 + 2 * (i : ℝ) / (n - 1)

lemma equi_gap (hn : 2 ≤ n) {i j : Fin n} (hij : i < j) :
    equi n i + 2 / (n - 1) ≤ equi n j := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hji : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  simp only [equi]
  have : 2 * (i : ℝ) / (n - 1) + 2 / (n - 1) ≤ 2 * (j : ℝ) / (n - 1) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn1.le
  linarith

lemma isNodeSet_equi (hn : 2 ≤ n) : IsNodeSet (equi n) := by
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨fun i j hij => lt_of_lt_of_le ?_ (equi_gap hn hij), fun i => ⟨?_, ?_⟩⟩
  · linarith [div_pos (two_pos (α := ℝ)) hn1]
  · simp only [equi]
    have : 0 ≤ 2 * (i : ℝ) / (n - 1) := div_nonneg (by positivity) hn1.le
    linarith
  · simp only [equi]
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have : 2 * (i : ℝ) / (n - 1) ≤ 2 := by
      rw [div_le_iff₀ hn1]; linarith
    linarith

/-- Node tuples in `[-1, 1]` whose gaps are at least `δ`. -/
def K (n : ℕ) (δ : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∀ i j, i < j → x i + δ ≤ x j}

lemma isCompact_K (δ : ℝ) : IsCompact (K n δ) := by
  have hsub : K n δ ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := fun x hx i _ => hx.1 i
  have hcl : IsClosed (K n δ) := by
    have : K n δ = (⋂ i, (fun x : Fin n → ℝ => x i) ⁻¹' Set.Icc (-1) 1) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {x : Fin n → ℝ | x i + δ ≤ x j} := by
      ext x; simp [K]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le ((continuous_apply i).add continuous_const) (continuous_apply j))
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub

lemma isNodeSet_of_mem_K {δ : ℝ} (hδ : 0 < δ) {x : Fin n → ℝ} (hx : x ∈ K n δ) : IsNodeSet x :=
  ⟨fun i j hij => by linarith [hx.2 i j hij], hx.1⟩

lemma le_abs_of_mem_K {δ : ℝ} {x : Fin n → ℝ} (hx : x ∈ K n δ) {i k : Fin n} (hik : i ≠ k) :
    δ ≤ |x k - x i| := by
  rcases lt_or_gt_of_ne hik with h | h
  · exact le_abs.2 (Or.inl (by linarith [hx.2 i k h]))
  · exact le_abs.2 (Or.inr (by linarith [hx.2 k i h]))

/-- A continuous majorant of the Lebesgue function that agrees with it on `K n δ`. -/
noncomputable def G (δ : ℝ) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, ∏ i ∈ univ.erase k, |t - x i| / max δ |x k - x i|

lemma continuous_G {δ : ℝ} (hδ : 0 < δ) : Continuous ↿(G (n := n) δ) := by
  show Continuous fun p : (Fin n → ℝ) × ℝ => G δ p.1 p.2
  unfold G
  refine continuous_finsetSum _ fun k _ => continuous_finsetProd _ fun i _ => ?_
  refine Continuous.div (continuous_snd.sub ((continuous_apply i).comp continuous_fst)).abs
    (continuous_const.max ((((continuous_apply k).comp continuous_fst).sub
      ((continuous_apply i).comp continuous_fst)).abs))
    fun p => (lt_of_lt_of_le hδ (le_max_left _ _)).ne'

lemma G_eq {δ : ℝ} {x : Fin n → ℝ} (hx : x ∈ K n δ) (t : ℝ) :
    G δ x t = lebesgueFunction x t := by
  rw [lebesgueFunction_eq_abs, G]
  refine sum_congr rfl fun k _ => prod_congr rfl fun i hi => ?_
  rw [max_eq_right (le_abs_of_mem_K hx (ne_of_mem_erase hi))]

lemma continuousOn_lebesgueConstant {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (lebesgueConstant (n := n)) (K n δ) := by
  have hc := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).continuous_sSup (f := G (n := n) δ) (continuous_G hδ)
  refine hc.continuousOn.congr fun x hx => ?_
  simp only [lebesgueConstant]
  rw [Set.image_congr fun t _ => G_eq hx t]

/-- For `n ≥ 2`, some node set has the smallest Lebesgue constant. -/
theorem exists_isMinimiser (hn : 2 ≤ n) : ∃ x : Fin n → ℝ, IsMinimiser x := by
  have he := isNodeSet_equi hn
  set w := W (equi n) with hw_def
  have hw : 0 < w := by
    refine sum_pos (fun j _ => inv_pos.2 (prod_pos fun m hm => abs_pos.2
      (sub_ne_zero.2 (he.1.injective.ne (ne_of_mem_erase hm).symm)))) ?_
    exact ⟨⟨0, by omega⟩, mem_univ _⟩
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set δ : ℝ := min (2 / ((n : ℝ) - 1)) ((2 ^ n * w) ^ 2)⁻¹ with hδ_def
  have hδ : 0 < δ := lt_min (div_pos two_pos hn1) (by positivity)
  have hδw : δ * (2 ^ n * w) ^ 2 ≤ 1 := by
    calc δ * (2 ^ n * w) ^ 2 ≤ ((2 ^ n * w) ^ 2)⁻¹ * (2 ^ n * w) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hδ2 : δ ≤ 2 / ((n : ℝ) - 1) := min_le_left _ _
  have heK : equi n ∈ K n δ := ⟨he.2, fun i j hij => by linarith [equi_gap hn hij]⟩
  obtain ⟨x, hxK, hmin⟩ := (isCompact_K δ).exists_isMinOn ⟨_, heK⟩
    (continuousOn_lebesgueConstant hδ)
  refine ⟨x, isNodeSet_of_mem_K hδ hxK, fun y hy => ?_⟩
  by_cases hyK : y ∈ K n δ
  · exact isMinOn_iff.1 hmin y hyK
  · have : ¬ ∀ i j, i < j → y i + δ ≤ y j := fun h => hyK ⟨hy.2, h⟩
    push Not at this
    obtain ⟨i, j, hij, hlt⟩ := this
    have hclose : |y i - y j| ≤ δ := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hy.1 hij))]; linarith
    have h1 := inv_le_of_close hy he hδ (ne_of_lt hij) hclose
    have hpos : 0 < δ * 2 ^ n := by positivity
    have h2 : 1 ≤ lebesgueConstant y * w * (δ * 2 ^ n) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    have hey : 2 ^ n * w ≤ lebesgueConstant y := by
      by_contra hcon
      push Not at hcon
      have h3 := mul_lt_mul_of_pos_right hcon (show 0 < w * (δ * 2 ^ n) by positivity)
      have h4 : 2 ^ n * w * (w * (δ * 2 ^ n)) = δ * (2 ^ n * w) ^ 2 := by ring
      have h5 : lebesgueConstant y * (w * (δ * 2 ^ n)) = lebesgueConstant y * w * (δ * 2 ^ n) := by
        ring
      linarith
    exact (isMinOn_iff.1 hmin _ heK).trans ((lebesgueConstant_le he).trans hey)

/-- For `n ≥ 2`, some canonical node set is a minimiser. -/
theorem exists_canonical_minimiser (hn : 2 ≤ n) :
    ∃ x : Fin n → ℝ, IsCanonical x ∧ IsMinimiser x := by
  obtain ⟨y, hy, hmin⟩ := exists_isMinimiser hn
  set i0 : Fin n := ⟨0, by omega⟩
  set il : Fin n := ⟨n - 1, by omega⟩
  have hfl : y i0 < y il := hy.1 (show i0 < il from Fin.mk_lt_mk.2 (by omega))
  have hmono : ∀ i, y i0 ≤ y i ∧ y i ≤ y il := fun i =>
    ⟨hy.1.monotone (show i0 ≤ i from Fin.mk_le_mk.2 (Nat.zero_le _) |>.trans le_rfl),
      hy.1.monotone (show i ≤ il from Fin.le_def.2 (by simp only [il]; omega))⟩
  set a := 2 / (y il - y i0) with ha_def
  have ha : 0 < a := div_pos two_pos (sub_pos.2 hfl)
  set b := -1 - a * y i0 with hb_def
  have hal : a * (y il - y i0) = 2 := div_mul_cancel₀ _ (sub_pos.2 hfl).ne'
  set x : Fin n → ℝ := fun i => a * y i + b with hx_def
  have hx0 : x i0 = -1 := by simp only [x, b]; ring
  have hxl : x il = 1 := by simp only [x, b]; linarith
  have hxnode : IsNodeSet x := by
    refine ⟨fun i j hij => by simp only [x]; linarith [mul_lt_mul_of_pos_left (hy.1 hij) ha],
      fun i => ⟨?_, ?_⟩⟩
    · rw [← hx0]; simp only [x]; linarith [mul_le_mul_of_nonneg_left (hmono i).1 ha.le]
    · rw [← hxl]; simp only [x]; linarith [mul_le_mul_of_nonneg_left (hmono i).2 ha.le]
  have hle : lebesgueConstant x ≤ lebesgueConstant y := by
    refine lebesgueConstant_le_of fun s hs => ?_
    have hst : s = a * ((s - b) / a) + b := by field_simp; ring
    rw [hst, lebesgueFunction_affine y ha.ne']
    refine le_lebesgueConstant y ⟨?_, ?_⟩
    · rw [le_div_iff₀ ha]
      have : -1 ≤ y i0 := (hy.2 i0).1
      have : a * y i0 + b = -1 := by simp only [b]; ring
      nlinarith [hs.1]
    · rw [div_le_iff₀ ha]
      have : y il ≤ 1 := (hy.2 il).2
      have : a * y il + b = 1 := by simp only [b]; linarith
      nlinarith [hs.2]
  exact ⟨x, ⟨hxnode, ⟨i0, hx0⟩, ⟨il, hxl⟩⟩, hxnode, fun z hz => hle.trans (hmin z hz)⟩

-- Slack at the endpoints and shrinking.

/-- For `n ≥ 3`, every node set has Lebesgue constant `> 1`: `ℓ₂ < 0` on `(x₀, x₁)`. -/
theorem one_lt_lebesgueConstant (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : IsNodeSet x) :
    1 < lebesgueConstant x := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : x i0 < x i1 := hx.1 (show i0 < i1 from Fin.mk_lt_mk.2 (by norm_num))
  have h12 : x i1 < x i2 := hx.1 (show i1 < i2 from Fin.mk_lt_mk.2 (by norm_num))
  set t := (x i0 + x i1) / 2 with ht_def
  have ht0 : x i0 < t := by linarith
  have ht1 : t < x i1 := by linarith
  have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [(hx.2 i0).1], by linarith [(hx.2 i1).2]⟩
  have hneg : (Lagrange.basis univ x i2).eval t < 0 := by
    rw [eval_basis, ← mul_prod_erase _ _ (mem_erase.2 ⟨(show i1 ≠ i2 by
      simp [i1, i2, Fin.ext_iff]), mem_univ i1⟩)]
    refine mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (sub_pos.2 h12))
      (prod_pos fun j hj => ?_)
    have hj1 : j ≠ i1 := ne_of_mem_erase hj
    have hj2 : j ≠ i2 := ne_of_mem_erase (mem_of_mem_erase hj)
    have hj1' : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
    have hj2' : j.val ≠ 2 := fun h => hj2 (Fin.ext h)
    rcases (show j.val = 0 ∨ 3 ≤ j.val by omega) with h | h
    · have : j = i0 := Fin.ext h
      rw [this]
      exact div_pos (by linarith) (sub_pos.2 (h01.trans h12))
    · have hj1x : x i1 < x j := hx.1 (show i1 < j from Fin.lt_def.2 (by simp [i1]; omega))
      have hj2x : x i2 < x j := hx.1 (show i2 < j from Fin.lt_def.2 (by simp [i2]; omega))
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hsum : ∑ k, (Lagrange.basis univ x k).eval t = 1 := by
    rw [← eval_finsetSum, Lagrange.sum_basis hx.1.injective.injOn ⟨i0, mem_univ _⟩, eval_one]
  have hlt : ∑ k, (Lagrange.basis univ x k).eval t < lebesgueFunction x t :=
    sum_lt_sum (fun k _ => le_abs_self _) ⟨i2, mem_univ _, by rw [abs_of_neg hneg]; linarith⟩
  linarith [le_lebesgueConstant x htI]

/-- **Erdős #1129, free nodes** ([RaVa15, Theorem 2.5]): for `n ≥ 3` there are uncountably many
node sets in `[-1, 1]` with the smallest Lebesgue constant. -/
theorem free_nodes_not_unique :
    type_of% @_root_.Erdos1129.erdos_1129.variants.free_nodes_not_unique := by
  intro n hn
  obtain ⟨x, ⟨hxn, ⟨jm, hjm⟩, ⟨jp, hjp⟩⟩, hmin⟩ := exists_canonical_minimiser (n := n) (by omega)
  set L := lebesgueConstant x with hL_def
  have hL : 1 < L := one_lt_lebesgueConstant hn hxn
  have hc := continuous_lebesgueFunction x
  have hinj := hxn.1.injective
  have hopen : IsOpen {u : ℝ | lebesgueFunction x u < L} := isOpen_lt hc continuous_const
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.1 hopen 1
    (show lebesgueFunction x 1 < L by rw [← hjp, lebesgueFunction_node hinj]; exact hL)
  obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.1 hopen (-1)
    (show lebesgueFunction x (-1) < L by rw [← hjm, lebesgueFunction_node hinj]; exact hL)
  set η := min ε1 ε2 with hη_def
  have hη : 0 < η := lt_min hε1 hε2
  have hη1 : η ≤ ε1 := min_le_left _ _
  have hη2 : η ≤ ε2 := min_le_right _ _
  set c0 := 1 / (1 + η / 2) with hc0_def
  have hc0 : 0 < c0 := by positivity
  have hc01 : c0 < 1 := by rw [hc0_def, div_lt_one (by positivity)]; linarith
  have hmaps : Set.MapsTo (fun c : ℝ => fun i => c * x i) (Set.Icc c0 1)
      {y : Fin n → ℝ | IsMinimiser y} := by
    intro c hc
    have hcpos : 0 < c := hc0.trans_le hc.1
    have hnode : IsNodeSet (fun i => c * x i) := by
      refine ⟨fun i j hij => mul_lt_mul_of_pos_left (hxn.1 hij) hcpos, fun i => ?_⟩
      have := hxn.2 i
      constructor <;> nlinarith [this.1, this.2, hc.2]
    refine ⟨hnode, fun y hy => le_trans ?_ (hmin.2 y hy)⟩
    refine lebesgueConstant_le_of fun s hs => ?_
    have hsc : c * (s / c) = s := by field_simp
    have haff := lebesgueFunction_affine x hcpos.ne' 0 (s / c)
    simp only [add_zero, hsc] at haff
    rw [haff]
    set u := s / c with hu_def
    by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
    · exact le_lebesgueConstant x hu
    · have hub : |u| ≤ 1 + η / 2 := by
        have h1 : |u| ≤ 1 / c := by
          rw [hu_def, abs_div, abs_of_pos hcpos]
          exact div_le_div_of_nonneg_right (abs_le.2 ⟨hs.1, hs.2⟩) hcpos.le
        have h2 : 1 / c ≤ 1 / c0 := one_div_le_one_div_of_le hc0 hc.1
        rw [hc0_def, one_div_one_div] at h2
        linarith
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      have hab := abs_le.1 hub
      rcases hu with hu | hu
      · have : u ∈ Metric.ball (-1 : ℝ) ε2 := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        exact (hb2 this).le
      · have : u ∈ Metric.ball (1 : ℝ) ε1 := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        exact (hb1 this).le
  have hinjφ : Set.InjOn (fun c : ℝ => fun i => c * x i) (Set.Icc c0 1) := by
    intro c _ d _ h
    have := congrFun h jp
    simp only [hjp, mul_one] at this
    exact this
  intro hcount
  have := hmaps.countable_of_injOn hinjφ hcount
  rw [Cardinal.Real.Icc_countable_iff] at this
  linarith

end ErdosSwarm.Erdos1129
