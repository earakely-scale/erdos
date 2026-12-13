import FormalConjectures.ErdosProblems.«1130»

/-!
# Erdős Problem 1130: Erdős's bound `Υ < √n`

Formal Conjectures states `erdos_1130.variants.erdos_sqrt` (Erdős 1947, Theorem 2): for `n ≥ 2`
nodes `-1 ≤ x₁ < ⋯ < xₙ ≤ 1`, the smallest of the local maxima of the Lebesgue function over the
`n + 1` gaps is `< √n`. We prove the stronger statement that some gap *between two nodes* has
local maximum `< √n` (`exists_interior_gapMax_lt`, `minInteriorGapMax_lt_sqrt`).

Write `n = m + 1`, `ℓ_k` for the Lagrange basis polynomials and `Q = ∑ ℓ_k²`.
* At a node, `L = 1 < √n` (`lebesgueFunction_node`). By Cauchy–Schwarz `L² ≤ n Q`, so
  `L(t) ≥ √n` forces `Q(t) ≥ 1` (`one_le_sum_sq`).
* `F = Q - 1` has degree `≤ 2m`, vanishes at the nodes, and its coefficient of `X^(2m)` is
  `∑ lc(ℓ_k)² > 0` (`coeff_F_pos`).
* Suppose each of the `m` gaps `[x_g, x_{g+1}]` has a point `p_g` with `L(p_g) ≥ √n`. Then
  `p_g` is strictly inside its gap, and the `2m + 1` points `x₀ < p₀ < x₁ < ⋯ < p_{m-1} < x_m`
  are distinct. Since `deg F < 2m + 1`, the coefficient of `X^(2m)` equals the divided difference
  `∑_z F(z) / ∏_{z' ≠ z} (z - z')` (`Lagrange.coeff_eq_sum`). The node terms vanish, each `F(p_g)`
  is `≥ 0`, and each denominator at `p_g` is negative: pairing `p_h` with `x_h` for `h ≠ g` gives
  positive factors, and the two unpaired factors are `p_g - x_g > 0` and `p_g - x_m < 0`
  (`prod_erase_neg`). So the coefficient is `≤ 0`, a contradiction.
-/

namespace ErdosSwarm.Erdos1130

open _root_.Erdos1129 _root_.Erdos1130 Polynomial

/-- The Lebesgue function equals `1` at every node. -/
lemma lebesgueFunction_node {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    lebesgueFunction x (x j) = 1 := by
  unfold lebesgueFunction
  rw [Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j), abs_one]
  · intro k _ hkj
    rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), abs_zero]
  · simp

/-- The sum of squares of the Lagrange basis polynomials equals `1` at every node. -/
lemma sum_sq_node {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (j : Fin n) :
    ∑ k, ((Lagrange.basis Finset.univ x k).eval (x j)) ^ 2 = 1 := by
  rw [Finset.sum_eq_single j]
  · rw [Lagrange.eval_basis_self hx.injOn (Finset.mem_univ j), one_pow]
  · intro k _ hkj
    rw [Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j), zero_pow two_ne_zero]
  · simp

/-- Cauchy–Schwarz: if `L(t) ≥ √n` then `∑ ℓ_k(t)² ≥ 1`. -/
lemma one_le_sum_sq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {t : ℝ}
    (h : Real.sqrt n ≤ lebesgueFunction x t) :
    1 ≤ ∑ k, ((Lagrange.basis Finset.univ x k).eval t) ^ 2 := by
  have cs : lebesgueFunction x t ^ 2 ≤
      n * ∑ k, ((Lagrange.basis Finset.univ x k).eval t) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun k => |(Lagrange.basis Finset.univ x k).eval t|)
    simpa [lebesgueFunction, sq_abs] using this
  have hsq : (n : ℝ) ≤ lebesgueFunction x t ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  by_contra hlt
  have := mul_lt_mul_of_pos_left (not_le.mp hlt) hnpos
  linarith

/-- `F = ∑ ℓ_k² - 1`. -/
noncomputable def F {n : ℕ} (x : Fin n → ℝ) : ℝ[X] :=
  ∑ k, (Lagrange.basis Finset.univ x k) ^ 2 - 1

lemma eval_F {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    (F x).eval t = ∑ k, ((Lagrange.basis Finset.univ x k).eval t) ^ 2 - 1 := by
  simp [F, eval_finsetSum]

lemma natDegree_F_le {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : Function.Injective x) :
    (F x).natDegree ≤ 2 * m := by
  unfold F
  refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  refine natDegree_pow_le.trans ?_
  rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ k)]
  simp [mul_comm]

lemma coeff_F_pos {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : Function.Injective x) :
    0 < (F x).coeff (2 * m) := by
  unfold F
  rw [coeff_sub, finsetSum_coeff, coeff_one, if_neg (by omega), sub_zero]
  refine Finset.sum_pos (fun k _ => ?_) Finset.univ_nonempty
  have hdeg : (Lagrange.basis Finset.univ x k).natDegree = m := by
    rw [Lagrange.natDegree_basis hx.injOn (Finset.mem_univ k)]
    simp
  rw [coeff_pow_of_natDegree_le hdeg.le]
  have hne : (Lagrange.basis Finset.univ x k).coeff m ≠ 0 := by
    have := leadingCoeff_ne_zero.2 (Lagrange.basis_ne_zero hx.injOn (Finset.mem_univ k))
    rwa [leadingCoeff, hdeg] at this
  positivity

/-- The denominator of the divided difference at an interior point `p g` is negative. -/
lemma prod_erase_neg {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x) {p : Fin m → ℝ}
    (hp : ∀ g, x g.castSucc < p g ∧ p g < x g.succ) (hpm : StrictMono p) (g : Fin m) :
    ∏ j ∈ (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).erase (Sum.inr g),
      (Sum.elim x p (Sum.inr g) - Sum.elim x p j) < 0 := by
  classical
  set f : Fin (m + 1) ⊕ Fin m → ℝ := fun j => Sum.elim x p (Sum.inr g) - Sum.elim x p j
  set f' : Fin (m + 1) ⊕ Fin m → ℝ := fun j => if j = Sum.inr g then 1 else f j
  have h1 : ∏ j ∈ (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).erase (Sum.inr g), f j =
      ∏ j, f' j := by
    rw [← Finset.mul_prod_erase Finset.univ f' (Finset.mem_univ (Sum.inr g))]
    simp only [f', if_pos rfl, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
  change ∏ j ∈ (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).erase (Sum.inr g), f j < 0
  rw [h1, Fintype.prod_sum_type, Fin.prod_univ_castSucc]
  simp only [f', f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, if_false, Sum.inr.injEq]
  have hlast : p g - x (Fin.last m) < 0 := by
    have : x g.succ ≤ x (Fin.last m) := hx.monotone (Fin.le_last _)
    linarith [(hp g).2]
  have hpos : 0 < ∏ h : Fin m, ((p g - x h.castSucc) * if h = g then 1 else p g - p h) := by
    refine Finset.prod_pos fun h _ => ?_
    by_cases hhg : h = g
    · subst hhg
      simp only [if_true]
      linarith [(hp h).1]
    · rw [if_neg hhg]
      rcases lt_or_gt_of_ne hhg with hlt | hgt
      · have h1 : x h.castSucc < p g := by
          have : x h.castSucc ≤ x g.castSucc := hx.monotone (by simpa using hlt.le)
          linarith [(hp g).1]
        have h2 : p h < p g := hpm hlt
        exact mul_pos (by linarith) (by linarith)
      · have h1 : p g < x h.castSucc := by
          have : x g.succ ≤ x h.castSucc := hx.monotone (by
            rw [Fin.le_def]; simp; omega)
          linarith [(hp g).2]
        have h2 : p g < p h := hpm hgt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [Finset.prod_mul_distrib] at hpos
  calc (∏ i : Fin m, (p g - x i.castSucc)) * (p g - x (Fin.last m)) *
        ∏ i : Fin m, (if i = g then 1 else p g - p i)
      = ((∏ i : Fin m, (p g - x i.castSucc)) * ∏ i : Fin m, (if i = g then 1 else p g - p i)) *
          (p g - x (Fin.last m)) := by ring
    _ < 0 := mul_neg_of_pos_of_neg hpos hlast

/-- No node set has, in every gap between consecutive nodes, a point where `L ≥ √n`. -/
lemma not_all_gaps_large {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    {p : Fin m → ℝ} (hp : ∀ g, x g.castSucc ≤ p g ∧ p g ≤ x g.succ)
    (hL : ∀ g, Real.sqrt (m + 1 : ℕ) ≤ lebesgueFunction x (p g)) : False := by
  classical
  have hsqrt : (1 : ℝ) < Real.sqrt (m + 1 : ℕ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one (by push_cast; exact_mod_cast (by omega : 1 < m + 1))
  -- `p g` is not a node
  have hpx : ∀ g j, p g ≠ x j := by
    intro g j hgj
    have := hL g
    rw [hgj, lebesgueFunction_node hx.injective] at this
    linarith
  have hp' : ∀ g, x g.castSucc < p g ∧ p g < x g.succ := fun g =>
    ⟨lt_of_le_of_ne (hp g).1 (hpx g _).symm, lt_of_le_of_ne (hp g).2 (hpx g _)⟩
  have hpm : StrictMono p := by
    intro g h hgh
    have : x g.succ ≤ x h.castSucc := hx.monotone (by rw [Fin.le_def]; simp; omega)
    linarith [(hp' g).2, (hp' h).1]
  set v : Fin (m + 1) ⊕ Fin m → ℝ := Sum.elim x p
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)) := by
    intro a _ b _ hab
    rcases a with a | a <;> rcases b with b | b
    · simp only [v, Sum.elim_inl] at hab; rw [hx.injective hab]
    · exact absurd hab.symm (hpx b a)
    · exact absurd hab (hpx a b)
    · simp only [v, Sum.elim_inr] at hab; rw [hpm.injective hab]
  have hcard : (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).card = 2 * m + 1 := by
    simp [Finset.card_univ, Fintype.card_sum]; omega
  have hdeg : (F x).degree < (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).card := by
    rw [hcard]
    exact (degree_le_of_natDegree_le (natDegree_F_le hx.injective)).trans_lt
      (by exact_mod_cast (by omega : 2 * m < 2 * m + 1))
  have key := Lagrange.coeff_eq_sum hv hdeg
  rw [hcard, show 2 * m + 1 - 1 = 2 * m by omega, Fintype.sum_sum_type] at key
  have hnode : ∀ j : Fin (m + 1), (F x).eval (v (Sum.inl j)) = 0 := by
    intro j
    simp only [v, Sum.elim_inl, eval_F, sum_sq_node hx.injective, sub_self]
  have hle : ∀ g : Fin m, (F x).eval (v (Sum.inr g)) /
      ∏ j ∈ (Finset.univ : Finset (Fin (m + 1) ⊕ Fin m)).erase (Sum.inr g),
        (v (Sum.inr g) - v j) ≤ 0 := by
    intro g
    refine div_nonpos_of_nonneg_of_nonpos ?_ (prod_erase_neg hx hp' hpm g).le
    simp only [v, Sum.elim_inr, eval_F]
    linarith [one_le_sum_sq (by omega) x (hL g)]
  simp only [hnode, zero_div, Finset.sum_const_zero, zero_add] at key
  have := Finset.sum_nonpos fun g (_ : g ∈ Finset.univ) => hle g
  linarith [coeff_F_pos hm hx.injective]

lemma extendedNodes_castSucc {m : ℕ} (x : Fin (m + 1) → ℝ) (g : Fin m) :
    extendedNodes x ((g : ℕ) + 1) = x g.castSucc := by
  rw [extendedNodes, dif_pos ⟨by omega, by omega⟩]
  congr 1

lemma extendedNodes_succ {m : ℕ} (x : Fin (m + 1) → ℝ) (g : Fin m) :
    extendedNodes x ((g : ℕ) + 1 + 1) = x g.succ := by
  rw [extendedNodes, dif_pos ⟨by omega, by omega⟩]
  congr 1

/-- **Some gap between two consecutive nodes has local maximum `< √n`.** -/
theorem exists_interior_gapMax_lt {m : ℕ} (hm : 1 ≤ m) {x : Fin (m + 1) → ℝ}
    (hx : IsNodeSet x) : ∃ g : Fin m, gapMax x ((g : ℕ) + 1) < Real.sqrt (m + 1 : ℕ) := by
  by_contra hcon'
  have hcon : ∀ g : Fin m, Real.sqrt (m + 1 : ℕ) ≤ gapMax x ((g : ℕ) + 1) :=
    fun g => not_lt.mp fun h => hcon' ⟨g, h⟩
  have hpt : ∀ g : Fin m, ∃ t, (x g.castSucc ≤ t ∧ t ≤ x g.succ) ∧
      Real.sqrt (m + 1 : ℕ) ≤ lebesgueFunction x t := by
    intro g
    have hab : x g.castSucc ≤ x g.succ := hx.1.monotone (Fin.castSucc_le_succ g)
    have hcont : Continuous (lebesgueFunction x) := by
      unfold lebesgueFunction
      exact continuous_finsetSum _ fun k _ => (Polynomial.continuous _).abs
    obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab)
      hcont.continuousOn
    refine ⟨t, ht, (hcon g).trans ?_⟩
    rw [gapMax, extendedNodes_castSucc, extendedNodes_succ]
    exact csSup_le ((Set.nonempty_Icc.2 hab).image _)
      (Set.forall_mem_image.2 fun s hs => hmax hs)
  choose p hp hL using hpt
  exact not_all_gaps_large hm hx.1 hp hL

/-- The smallest local maximum between consecutive nodes is `< √n`, for `n ≥ 2`. -/
theorem minInteriorGapMax_lt_sqrt (n : ℕ) (hn : 2 ≤ n) (x : Fin n → ℝ) (hx : IsNodeSet x) :
    minInteriorGapMax x < Real.sqrt n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg⟩ := exists_interior_gapMax_lt (by omega) hx
  exact (ciInf_le (Set.finite_range _).bddBelow (⟨g, by omega⟩ : Fin (m + 1 - 1))).trans_lt hg

/-- **Erdős's bound** (FC `erdos_1130.variants.erdos_sqrt`): `Υ(x) < √n` for `n ≥ 2`. -/
theorem erdos_sqrt : type_of% @Erdos1130.erdos_1130.variants.erdos_sqrt := by
  intro n hn x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg⟩ := exists_interior_gapMax_lt (by omega) hx
  exact (ciInf_le (Set.finite_range _).bddBelow (⟨g + 1, by omega⟩ : Fin (m + 1 + 1))).trans_lt hg

end ErdosSwarm.Erdos1130
