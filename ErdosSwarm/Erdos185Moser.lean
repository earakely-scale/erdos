import FormalConjectures.ErdosProblems.«185»

/-!
# Erdős #185 `variants.moser`: `3ⁿ/√n = O(f₃(n))`

FC `Erdos185.f3 n` is the largest size of a subset of `{0,1,2}ⁿ` with no three distinct points on
a line of `ℝⁿ`. Moser's bound `f₃(n) ≫ 3ⁿ/√n` follows from a sphere argument.

* **Spheres are line-free.** Put `sphereQ p = ∑ᵢ (pᵢ - 1)²`, the squared distance from the
  centre `(1,…,1)`. Along a line, `sphereQ (t • v + p) - sphereQ p = t (2B + tC)` with
  `C = ∑ vᵢ²` (`sphereQ_line`). This vanishes for at most one `t ≠ 0` when `v ≠ 0`, so three
  distinct collinear points never share a value of `sphereQ`
  (`not_collinear_of_sphereQ_eq`).
* **Level sets.** A point `x ∈ {0,1,2}ⁿ` has `sphereQ x = #{i | xᵢ ≠ 1}`, so the level set
  `level n m` (exactly `m` coordinates `≠ 1`) has no three collinear points and
  `#(level n m) ≤ f3 n` (`card_level_le_f3`).
* **Concentration.** With `g = (1, -2, 1)` on `Fin 3`, `G x = ∑ᵢ g(xᵢ) = 3·#{i | xᵢ ≠ 1} - 2n`
  and `∑ₓ G(x)² = 2n·3ⁿ` (`sum_sq_G`, induction over `Fin.consEquiv`). By Chebyshev at least
  half of the `3ⁿ` points have `G(x)² ≤ 4n`. Those points lie in at most `4⌊√n⌋ + 3` level
  sets, so `3ⁿ ≤ 2(4⌊√n⌋ + 3)·f3 n` (`three_pow_le_f3`), and `3ⁿ/√n ≤ 14·f3 n` for `n ≥ 1`.
-/

namespace ErdosSwarm.Erdos185

open Finset

/-- Squared Euclidean distance from the centre `(1, …, 1)`. -/
noncomputable def sphereQ {n : ℕ} (p : Fin n → ℝ) : ℝ := ∑ i, (p i - 1) ^ 2

/-- `sphereQ` along a line through `p` with direction `v`. -/
theorem sphereQ_line {n : ℕ} (p v : Fin n → ℝ) (t : ℝ) :
    sphereQ (t • v + p) =
      sphereQ p + t * (2 * ∑ i, v i * (p i - 1) + t * ∑ i, v i ^ 2) := by
  have h : ∀ i, ((t • v + p) i - 1) ^ 2 =
      (p i - 1) ^ 2 + (2 * t) * (v i * (p i - 1)) + t ^ 2 * v i ^ 2 := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [sphereQ, h, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- A line meets a sphere in at most two points: three distinct points with the same `sphereQ`
are not collinear. -/
theorem not_collinear_of_sphereQ_eq {n : ℕ} {p q r : Fin n → ℝ} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hq : sphereQ q = sphereQ p) (hr : sphereQ r = sphereQ p) :
    ¬ Collinear ℝ ({p, q, r} : Set (Fin n → ℝ)) := by
  intro h
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨t₁, ht₁⟩ := hv q (by simp)
  obtain ⟨t₂, ht₂⟩ := hv r (by simp)
  rw [vadd_eq_add] at ht₁ ht₂
  have e₁ := sphereQ_line p v t₁
  have e₂ := sphereQ_line p v t₂
  rw [← ht₁, hq] at e₁
  rw [← ht₂, hr] at e₂
  have h₁ : t₁ ≠ 0 := by
    rintro rfl
    apply hpq
    rw [ht₁, zero_smul, zero_add]
  have h₂ : t₂ ≠ 0 := by
    rintro rfl
    apply hpr
    rw [ht₂, zero_smul, zero_add]
  have f₁ : 2 * ∑ i, v i * (p i - 1) + t₁ * ∑ i, v i ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_left h₁
  have f₂ : 2 * ∑ i, v i * (p i - 1) + t₂ * ∑ i, v i ^ 2 = 0 :=
    (mul_eq_zero.1 (by linarith)).resolve_left h₂
  have hC : ∑ i, v i ^ 2 ≠ 0 := by
    intro hC0
    have hv0 : v = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).1 hC0 i
        (Finset.mem_univ _)
      simpa using this
    apply hpq
    rw [ht₁, hv0, smul_zero, zero_add]
  have ht : t₁ = t₂ := by
    have h3 : (t₁ - t₂) * ∑ i, v i ^ 2 = 0 := by linarith
    have := (mul_eq_zero.1 h3).resolve_right hC
    linarith
  apply hqr
  rw [ht₁, ht₂, ht]

/-- The real point of `ℝⁿ` attached to `x ∈ {0,1,2}ⁿ`, as in FC's statement. -/
def toReal {n : ℕ} (x : Fin n → Fin 3) : Fin n → ℝ := fun i => ((x i : ℕ) : ℝ)

theorem toReal_injective {n : ℕ} : Function.Injective (toReal (n := n)) := by
  intro x y h
  funext i
  have := congrFun h i
  simp only [toReal, Nat.cast_inj] at this
  exact Fin.ext this

/-- The number of coordinates of `x` different from `1`. -/
def offCount {n : ℕ} (x : Fin n → Fin 3) : ℕ := #(univ.filter fun i => x i ≠ 1)

theorem sphereQ_toReal {n : ℕ} (x : Fin n → Fin 3) : sphereQ (toReal x) = offCount x := by
  have h : ∀ a : Fin 3, (((a : ℕ) : ℝ) - 1) ^ 2 = if a ≠ 1 then 1 else 0 := by
    intro a
    fin_cases a <;> norm_num
  simp only [sphereQ, toReal, h, offCount]
  rw [Finset.sum_boole]

/-- The points of `{0,1,2}ⁿ` with exactly `m` coordinates different from `1`. -/
def level (n m : ℕ) : Finset (Fin n → Fin 3) := univ.filter fun x => offCount x = m

/-- No three distinct points of a level set are collinear (in FC's form). -/
theorem level_lineFree (n m : ℕ) :
    ∀ x ∈ level n m, ∀ y ∈ level n m, ∀ z ∈ level n m, x ≠ y → x ≠ z → y ≠ z →
      ¬ Collinear ℝ ({fun i => ((x i : ℕ) : ℝ), fun i => ((y i : ℕ) : ℝ),
        fun i => ((z i : ℕ) : ℝ)} : Set (Fin n → ℝ)) := by
  intro x hx y hy z hz hxy hxz hyz
  simp only [level, mem_filter, mem_univ, true_and] at hx hy hz
  have hq := sphereQ_toReal y
  have hr := sphereQ_toReal z
  have hp := sphereQ_toReal x
  refine not_collinear_of_sphereQ_eq (p := toReal x) (q := toReal y) (r := toReal z)
    (toReal_injective.ne hxy) (toReal_injective.ne hxz) (toReal_injective.ne hyz) ?_ ?_
  · rw [hq, hp, hx, hy]
  · rw [hr, hp, hx, hz]

/-- Every level set is a candidate in the definition of `f3`. -/
theorem card_level_le_f3 (n m : ℕ) : #(level n m) ≤ Erdos185.f3 n := by
  refine le_csSup ⟨3 ^ n, ?_⟩ ⟨level n m, level_lineFree n m, rfl⟩
  rintro k ⟨A, -, rfl⟩
  simpa [Fintype.card_fun] using A.card_le_univ

/-- The weight `g = (1, -2, 1)` on `Fin 3`; it has mean zero. -/
def g : Fin 3 → ℤ := ![1, -2, 1]

theorem g_eq (a : Fin 3) : g a = 3 * (if a ≠ 1 then 1 else 0) - 2 := by
  fin_cases a <;> rfl

theorem sum_g_eq {n : ℕ} (x : Fin n → Fin 3) : ∑ i, g (x i) = 3 * (offCount x : ℤ) - 2 * n := by
  simp only [g_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, offCount]
  rw [Finset.sum_boole]
  simp
  ring

/-- The second moment: `∑ₓ (∑ᵢ g(xᵢ))² = 2n·3ⁿ`. -/
theorem sum_sq_G (n : ℕ) : ∑ x : Fin n → Fin 3, (∑ i, g (x i)) ^ 2 = 2 * n * 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Fin 3).sum_comp, Fintype.sum_prod_type]
    have hcons : ∀ (a : Fin 3) (y : Fin n → Fin 3),
        ∑ i, g ((Fin.consEquiv fun _ => Fin 3) (a, y) i) = g a + ∑ i, g (y i) := by
      intro a y
      rw [Fin.sum_univ_succ]
      rfl
    simp only [hcons]
    have hrow : ∀ a : Fin 3, ∑ y : Fin n → Fin 3, (g a + ∑ i, g (y i)) ^ 2 =
        3 ^ n * g a ^ 2 + 2 * g a * (∑ y : Fin n → Fin 3, ∑ i, g (y i)) + 2 * n * 3 ^ n := by
      intro a
      rw [← ih]
      simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
      simp
    simp only [hrow, Fin.sum_univ_three]
    simp [g]
    ring

/-- At most `4⌊√n⌋ + 3` values of `m` satisfy `(3m - 2n)² ≤ 4n`. -/
theorem card_window_le (n : ℕ) :
    #((range (n + 1)).filter fun m : ℕ => ((3 * m : ℤ) - 2 * n) ^ 2 ≤ 4 * n) ≤
      4 * Nat.sqrt n + 3 := by
  set s := Nat.sqrt n
  have hlt : (n : ℤ) < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' n
    exact_mod_cast this
  have hmaps : ∀ m ∈ (range (n + 1)).filter fun m : ℕ => ((3 * m : ℤ) - 2 * n) ^ 2 ≤ 4 * n,
      ((3 * m : ℤ) - 2 * n) ∈ Icc (-(2 * (s : ℤ) + 1)) (2 * s + 1) := by
    intro m hm
    simp only [mem_filter] at hm
    have h2 : ((3 * m : ℤ) - 2 * n) ^ 2 < (2 * (s : ℤ) + 2) ^ 2 := by nlinarith [hm.2]
    have h3 := abs_lt_of_sq_lt_sq' h2 (by positivity)
    simp only [mem_Icc]
    constructor <;> linarith [h3.1, h3.2]
  have := Finset.card_le_card_of_injOn (fun m : ℕ => ((3 * m : ℤ) - 2 * n)) hmaps
    (by
      intro a _ b _ hab
      simp only at hab
      omega)
  rw [Int.card_Icc] at this
  omega

/-- Moser's bound in finite form: `3ⁿ ≤ 2(4⌊√n⌋ + 3)·f₃(n)`. -/
theorem three_pow_le_f3 (n : ℕ) : 3 ^ n ≤ 2 * (4 * Nat.sqrt n + 3) * Erdos185.f3 n := by
  classical
  set T := (univ : Finset (Fin n → Fin 3)).filter fun x => (∑ i, g (x i)) ^ 2 ≤ 4 * n
  set W := (range (n + 1)).filter fun m : ℕ => ((3 * m : ℤ) - 2 * n) ^ 2 ≤ 4 * n
  -- Chebyshev: the complement of `T` has fewer than `3ⁿ/2` points.
  have hcompl : 2 * #(univ.filter fun x : Fin n → Fin 3 => ¬ (∑ i, g (x i)) ^ 2 ≤ 4 * n) ≤
      3 ^ n := by
    set U := (univ : Finset (Fin n → Fin 3)).filter fun x => ¬ (∑ i, g (x i)) ^ 2 ≤ 4 * n
    have h1 : (#U : ℤ) * (4 * n + 1) ≤ ∑ x ∈ U, (∑ i, g (x i)) ^ 2 := by
      have := Finset.card_nsmul_le_sum U (fun x => (∑ i, g (x i)) ^ 2) (4 * n + 1) (by
        intro x hx
        simp only [U, mem_filter] at hx
        linarith [hx.2])
      rw [nsmul_eq_mul] at this
      linarith
    have h2 : ∑ x ∈ U, (∑ i, g (x i)) ^ 2 ≤ ∑ x : Fin n → Fin 3, (∑ i, g (x i)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    rw [sum_sq_G] at h2
    have h3 : (0 : ℤ) ≤ 3 ^ n := by positivity
    have h4 : (2 * #U : ℤ) ≤ 3 ^ n := by nlinarith
    exact_mod_cast h4
  have hsplit : #T + #(univ.filter fun x : Fin n → Fin 3 => ¬ (∑ i, g (x i)) ^ 2 ≤ 4 * n) =
      #(univ : Finset (Fin n → Fin 3)) := Finset.card_filter_add_card_filter_not _
  have hcard : #(univ : Finset (Fin n → Fin 3)) = 3 ^ n := by simp
  have hT : 3 ^ n ≤ 2 * #T := by omega
  -- `T` is covered by the level sets indexed by `W`.
  have hmaps : ∀ x ∈ T, offCount x ∈ W := by
    intro x hx
    simp only [T, mem_filter, mem_univ, true_and, sum_g_eq] at hx
    simp only [W, mem_filter, mem_range]
    refine ⟨?_, by exact_mod_cast hx⟩
    have : offCount x ≤ n := by
      simpa [offCount] using (card_filter_le (univ : Finset (Fin n)) fun i => x i ≠ 1)
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : ∀ m ∈ W, #(T.filter fun x => offCount x = m) ≤ Erdos185.f3 n := by
    intro m _
    refine le_trans (card_le_card ?_) (card_level_le_f3 n m)
    intro x hx
    simp only [mem_filter] at hx
    simp only [level, mem_filter, mem_univ, true_and]
    exact hx.2
  have hsum := Finset.sum_le_card_nsmul W _ _ hle
  rw [smul_eq_mul] at hsum
  have hW := card_window_le n
  calc 3 ^ n ≤ 2 * #T := hT
    _ ≤ 2 * (#W * Erdos185.f3 n) := by rw [hfib]; omega
    _ ≤ 2 * ((4 * Nat.sqrt n + 3) * Erdos185.f3 n) := by gcongr
    _ = 2 * (4 * Nat.sqrt n + 3) * Erdos185.f3 n := by ring

/-- **Erdős #185, Moser's bound** (FC `erdos_185.variants.moser`): `3ⁿ/√n = O(f₃(n))`. -/
theorem erdos_185_variants_moser : type_of% @Erdos185.erdos_185.variants.moser := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hs : (Nat.sqrt n : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have key : (3 : ℝ) ^ n ≤ 2 * (4 * Nat.sqrt n + 3) * Erdos185.f3 n := by
    exact_mod_cast three_pow_le_f3 n
  have hf : (0 : ℝ) ≤ Erdos185.f3 n := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hf, div_le_iff₀ (by positivity)]
  have : 2 * (4 * (Nat.sqrt n : ℝ) + 3) * Erdos185.f3 n ≤ 14 * √(n : ℝ) * Erdos185.f3 n :=
    mul_le_mul_of_nonneg_right (by linarith) hf
  nlinarith

end ErdosSwarm.Erdos185
