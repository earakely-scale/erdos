import ErdosSwarm.Erdos652Elekes

/-!
# Erdős #652: the upper half of `variants.order_sqrt`, `α_k ≤ 4√k`

Formal Conjectures states `erdos_652.variants.order_sqrt`: `α_k = Θ(√k)`, from Elekes'
construction (upper half) and Mathialagan's bound (lower half). This module proves the upper
half: for `k ≥ 1` the constant `4√k` is admissible, so `α_k ≤ 4√k`.

The construction reuses the centres `cᵢ = (i, 0)`, `i < k`, and the points
`g(x, z) = (x, √(X² + z − x²))` of `ErdosSwarm.Erdos652.Elekes`, now on a `X × kX` rectangle:
`x < X` and `z < Z = kX`, with `X = ⌊√⌊n/k⌋⌋ + 1`, so `X · Z = kX² > n`. The squared distance
from `cᵢ` to `g(x, z)` is the integer `X² + z − 2ix + i² ∈ [X² − 2kX, X² + Z + k²]`, and
centre–centre squared distances lie in `[0, k²]`. So every centre determines at most
`2kX + Z + 2k² + 2 = 3kX + 2k² + 2` distances (`distinctDistancesFrom_centre_le_rect`).
Since `√k · ⌊√⌊n/k⌋⌋ ≤ √n`, this is at most `3√(kn) + 3k + 2k² + 2`, which is below `4√k · √n`
once `√n ≥ 2k² + 3k + 3` (`admissibleConstant_sqrt`).

* `gridPt_injOn_rect`: the grid points on `range X ×ˢ range Z` are pairwise distinct.
* `distinctDistancesFrom_centre_le_rect`: the distance count of a centre.
* `admissibleConstant_sqrt`: `AdmissibleConstant k (4 * √k)` for `k ≥ 1`.
* `alpha_le_sqrt`: `α_k ≤ 4√k` for `k ≥ 1`.
* `order_sqrt_upper`: `∃ C > 0, ∀ᶠ k, α_k ≤ C √k`.
* `order_sqrt_of_lower`: the lower half `∃ c > 0, ∀ᶠ k, c √k ≤ α_k` implies FC's
  `erdos_652.variants.order_sqrt`.
-/

namespace ErdosSwarm.Erdos652

open scoped EuclideanGeometry
open Filter Finset

/-- The grid points `g(x, z)` with `x < X`, `z < Z` (radicand `X² + z − x²`) are pairwise
distinct. -/
theorem gridPt_injOn_rect (X Z : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => gridPt X p.1 p.2) ↑(range X ×ˢ range Z) := by
  rintro ⟨x, z⟩ hp ⟨x', z'⟩ hp' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [gridPt_apply_zero, gridPt_apply_one] at h0 h1
  have hx : x = x' := by exact_mod_cast h0
  subst hx
  rw [Real.sqrt_inj (radicand_pos hp.1 z).le (radicand_pos hp.1 z').le] at h1
  have : (z : ℝ) = z' := by linarith
  have hz : z = z' := by exact_mod_cast this
  rw [hz]

/-- Every centre `cᵢ`, `i < k`, determines at most `2kX + Z + 2k² + 2` distances to a set made
of the `k` centres and grid points `g(x, z)` with `x < X`, `z < Z`. -/
theorem distinctDistancesFrom_centre_le_rect [DecidableEq ℝ²] {k X Z : ℕ} {T : Finset ℝ²}
    (hT : ∀ q ∈ T, ∃ x < X, ∃ z < Z, q = gridPt X x z) {i : ℕ} (hi : i < k) :
    distinctDistancesFrom (T ∪ (range k).image centre) (centre i) ≤
      2 * k * X + Z + 2 * k ^ 2 + 2 := by
  classical
  set S : Finset ℤ :=
    Icc ((X : ℤ) ^ 2 - 2 * k * X) ((X : ℤ) ^ 2 + Z + k ^ 2) ∪ Icc 0 ((k : ℤ) ^ 2) with hS
  have hsub : ((T ∪ (range k).image centre).erase (centre i)).image (fun q => dist q (centre i))
      ⊆ S.image (fun m : ℤ => Real.sqrt m) := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hd
    have hq' := (mem_erase.1 hq).2
    rw [mem_union] at hq'
    rcases hq' with hq' | hq'
    · obtain ⟨x, hx, z, hz, rfl⟩ := hT q hq'
      refine mem_image.2 ⟨_, ?_, (dist_gridPt_centre hx z i).symm⟩
      apply mem_union_left
      have hi' : (i : ℤ) ≤ k := by exact_mod_cast hi.le
      have hx' : (x : ℤ) ≤ X := by exact_mod_cast hx.le
      have hz' : (z : ℤ) ≤ Z := by exact_mod_cast hz.le
      have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
      have hz0 : (0 : ℤ) ≤ z := Int.natCast_nonneg z
      rw [mem_Icc]
      constructor <;> nlinarith [mul_le_mul hi' hx' hx0 (by omega : (0 : ℤ) ≤ k),
        mul_nonneg hi0 hx0, mul_le_mul hi' hi' hi0 (by omega : (0 : ℤ) ≤ k)]
    · obtain ⟨j, hj, rfl⟩ := mem_image.1 hq'
      refine mem_image.2 ⟨_, ?_, (dist_centre_centre i j).symm⟩
      apply mem_union_right
      have hi' : (i : ℤ) < k := by exact_mod_cast hi
      have hj' : (j : ℤ) < k := by exact_mod_cast mem_range.1 hj
      have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
      have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg j
      rw [mem_Icc]
      constructor
      · positivity
      · nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ k - (j - i)) (by omega : (0 : ℤ) ≤ k + (j - i))]
  have hcard : S.card ≤ 2 * k * X + Z + 2 * k ^ 2 + 2 := by
    refine (card_union_le _ _).trans ?_
    rw [Int.card_Icc, Int.card_Icc,
      show (X : ℤ) ^ 2 + Z + k ^ 2 + 1 - ((X : ℤ) ^ 2 - 2 * k * X) =
        ((Z + k ^ 2 + 1 + 2 * k * X : ℕ) : ℤ) by push_cast; ring,
      show (k : ℤ) ^ 2 + 1 - 0 = ((k ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, Int.toNat_natCast]
    omega
  unfold distinctDistancesFrom
  calc _ ≤ (S.image (fun m : ℤ => Real.sqrt m)).card := card_le_card (by convert hsub)
    _ ≤ S.card := card_image_le
    _ ≤ _ := hcard

/-- `√k · ⌊√⌊n/k⌋⌋ ≤ √n`. -/
theorem sqrt_mul_nat_sqrt_div_le (k n : ℕ) :
    Real.sqrt k * (Nat.sqrt (n / k) : ℝ) ≤ Real.sqrt n := by
  have hy : Nat.sqrt (n / k) * Nat.sqrt (n / k) * k ≤ n :=
    (Nat.mul_le_mul_right k (Nat.sqrt_le _)).trans (Nat.div_mul_le_self n k)
  have hy' : (Nat.sqrt (n / k) : ℝ) * Nat.sqrt (n / k) * k ≤ n := by exact_mod_cast hy
  rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith

/-- For `k ≥ 1`, the constant `4√k` is admissible: for `n ≥ (2k² + 3k + 3)²`, the `k` centres
and `n − k` points of the `X × kX` grid form `n` points, and each centre determines fewer than
`4√k · √n` distances. -/
theorem admissibleConstant_sqrt {k : ℕ} (hk : 1 ≤ k) :
    Erdos652.AdmissibleConstant k (4 * Real.sqrt k) := by
  classical
  have hk0 : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.2 (by exact_mod_cast hk)
  refine ⟨by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * k ^ 2 + 3 * k + 3) ^ 2)] with n hn
  set X := Nat.sqrt (n / k) + 1 with hX
  set Z := k * X with hZ
  set G : Finset ℝ² := (range X ×ˢ range Z).image (fun p => gridPt X p.1 p.2) with hG
  have hGcard : G.card = X * Z := by
    rw [hG, card_image_of_injOn (gridPt_injOn_rect X Z), card_product, card_range, card_range]
  have hkn : k ≤ n := by nlinarith
  have hnXZ : n < X * Z := by
    have h1 : n / k < X * X := Nat.lt_succ_sqrt (n / k)
    have h2 : n < k * (n / k + 1) := by
      have := Nat.div_add_mod n k
      have := Nat.mod_lt n (by omega : 0 < k)
      nlinarith
    calc n < k * (n / k + 1) := h2
      _ ≤ k * (X * X) := Nat.mul_le_mul_left k h1
      _ = X * Z := by rw [hZ]; ring
  obtain ⟨T, hTG, hTcard⟩ := exists_subset_card_eq (show n - k ≤ G.card by omega)
  have hT : ∀ q ∈ T, ∃ x < X, ∃ z < Z, q = gridPt X x z := by
    intro q hq
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := mem_image.1 (hTG hq)
    rw [mem_product, mem_range, mem_range] at hp
    exact ⟨x, hp.1, z, hp.2, rfl⟩
  set C : Finset ℝ² := (range k).image centre with hC
  have hCcard : C.card = k := by
    rw [hC, card_image_of_injective _ centre_injective, card_range]
  have hdisj : Disjoint T C := by
    rw [disjoint_left]
    intro q hq hqC
    obtain ⟨x, hx, z, -, rfl⟩ := hT q hq
    obtain ⟨i, -, hi⟩ := mem_image.1 hqC
    exact gridPt_ne_centre hx z i hi.symm
  refine ⟨T ∪ C, by rw [card_union_of_disjoint hdisj, hTcard, hCcard]; omega, ?_⟩
  have hay := sqrt_mul_nat_sqrt_div_le k n
  have hbig : ((2 * k ^ 2 + 3 * k + 3 : ℕ) : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hn
  push_cast at hbig
  have hkk : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt (Nat.cast_nonneg k)
  have hk1 : (1 : ℝ) ≤ Real.sqrt k := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  calc k = C.card := hCcard.symm
    _ ≤ _ := by
      refine card_le_card fun c hc => ?_
      rw [mem_filter]
      refine ⟨mem_union_right _ hc, ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      have hle := distinctDistancesFrom_centre_le_rect (k := k) (X := X) (Z := Z) hT
        (mem_range.1 hi)
      have hle' : (distinctDistancesFrom (T ∪ C) (centre i) : ℝ) ≤
          3 * k * ((Nat.sqrt (n / k) : ℝ) + 1) + 2 * k ^ 2 + 2 := by
        rw [hC]
        have : (distinctDistancesFrom (T ∪ (range k).image centre) (centre i) : ℝ) ≤
            ((2 * k * X + Z + 2 * k ^ 2 + 2 : ℕ) : ℝ) := by exact_mod_cast hle
        rw [hZ, hX] at this
        push_cast at this
        linarith
      have hky : (k : ℝ) * (Nat.sqrt (n / k) : ℝ) ≤ Real.sqrt k * Real.sqrt n := by
        calc (k : ℝ) * (Nat.sqrt (n / k) : ℝ)
            = Real.sqrt k * (Real.sqrt k * (Nat.sqrt (n / k) : ℝ)) := by rw [← mul_assoc, hkk]
          _ ≤ Real.sqrt k * Real.sqrt n := mul_le_mul_of_nonneg_left hay hk0.le
      have hsn : Real.sqrt n ≤ Real.sqrt k * Real.sqrt n := by
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      nlinarith

/-- `α_k ≤ 4√k` for `k ≥ 1`: admissible constants are positive, so the set is bounded below. -/
theorem alpha_le_sqrt {k : ℕ} (hk : 1 ≤ k) : Erdos652.alpha k ≤ 4 * Real.sqrt k :=
  csInf_le ⟨0, fun _ ha => ha.1.le⟩ (admissibleConstant_sqrt hk)

/-- The upper half of `erdos_652.variants.order_sqrt`: `α_k ≤ C √k` for all large `k`. -/
theorem order_sqrt_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, Erdos652.alpha k ≤ C * Real.sqrt k :=
  ⟨4, by norm_num, by filter_upwards [eventually_ge_atTop 1] with k hk using alpha_le_sqrt hk⟩

/-- The lower half `c √k ≤ α_k` (Mathialagan) is all that `erdos_652.variants.order_sqrt` still
needs. -/
theorem order_sqrt_of_lower
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop, c * Real.sqrt k ≤ Erdos652.alpha k) :
    type_of% @_root_.Erdos652.erdos_652.variants.order_sqrt := by
  obtain ⟨c, hc, hlow⟩ := h
  obtain ⟨C, hC, hup⟩ := order_sqrt_upper
  exact ⟨c, C, hc, hC, hlow.and hup⟩

end ErdosSwarm.Erdos652
