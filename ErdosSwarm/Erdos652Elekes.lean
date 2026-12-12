import FormalConjectures.ErdosProblems.«652»

/-!
# Elekes' bound `R(x_k) ≪_k n^{1/2}` (Erdős #652, `variants.elekes`)

Formal Conjectures states `erdos_652.variants.elekes`: for every `k` there is an admissible
constant `a > 0`, that is, for all large `n` some set of `n` points in the plane has at least `k`
points each determining fewer than `a √n` distinct distances to the other points.

We take `a = 2k + 2`. Let `s = ⌊√n⌋ + 1`, so `s² > n`. The `k` centres are `cᵢ = (i, 0)`,
`i < k`. The grid points are `g(x, z) = (x, √(s² + z − x²))` for `x, z < s`. The radicand is
positive, so the grid points lie strictly above the axis, and `g` is injective. The squared
distance from `cᵢ` to `g(x, z)` is
`(x − i)² + s² + z − x² = s² + z − 2ix + i²`,
an integer in `[s² − 2ks, s² + s + k²]`. Squared distances between centres lie in `[0, k²]`.
So every centre determines at most `(2k + 1)s + 2k² + 2` distances to any set made of centres
and grid points. We use all `k` centres and `n − k` of the `s² ≥ n` grid points. For
`√n ≥ 2k² + 2k + 4` this bound is below `(2k + 2)√n` (`admissibleConstant`), so
`α_k ≤ 2k + 2` (`alpha_le`).
-/

namespace ErdosSwarm.Erdos652

open scoped EuclideanGeometry
open Filter Finset

/-- The centre `(i, 0)`. -/
noncomputable def centre (i : ℕ) : ℝ² := !₂[(i : ℝ), 0]

/-- The grid point `(x, √(s² + z − x²))`. -/
noncomputable def gridPt (s x z : ℕ) : ℝ² :=
  !₂[(x : ℝ), Real.sqrt ((s : ℝ) ^ 2 + z - (x : ℝ) ^ 2)]

theorem centre_apply_zero (i : ℕ) : centre i 0 = i := by simp [centre]

theorem centre_apply_one (i : ℕ) : centre i 1 = 0 := by simp [centre]

theorem gridPt_apply_zero (s x z : ℕ) : gridPt s x z 0 = x := by simp [gridPt]

theorem gridPt_apply_one (s x z : ℕ) :
    gridPt s x z 1 = Real.sqrt ((s : ℝ) ^ 2 + z - (x : ℝ) ^ 2) := by simp [gridPt]

theorem dist_eq_sqrt (p q : ℝ²) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- The radicand of a grid point with `x < s` is positive. -/
theorem radicand_pos {s x : ℕ} (hx : x < s) (z : ℕ) : 0 < (s : ℝ) ^ 2 + z - (x : ℝ) ^ 2 := by
  have h : (x : ℝ) < s := by exact_mod_cast hx
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  nlinarith

theorem centre_injective : Function.Injective centre := by
  intro i j h
  have := congrArg (fun p : ℝ² => p 0) h
  simp only [centre_apply_zero] at this
  exact_mod_cast this

theorem gridPt_injOn (s : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => gridPt s p.1 p.2) ↑(range s ×ˢ range s) := by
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

/-- Grid points lie strictly above the axis, so no grid point is a centre. -/
theorem gridPt_ne_centre {s x : ℕ} (hx : x < s) (z i : ℕ) : gridPt s x z ≠ centre i := by
  intro h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  simp only [gridPt_apply_one, centre_apply_one] at h1
  exact (Real.sqrt_pos.2 (radicand_pos hx z)).ne' h1

theorem dist_centre_centre (i j : ℕ) :
    dist (centre j) (centre i) = Real.sqrt ((((j : ℤ) - i) ^ 2 : ℤ) : ℝ) := by
  rw [dist_eq_sqrt, centre_apply_zero, centre_apply_zero, centre_apply_one, centre_apply_one]
  push_cast
  ring_nf

/-- The squared distance from `cᵢ` to `g(x, z)` is `s² + z − 2ix + i²`. -/
theorem dist_gridPt_centre {s x : ℕ} (hx : x < s) (z i : ℕ) :
    dist (gridPt s x z) (centre i) =
      Real.sqrt ((((s : ℤ) ^ 2 + z - 2 * i * x + i ^ 2 : ℤ) : ℝ)) := by
  rw [dist_eq_sqrt, gridPt_apply_zero, gridPt_apply_one, centre_apply_zero, centre_apply_one,
    sub_zero, Real.sq_sqrt (radicand_pos hx z).le]
  push_cast
  ring_nf

/-- Every centre `cᵢ`, `i < k`, determines at most `(2k + 1)s + 2k² + 2` distances to a set made
of the `k` centres and grid points with coordinates below `s`. -/
theorem distinctDistancesFrom_centre_le [DecidableEq ℝ²] {k s : ℕ} {T : Finset ℝ²}
    (hT : ∀ q ∈ T, ∃ x < s, ∃ z < s, q = gridPt s x z) {i : ℕ} (hi : i < k) :
    distinctDistancesFrom (T ∪ (range k).image centre) (centre i) ≤
      (2 * k + 1) * s + 2 * k ^ 2 + 2 := by
  classical
  set S : Finset ℤ :=
    Icc ((s : ℤ) ^ 2 - 2 * k * s) ((s : ℤ) ^ 2 + s + k ^ 2) ∪ Icc 0 ((k : ℤ) ^ 2) with hS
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
      have hx' : (x : ℤ) ≤ s := by exact_mod_cast hx.le
      have hz' : (z : ℤ) ≤ s := by exact_mod_cast hz.le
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
  have hcard : S.card ≤ (2 * k + 1) * s + 2 * k ^ 2 + 2 := by
    refine (card_union_le _ _).trans ?_
    rw [Int.card_Icc, Int.card_Icc,
      show (s : ℤ) ^ 2 + s + k ^ 2 + 1 - ((s : ℤ) ^ 2 - 2 * k * s) =
        ((s + k ^ 2 + 1 + 2 * k * s : ℕ) : ℤ) by push_cast; ring,
      show (k : ℤ) ^ 2 + 1 - 0 = ((k ^ 2 + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast, Int.toNat_natCast]
    nlinarith
  unfold distinctDistancesFrom
  calc _ ≤ (S.image (fun m : ℤ => Real.sqrt m)).card := card_le_card (by convert hsub)
    _ ≤ S.card := card_image_le
    _ ≤ _ := hcard

/-- For every `k`, the constant `2k + 2` is admissible: for `n ≥ (2k² + 2k + 4)²`, the `k` centres
and `n − k` grid points form `n` points, and each centre determines fewer than `(2k + 2)√n`
distances. -/
theorem admissibleConstant (k : ℕ) : Erdos652.AdmissibleConstant k (2 * k + 2) := by
  classical
  refine ⟨by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((2 * k ^ 2 + 2 * k + 4) ^ 2)] with n hn
  set s := Nat.sqrt n + 1 with hs
  set G : Finset ℝ² := (range s ×ˢ range s).image (fun p => gridPt s p.1 p.2) with hG
  have hGcard : G.card = s * s := by
    rw [hG, card_image_of_injOn (gridPt_injOn s), card_product, card_range]
  have hkn : k ≤ n := by nlinarith
  have hns : n < s * s := Nat.lt_succ_sqrt n
  obtain ⟨T, hTG, hTcard⟩ := exists_subset_card_eq (show n - k ≤ G.card by omega)
  have hT : ∀ q ∈ T, ∃ x < s, ∃ z < s, q = gridPt s x z := by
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
  have hsqrt : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
  have hbig : ((2 * k ^ 2 + 2 * k + 4 : ℕ) : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast hn
  push_cast at hbig
  calc k = C.card := hCcard.symm
    _ ≤ _ := by
      refine card_le_card fun c hc => ?_
      rw [mem_filter]
      refine ⟨mem_union_right _ hc, ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hc
      have hle := distinctDistancesFrom_centre_le (k := k) (s := s) hT (mem_range.1 hi)
      have hle' : (distinctDistancesFrom (T ∪ C) (centre i) : ℝ) ≤
          (2 * k + 1) * ((Nat.sqrt n : ℝ) + 1) + 2 * k ^ 2 + 2 := by
        rw [hC]
        exact_mod_cast hle
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith

/-- `erdos_652.variants.elekes`: for every `k` some constant is admissible. -/
theorem elekes : ∀ k : ℕ, ∃ a : ℝ, Erdos652.AdmissibleConstant k a :=
  fun k => ⟨2 * k + 2, admissibleConstant k⟩

/-- Consequently `α_k ≤ 2k + 2`: admissible constants are positive, so the set is bounded
below. -/
theorem alpha_le (k : ℕ) : Erdos652.alpha k ≤ 2 * k + 2 :=
  csInf_le ⟨0, fun _ ha => ha.1.le⟩ (admissibleConstant k)

end ErdosSwarm.Erdos652
