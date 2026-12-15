import FormalConjectures.ErdosProblems.«898»

/-!
# Erdős Problem 898: the Erdős–Mordell inequality

Formal Conjectures states `erdos_898`: if `P` is an interior point of a triangle `ABC` and
`L`, `M`, `N` are the feet of the perpendiculars from `P` to `CA`, `BC`, `AB`, then
`PA + PB + PC ≥ 2 (PM + PN + PL)` (conjectured by Erdős in 1932, proved by Mordell).

The proof here is in coordinates. Write `a = BC`, `b = CA`, `c = AB`, `D` for twice the signed
area of `ABC`, and `P = αA + βB + γC` with `α, β, γ ≥ 0` (`convexHull_triple`).

* Feet (`foot_dist`, `foot_weight`): by Lagrange's identity, `c · PN` is the absolute cross
  product of `B - A` and `P - A`, which is `γ |D|`; likewise `a · PM = α |D|`, `b · PL = β |D|`.
* Vertex inequality (`vertex_core`, `vertex`): with `p = P - A` and
  `W = (c / b)(C - A) - (b / c)(B - A)` one has `|W| = a`, and since the cross products of
  `B - A` and `C - A` with `p` have opposite signs, `|W × p| = (c / b) β |D| + (b / c) γ |D|`.
  Cauchy–Schwarz `|W × p| ≤ |W| |p|` gives `c · PL + b · PN ≤ a · PA` (the reflection argument
  in algebraic form).
* Summing the three vertex inequalities and using `t + 1 / t ≥ 2` (`final`) gives the claim.

Only the closed triangle is used: the interior hypothesis enters through `interior_subset`.
-/

namespace ErdosSwarm.Erdos898

open _root_.Erdos898 EuclideanGeometry Affine

/-- The algebraic core at one vertex. With `c = |(b1, b2)|`, `b = |(c1, c2)|` and the two cross
products `X = c1 p2 - c2 p1`, `Y = b1 p2 - b2 p1` of opposite (weak) signs,
`(c / b) |X| + (b / c) |Y| ≤ |(c1 - b1, c2 - b2)| |(p1, p2)|`. -/
lemma vertex_core (b1 b2 c1 c2 p1 p2 : ℝ)
    (hsign : (b1 * p2 - b2 * p1) * (c1 * p2 - c2 * p1) ≤ 0)
    (hb : 0 < b1 ^ 2 + b2 ^ 2) (hc : 0 < c1 ^ 2 + c2 ^ 2) :
    √(b1 ^ 2 + b2 ^ 2) / √(c1 ^ 2 + c2 ^ 2) * |c1 * p2 - c2 * p1|
      + √(c1 ^ 2 + c2 ^ 2) / √(b1 ^ 2 + b2 ^ 2) * |b1 * p2 - b2 * p1|
      ≤ √((c1 - b1) ^ 2 + (c2 - b2) ^ 2) * √(p1 ^ 2 + p2 ^ 2) := by
  set c := √(b1 ^ 2 + b2 ^ 2) with hcdef
  set b := √(c1 ^ 2 + c2 ^ 2) with hbdef
  have hc0 : 0 < c := Real.sqrt_pos.2 hb
  have hb0 : 0 < b := Real.sqrt_pos.2 hc
  have hc2 : c ^ 2 = b1 ^ 2 + b2 ^ 2 := Real.sq_sqrt hb.le
  have hb2 : b ^ 2 = c1 ^ 2 + c2 ^ 2 := Real.sq_sqrt hc.le
  set k := c / b with hk
  set k' := b / c with hk'
  have hk0 : 0 < k := div_pos hc0 hb0
  have hk'0 : 0 < k' := div_pos hb0 hc0
  have hkk : k * k' = 1 := by rw [hk, hk']; field_simp
  have hkb : k ^ 2 * b ^ 2 = c ^ 2 := by rw [hk]; field_simp
  have hkc : k' ^ 2 * c ^ 2 = b ^ 2 := by rw [hk']; field_simp
  set X := c1 * p2 - c2 * p1 with hX
  set Y := b1 * p2 - b2 * p1 with hY
  -- the vector `W = k C' - k' B'`
  set w1 := k * c1 - k' * b1 with hw1
  set w2 := k * c2 - k' * b2 with hw2
  have hW : w1 ^ 2 + w2 ^ 2 = (c1 - b1) ^ 2 + (c2 - b2) ^ 2 := by
    have e : w1 ^ 2 + w2 ^ 2 = k ^ 2 * b ^ 2 + k' ^ 2 * c ^ 2
        - 2 * (k * k') * (b1 * c1 + b2 * c2) := by
      rw [hw1, hw2, hb2, hc2]; ring
    rw [e, hkb, hkc, hkk, hb2, hc2]; ring
  have hcross : w1 * p2 - w2 * p1 = k * X - k' * Y := by rw [hw1, hw2, hX, hY]; ring
  have habs : k * |X| + k' * |Y| = |k * X - k' * Y| := by
    have hXY : |X| * |Y| = -(X * Y) := by
      rw [← abs_mul, mul_comm, abs_of_nonpos hsign]
    have hsq : (k * |X| + k' * |Y|) ^ 2 = (k * X - k' * Y) ^ 2 := by
      have e1 : (k * |X| + k' * |Y|) ^ 2
          = k ^ 2 * |X| ^ 2 + k' ^ 2 * |Y| ^ 2 + 2 * (k * k') * (|X| * |Y|) := by ring
      rw [e1, sq_abs, sq_abs, hXY]; ring
    have hnn : 0 ≤ k * |X| + k' * |Y| := by positivity
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq_eq_abs]
  have hCS : |w1 * p2 - w2 * p1| ≤ √(w1 ^ 2 + w2 ^ 2) * √(p1 ^ 2 + p2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.abs_le_sqrt
    nlinarith [sq_nonneg (w1 * p1 + w2 * p2)]
  rw [habs, ← hcross, ← hW]
  exact hCS

/-- Distance in coordinates. -/
lemma dist_coord (x y : ℝ²) : dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- A foot of a perpendicular: `|AB| · PN` is the absolute cross product of `B - A` and
`P - A`. -/
lemma foot_dist {A B P N : ℝ²} (hN : N ∈ line[ℝ, A, B])
    (hPN : line[ℝ, P, N].direction ⟂ line[ℝ, A, B].direction) :
    dist A B * dist P N = |(B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)| := by
  have hin : inner ℝ (N -ᵥ P) (B -ᵥ A) = 0 :=
    (Submodule.isOrtho_iff_inner_eq.1 hPN) _
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ P N) (left_mem_affineSpan_pair ℝ P N)) _
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ A B) (left_mem_affineSpan_pair ℝ A B))
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.1 hN
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul] at hin
  rw [dist_coord, dist_coord, ← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  congr 1
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  linear_combination ((B 0 - A 0) * (t * (B 0 - A 0) + A 0 - P 0)
    + (B 1 - A 1) * (t * (B 1 - A 1) + A 1 - P 1)) * hin

/-- Twice the signed area of the triangle `A B C`. -/
def D (A B C : ℝ²) : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

lemma D_rot (A B C : ℝ²) : D B C A = D A B C := by unfold D; ring

/-- A point of the closed triangle has nonnegative barycentric coordinates. -/
lemma convexHull_triple {A B C P : ℝ²} (hP : P ∈ convexHull ℝ ({A, B, C} : Set ℝ²)) :
    ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      ∀ i, P i = α * A i + β * B i + γ * C i := by
  rw [← convexJoin_singleton_segment] at hP
  obtain ⟨a, ha, q, hq, hPq⟩ := mem_convexJoin.1 hP
  rw [Set.mem_singleton_iff] at ha
  subst ha
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hPq
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hq
  refine ⟨s, t * u, t * v, hs, mul_nonneg ht hu, mul_nonneg ht hv,
    by linear_combination t * huv + hst, fun i => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The foot `N` on `AB` in barycentric terms: `|AB| · PN = γ |D|`. -/
lemma foot_weight {A B C P N : ℝ²} (hN : N ∈ line[ℝ, A, B])
    (hPN : line[ℝ, P, N].direction ⟂ line[ℝ, A, B].direction) {β γ : ℝ} (hγ : 0 ≤ γ)
    (hP : ∀ i, P i - A i = β * (B i - A i) + γ * (C i - A i)) :
    dist A B * dist P N = γ * |D A B C| := by
  rw [foot_dist hN hPN, hP 0, hP 1,
    show (B 0 - A 0) * (β * (B 1 - A 1) + γ * (C 1 - A 1)) -
      (B 1 - A 1) * (β * (B 0 - A 0) + γ * (C 0 - A 0)) = γ * D A B C by unfold D; ring,
    abs_mul, abs_of_nonneg hγ]

lemma dist_coord' (x y : ℝ²) : dist x y = √((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
  rw [dist_comm, dist_coord]

/-- The vertex inequality at `A`: `(c / b) (β |D|) + (b / c) (γ |D|) ≤ a · PA`. -/
lemma vertex {A B C P : ℝ²} (hAB : A ≠ B) (hAC : A ≠ C) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hP : ∀ i, P i - A i = β * (B i - A i) + γ * (C i - A i)) :
    dist A B / dist A C * (β * |D A B C|) + dist A C / dist A B * (γ * |D A B C|)
      ≤ dist B C * dist P A := by
  have hb : 0 < (B 0 - A 0) ^ 2 + (B 1 - A 1) ^ 2 := by
    have := dist_pos.2 hAB
    rw [dist_coord'] at this
    exact Real.sqrt_pos.1 this
  have hc : 0 < (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2 := by
    have := dist_pos.2 hAC
    rw [dist_coord'] at this
    exact Real.sqrt_pos.1 this
  have hsign : ((B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)) *
      ((C 0 - A 0) * (P 1 - A 1) - (C 1 - A 1) * (P 0 - A 0)) ≤ 0 := by
    rw [hP 0, hP 1]
    have e : ((B 0 - A 0) * (β * (B 1 - A 1) + γ * (C 1 - A 1)) -
        (B 1 - A 1) * (β * (B 0 - A 0) + γ * (C 0 - A 0))) *
        ((C 0 - A 0) * (β * (B 1 - A 1) + γ * (C 1 - A 1)) -
        (C 1 - A 1) * (β * (B 0 - A 0) + γ * (C 0 - A 0))) = -(β * γ) * D A B C ^ 2 := by
      unfold D; ring
    rw [e]
    have := mul_nonneg (mul_nonneg hβ hγ) (sq_nonneg (D A B C))
    linarith
  have key := vertex_core (B 0 - A 0) (B 1 - A 1) (C 0 - A 0) (C 1 - A 1) (P 0 - A 0) (P 1 - A 1)
    hsign hb hc
  have e1 : |(C 0 - A 0) * (P 1 - A 1) - (C 1 - A 1) * (P 0 - A 0)| = β * |D A B C| := by
    rw [hP 0, hP 1,
      show (C 0 - A 0) * (β * (B 1 - A 1) + γ * (C 1 - A 1)) -
        (C 1 - A 1) * (β * (B 0 - A 0) + γ * (C 0 - A 0)) = -(β * D A B C) by unfold D; ring,
      abs_neg, abs_mul, abs_of_nonneg hβ]
  have e2 : |(B 0 - A 0) * (P 1 - A 1) - (B 1 - A 1) * (P 0 - A 0)| = γ * |D A B C| := by
    rw [hP 0, hP 1,
      show (B 0 - A 0) * (β * (B 1 - A 1) + γ * (C 1 - A 1)) -
        (B 1 - A 1) * (β * (B 0 - A 0) + γ * (C 0 - A 0)) = γ * D A B C by unfold D; ring,
      abs_mul, abs_of_nonneg hγ]
  rw [e1, e2] at key
  have hBC : dist B C = √((C 0 - A 0 - (B 0 - A 0)) ^ 2 + (C 1 - A 1 - (B 1 - A 1)) ^ 2) := by
    rw [dist_coord']
    congr 1
    ring
  rw [dist_coord' A B, dist_coord' A C, hBC, dist_coord P A]
  exact key

/-- The final averaging step. -/
lemma final {a b c x y z ra rb rc : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hra : 0 ≤ ra) (hrb : 0 ≤ rb) (hrc : 0 ≤ rc)
    (hA : c * rb + b * rc ≤ a * x) (hB : a * rc + c * ra ≤ b * y) (hC : b * ra + a * rb ≤ c * z) :
    2 * (ra + rb + rc) ≤ x + y + z := by
  have hx : (c * rb + b * rc) / a ≤ x := by rw [div_le_iff₀ ha]; linarith
  have hy : (a * rc + c * ra) / b ≤ y := by rw [div_le_iff₀ hb]; linarith
  have hz : (b * ra + a * rb) / c ≤ z := by rw [div_le_iff₀ hc]; linarith
  have e : (c * rb + b * rc) / a + (a * rc + c * ra) / b + (b * ra + a * rb) / c
      - 2 * (ra + rb + rc)
      = ra * (b - c) ^ 2 / (b * c) + rb * (a - c) ^ 2 / (a * c) + rc * (a - b) ^ 2 / (a * b) := by
    field_simp
    ring
  have : 0 ≤ ra * (b - c) ^ 2 / (b * c) + rb * (a - c) ^ 2 / (a * c)
      + rc * (a - b) ^ 2 / (a * b) := by positivity
  linarith

/-- **Erdős #898, the Erdős–Mordell inequality.** -/
theorem erdos_898 (A B C P L M N : ℝ²) (hABC : AffineIndependent ℝ ![A, B, C])
    (hP : P ∈ interior (convexHull ℝ ({A, B, C} : Set ℝ²)))
    (hN : N ∈ line[ℝ, A, B]) (hPN : line[ℝ, P, N].direction ⟂ line[ℝ, A, B].direction)
    (hM : M ∈ line[ℝ, B, C]) (hPM : line[ℝ, P, M].direction ⟂ line[ℝ, B, C].direction)
    (hL : L ∈ line[ℝ, C, A]) (hPL : line[ℝ, P, L].direction ⟂ line[ℝ, C, A].direction) :
    dist P A + dist P B + dist P C ≥ 2 * (dist P M + dist P N + dist P L) := by
  have hinj := hABC.injective
  have hAB : A ≠ B := fun h => absurd (hinj (show ![A, B, C] 0 = ![A, B, C] 1 by simp [h]))
    (by decide)
  have hBC : B ≠ C := fun h => absurd (hinj (show ![A, B, C] 1 = ![A, B, C] 2 by simp [h]))
    (by decide)
  have hCA : C ≠ A := fun h => absurd (hinj (show ![A, B, C] 2 = ![A, B, C] 0 by simp [h]))
    (by decide)
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hPc⟩ := convexHull_triple (interior_subset hP)
  have hPA : ∀ i, P i - A i = β * (B i - A i) + γ * (C i - A i) := fun i => by
    rw [hPc i]; linear_combination (A i) * hsum
  have hPB : ∀ i, P i - B i = γ * (C i - B i) + α * (A i - B i) := fun i => by
    rw [hPc i]; linear_combination (B i) * hsum
  have hPC : ∀ i, P i - C i = α * (A i - C i) + β * (B i - C i) := fun i => by
    rw [hPc i]; linear_combination (C i) * hsum
  have fN := foot_weight hN hPN hγ hPA
  have fM := foot_weight hM hPM hα hPB
  have fL := foot_weight hL hPL hβ hPC
  have vA := vertex hAB hCA.symm hβ hγ hPA
  have vB := vertex hBC hAB.symm hγ hα hPB
  have vC := vertex hCA hBC.symm hα hβ hPC
  rw [D_rot] at fM vB
  rw [D_rot, D_rot] at fL vC
  rw [← fN, ← fL, dist_comm A C] at vA
  rw [← fN, ← fM, dist_comm B A] at vB
  rw [← fM, ← fL, dist_comm C B] at vC
  have ha : 0 < dist B C := dist_pos.2 hBC
  have hb : 0 < dist C A := dist_pos.2 hCA
  have hc : 0 < dist A B := dist_pos.2 hAB
  have s : ∀ u v r : ℝ, 0 < v → u / v * (v * r) = u * r := fun u v r hv => by
    field_simp
  rw [s _ _ _ hb, s _ _ _ hc] at vA
  rw [s _ _ _ hc, s _ _ _ ha] at vB
  rw [s _ _ _ ha, s _ _ _ hb] at vC
  have := final ha hb hc dist_nonneg dist_nonneg dist_nonneg vA vB vC
  linarith

end ErdosSwarm.Erdos898
