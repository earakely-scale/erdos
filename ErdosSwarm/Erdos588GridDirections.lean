import ErdosSwarm.Erdos588Grid
import ErdosSwarm.Erdos588Paraboloid

/-!
# Equal-radius grid directions and the finite Solymosi–Stojaković bound

Take the grid `X = grid m d` of `m^d` points with coordinates in `{0, …, m-1}`, and use the
same grid as candidate directions. The squared Euclidean norm of a direction is the sum of
its `d` squared digits, a natural number at most `d * (m-1)^2`. By the pigeonhole principle
some radius class `V` satisfies `m^d ≤ (1 + d * (m-1)^2) * |V|`.

For `x ∈ X`, `v ∈ V` and `i < k`, every coordinate of `x + i • v` is at most
`(m-1) + (k-1) * (m-1) < k * m`, so the progression lies in `Z = grid (k*m) d`.
The layered paraboloid bound `ncard_mul_ncard_le_numLinesWithPointsMax` then gives
`m^d * |V| ≤ f_k(k * (k*m)^d)`, and multiplying out:

`m^(2d) ≤ (1 + d * (m-1)^2) * f_k(k * (k*m)^d)`  for every `k ≥ 2` and all `m, d`.

The radius-zero class (`V = {0}`) is allowed. This is the finite input to the
Solymosi–Stojaković lower bound for Erdős problem 588; the problem itself stays open.
-/

namespace ErdosSwarm.Erdos588

noncomputable section

/-- The sum of the squared digits of a word, i.e. the squared length of its grid point. -/
def digitSqSum {m d : ℕ} (a : Fin d → Fin m) : ℕ :=
  ∑ i, ((a i : ℕ) ^ 2)

theorem digitSqSum_le {m d : ℕ} (a : Fin d → Fin m) : digitSqSum a ≤ d * (m - 1) ^ 2 := by
  have h : ∀ i, (a i : ℕ) ^ 2 ≤ (m - 1) ^ 2 := fun i ↦
    Nat.pow_le_pow_left (Nat.le_sub_one_of_lt (a i).isLt) 2
  calc digitSqSum a ≤ ∑ _i : Fin d, (m - 1) ^ 2 := Finset.sum_le_sum fun i _ ↦ h i
    _ = d * (m - 1) ^ 2 := by simp

/-- The squared Euclidean norm of a grid point is the sum of its squared digits. -/
theorem norm_gridPoint_sq {m d : ℕ} (a : Fin d → Fin m) :
    ‖gridPoint a‖ ^ 2 = (digitSqSum a : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, digitSqSum]
  push_cast
  rfl

/-- Some radius class of the grid holds at least a `1 / (1 + d * (m-1)^2)` share of it. -/
theorem exists_radius_class (m d : ℕ) :
    ∃ y : ℕ, m ^ d ≤ (1 + d * (m - 1) ^ 2) *
      (Finset.univ.filter fun a : Fin d → Fin m ↦ digitSqSum a = y).card := by
  classical
  have hle : ∀ a : Fin d → Fin m, digitSqSum a ≤ d * (m - 1) ^ 2 := digitSqSum_le
  generalize d * (m - 1) ^ 2 = D at hle ⊢
  have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin d → Fin m)),
      digitSqSum a ∈ Finset.range (1 + D) := fun a _ ↦
    Finset.mem_range.mpr (by have := hle a; omega)
  have hD : (0 : ℚ) < 1 + D := by positivity
  have hb : (Finset.range (1 + D)).card • ((m ^ d : ℚ) / (1 + D)) ≤
      ((Finset.univ : Finset (Fin d → Fin m)).card : ℚ) := by
    simp only [Finset.card_range, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
    push_cast
    exact le_of_eq (by field_simp)
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps
    ⟨0, by simp⟩ hb
  refine ⟨y, ?_⟩
  rw [div_le_iff₀ hD, mul_comm] at hy
  exact_mod_cast hy

/-- A step of length `i < k` along a grid direction from a grid point stays in the `k*m` grid. -/
theorem gridPoint_add_smul_mem {k m d : ℕ} (a b : Fin d → Fin m) {i : ℕ} (hi : i < k) :
    gridPoint a + (i : ℝ) • gridPoint b ∈ grid (k * m) d := by
  have hlt : ∀ j, (a j : ℕ) + i * (b j : ℕ) < k * m := by
    intro j
    have ha := (a j).isLt
    have h1 : (i + 1) * m ≤ k * m := Nat.mul_le_mul_right m hi
    have h2 : i * ((b j : ℕ) + 1) ≤ i * m := Nat.mul_le_mul_left i (b j).isLt
    nlinarith
  refine ⟨fun j ↦ ⟨(a j : ℕ) + i * (b j : ℕ), hlt j⟩, ?_⟩
  ext j
  simp [gridPoint]

/-- **Finite Solymosi–Stojaković bound.** For `k ≥ 2` and all `m, d`,
`m^(2d) ≤ (1 + d * (m-1)^2) * f_k(k * (k*m)^d)`. -/
theorem pow_two_mul_le_mul_numLinesWithPointsMax {k : ℕ} (hk : 2 ≤ k) (m d : ℕ) :
    m ^ (2 * d) ≤ (1 + d * (m - 1) ^ 2) *
      _root_.Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d) := by
  classical
  obtain ⟨y, hy⟩ := exists_radius_class m d
  set F := Finset.univ.filter fun a : Fin d → Fin m ↦ digitSqSum a = y
  set V : Set (EuclideanSpace ℝ (Fin d)) := gridPoint '' (F : Set (Fin d → Fin m))
  have hVcard : (gridPoint '' (F : Set (Fin d → Fin m))).ncard = F.card := by
    rw [Set.ncard_image_of_injective _ gridPoint_injective, Set.ncard_coe_finset]
  have hR : ∀ v ∈ V, ‖v‖ ^ 2 = (y : ℝ) := by
    rintro _ ⟨b, hb, rfl⟩
    rw [norm_gridPoint_sq]
    have : digitSqSum b = y := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
    rw [this]
  have hXZ : ∀ x ∈ grid m d, ∀ v ∈ V, ∀ i : ℕ, i < k → x + (i : ℝ) • v ∈ grid (k * m) d := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, -, rfl⟩ i hi
    exact gridPoint_add_smul_mem a b hi
  have hmain := ncard_mul_ncard_le_numLinesWithPointsMax hk (grid_finite m d)
    (F.finite_toSet.image _) (grid_finite (k * m) d) hR hXZ
  simp only [grid_ncard, hVcard] at hmain
  calc m ^ (2 * d) = m ^ d * m ^ d := by rw [two_mul, pow_add]
    _ ≤ m ^ d * ((1 + d * (m - 1) ^ 2) * F.card) := Nat.mul_le_mul_left _ hy
    _ = (1 + d * (m - 1) ^ 2) * (m ^ d * F.card) := by ring
    _ ≤ (1 + d * (m - 1) ^ 2) * _root_.Erdos588.numLinesWithPointsMax k (k * (k * m) ^ d) :=
      Nat.mul_le_mul_left _ hmain

end

end ErdosSwarm.Erdos588
