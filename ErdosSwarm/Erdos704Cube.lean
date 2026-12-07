import FormalConjectures.ErdosProblems.«704»

/-!
# Erdős #704: the cube colouring of the unit distance graph

Formal Conjectures `Erdos704.erdos_704.variants.cube_colouring`
(`FormalConjectures/ErdosProblems/704.lean`): the unit distance graph `G_n` on `ℝⁿ` has a proper
colouring with at most `(2 + √n)ⁿ` colours. In particular `χ(G_n)` is finite for every `n`.

Proof (the trivial colouring by tiling with cubes). Put `q = ⌊√n⌋ + 2` and colour `x ∈ ℝⁿ` by
`(⌊√n · xᵢ⌋ mod q)ᵢ ∈ (ZMod q)ⁿ`, so there are `qⁿ ≤ (2 + √n)ⁿ` colours. Let `x` and `y` have
the same colour.

* If `⌊√n · xᵢ⌋ = ⌊√n · yᵢ⌋` for every `i`, then each `|xᵢ - yᵢ| < 1/√n`, so `‖x - y‖² < n · (1/n)`
  and `dist x y < 1` (`dist_lt_one_of_floor_eq`).
* Otherwise some `⌊√n · xᵢ⌋ - ⌊√n · yᵢ⌋` is a nonzero multiple of `q`, so
  `√n · |xᵢ - yᵢ| > q - 1 = ⌊√n⌋ + 1 > √n` (`lt_abs_sub_of_floor`). Then
  `dist x y ≥ |xᵢ - yᵢ| > 1` (`dist_apply_le`).

Either way `dist x y ≠ 1`. For `n = 0` the space is a point. All claims here are Lean-checked.
-/

namespace ErdosSwarm.Erdos704

/-- Two reals whose scaled floors differ by a nonzero multiple of `q` are far apart. -/
theorem lt_abs_sub_of_floor {a b : ℝ} {q : ℤ} (h : q ∣ ⌊b⌋ - ⌊a⌋) (hne : ⌊a⌋ ≠ ⌊b⌋) :
    (q : ℝ) - 1 < |a - b| := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by rintro rfl; apply hne; linarith
  have hq : |q| ≤ |⌊b⌋ - ⌊a⌋| := by
    rw [hc, abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hc0)
  have h1 : (q : ℝ) ≤ |(⌊b⌋ : ℝ) - ⌊a⌋| := by
    have := le_abs_self q
    exact_mod_cast this.trans hq
  have ha := Int.floor_le a; have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b; have hb' := Int.lt_floor_add_one b
  rcases abs_cases ((⌊b⌋ : ℝ) - ⌊a⌋) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (a - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith

/-- If all scaled floors agree, the two points are at distance `< 1`. -/
theorem dist_lt_one_of_floor_eq {n : ℕ} (hn : 0 < n) (x y : EuclideanSpace ℝ (Fin n))
    (h : ∀ i, ⌊√n * x.ofLp i⌋ = ⌊√n * y.ofLp i⌋) : dist x y < 1 := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hterm : ∀ i, dist (x.ofLp i) (y.ofLp i) ^ 2 < 1 / n := by
    intro i
    have h1 : |√n * x.ofLp i - √n * y.ofLp i| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor (h i)
    rw [← mul_sub, abs_mul, abs_of_pos hs] at h1
    rw [Real.dist_eq, sq_abs]
    have h2 : (√n * |x.ofLp i - y.ofLp i|) ^ 2 < 1 :=
      pow_lt_one₀ (mul_nonneg hs.le (abs_nonneg _)) h1 two_ne_zero
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs] at h2
    rw [lt_div_iff₀ (by exact_mod_cast hn)]
    linarith
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos, one_pow]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩
  calc ∑ i, dist (x.ofLp i) (y.ofLp i) ^ 2 < ∑ _i : Fin n, (1 / n : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne fun i _ => hterm i
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- One coordinate already bounds the Euclidean distance from below. -/
theorem dist_apply_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    dist (x.ofLp i) (y.ofLp i) ≤ dist x y := by
  rw [EuclideanSpace.dist_eq]
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun j => dist (x.ofLp j) (y.ofLp j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

/-- The cube colouring: colour `x` by `(⌊√n xᵢ⌋ mod q)ᵢ` with `q = ⌊√n⌋ + 2`. Points of one
colour in one cube of side `1/√n` are at distance `< 1`; in different cubes some coordinate
differs by more than `(q - 1)/√n > 1`. -/
theorem cube_colouring (n : ℕ) : ∃ k : ℕ, (_root_.Erdos704.unitDistanceGraph n).Colorable k ∧
    (k : ℝ) ≤ (2 + Real.sqrt n) ^ n := by
  set q : ℕ := ⌊√(n : ℝ)⌋₊ + 2 with hq
  have : NeZero q := ⟨by omega⟩
  let col : EuclideanSpace ℝ (Fin n) → Fin n → ZMod q :=
    fun x i => ((⌊√n * x.ofLp i⌋ : ℤ) : ZMod q)
  have hvalid : ∀ {x y}, (_root_.Erdos704.unitDistanceGraph n).Adj x y → col x ≠ col y := by
    intro x y hxy hc
    change dist x y = 1 at hxy
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : x = y := Subsingleton.elim x y
      subst this; simp at hxy
    by_cases hall : ∀ i, ⌊√n * x.ofLp i⌋ = ⌊√n * y.ofLp i⌋
    · exact (dist_lt_one_of_floor_eq hn x y hall).ne hxy
    obtain ⟨i, hi⟩ := not_forall.1 hall
    have hdvd : ((q : ℕ) : ℤ) ∣ ⌊√n * y.ofLp i⌋ - ⌊√n * x.ofLp i⌋ :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).1 (congrFun hc i)
    have hfar := lt_abs_sub_of_floor hdvd hi
    have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    rw [← mul_sub, abs_mul, abs_of_pos hs] at hfar
    have hfl : √(n : ℝ) < (⌊√(n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hqr : ((q : ℤ) : ℝ) - 1 = (⌊√(n : ℝ)⌋₊ : ℝ) + 1 := by
      rw [hq]; push_cast; ring
    rw [hqr] at hfar
    have h1 : 1 < |x.ofLp i - y.ofLp i| := by
      by_contra hle
      have hle := not_lt.1 hle
      nlinarith [abs_nonneg (x.ofLp i - y.ofLp i)]
    have h2 := dist_apply_le x y i
    rw [Real.dist_eq] at h2
    linarith
  refine ⟨Fintype.card (Fin n → ZMod q), (SimpleGraph.Coloring.mk col hvalid).colorable, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  rw [hq]; push_cast
  linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]

end ErdosSwarm.Erdos704
