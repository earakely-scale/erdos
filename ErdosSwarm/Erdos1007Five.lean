import FormalConjectures.ErdosProblems.«1007»

/-!
# Erdős #1007: `K₆` and `K_{1,3,3}` have dimension 5

Formal Conjectures states `erdos_1007.variants.dimension_five_extremal`: the complete graph `K₆`
and the complete tripartite graph `K_{1,3,3}` both have dimension `5` (the least `m` such that
the graph has an injective unit-distance embedding in `ℝ^m`), and both have `15` edges.

*Embeddings in `ℝ⁵`.* For `K₆` take `(√2/2) e₀, …, (√2/2) e₄` and `t (1, 1, 1, 1, 1)` with
`t = (√2 + 2√3)/10`. For `K_{1,3,3}` the hub goes to `(0, 0, 0, 0, √2/2)`, the first triple to
`(1/2, 1/2, 0, 0, 0)`, `(-1/2, 1/2, 0, 0, 0)`, `(1/2, -1/2, 0, 0, 0)` and the second triple to the
same three points in the coordinates `2, 3`.

*No embedding in `ℝ^m` for `m < 5`.* In each case we exhibit five linearly independent vectors.
For `K₆` with vertices `f 0, …, f 5`, the vectors `w i = f (i+1) - f 0` have Gram matrix
`(I + J)/2`: if `∑ gᵢ wᵢ = 0`, pairing with `wⱼ` gives `gⱼ + ∑ gᵢ = 0` for every `j`, so all
`gⱼ` vanish. For `K_{1,3,3}` move the hub to `0`. The first triple `A` and the second triple `B`
are unit vectors with `⟪a, b⟫ = 1/2` for all `a ∈ A`, `b ∈ B`. Then `A₀ - A₁, A₀ - A₂` are
orthogonal to `B`, and `B₀ - B₁, B₀ - B₂` are orthogonal to `A`. Three distinct unit vectors are
never collinear, so each pair of differences is independent. Together with `A₀`, which pairs to
`1/2` with `B₀` while the `A`-differences pair to `0`, this gives five independent vectors.
-/

namespace ErdosSwarm.Erdos1007

open SimpleGraph _root_.Erdos1007 EuclideanGeometry

section InnerFacts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization for differences. -/
theorem inner_sub_sub (a b c : E) :
    inner ℝ (a - c) (b - c) = (dist a c ^ 2 + dist b c ^ 2 - dist a b ^ 2) / 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
  have h := norm_sub_sq_real (a - c) (b - c)
  rw [show a - c - (b - c) = a - b by abel] at h
  linarith

/-- Three distinct unit vectors are not collinear: the differences `x - y`, `x - z` are
linearly independent. -/
theorem pair_indep {x y z : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) {s t : ℝ} (h : s • (x - y) + t • (x - z) = 0) :
    s = 0 ∧ t = 0 := by
  have h' : (s + t) • x = s • y + t • z := by
    rw [← sub_eq_zero, ← h]
    simp only [smul_sub, add_smul]
    abel
  have hn := congrArg (fun v => ‖v‖ ^ 2) h'
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul, hx, hy, hz, real_inner_smul_left,
    real_inner_smul_right] at hn
  simp only [Real.norm_eq_abs, mul_one, sq_abs] at hn
  have hr : inner ℝ y z < 1 := by
    have h1 : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
    have h2 := norm_sub_sq_real y z
    rw [hy, hz] at h2
    nlinarith
  have hst : s * t = 0 := by nlinarith
  rcases mul_eq_zero.1 hst with hs | ht
  · subst hs
    simp only [zero_smul, zero_add] at h
    rcases smul_eq_zero.1 h with ht | h0
    · exact ⟨rfl, ht⟩
    · exact absurd (sub_eq_zero.1 h0) hxz
  · subst ht
    simp only [zero_smul, add_zero] at h
    rcases smul_eq_zero.1 h with hs | h0
    · exact ⟨hs, rfl⟩
    · exact absurd (sub_eq_zero.1 h0) hxy

end InnerFacts

-- `K₆`

/-- Any six points of `ℝ^m` at mutual distance `1` force `5 ≤ m`. -/
theorem five_le_of_K6 {m : ℕ} (f : Fin 6 → ℝ^m) (hf : ∀ u v, u ≠ v → dist (f u) (f v) = 1) :
    5 ≤ m := by
  let w : Fin 5 → ℝ^m := fun i => f i.succ - f 0
  have hw : ∀ i j, inner ℝ (w i) (w j) = if i = j then 1 else 1 / 2 := by
    intro i j
    simp only [w]
    rw [inner_sub_sub, hf _ _ (Fin.succ_ne_zero i), hf _ _ (Fin.succ_ne_zero j)]
    split_ifs with h
    · subst h; simp
    · rw [hf _ _ (fun e => h (Fin.succ_injective _ e))]; norm_num
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have e : ∀ j, ∑ i, g i * (if i = j then (1 : ℝ) else 1 / 2) = 0 := by
      intro j
      have h1 : inner ℝ (∑ i, g i • w i) (w j) = 0 := by rw [hg]; exact inner_zero_left _
      rw [sum_inner] at h1
      simpa [real_inner_smul_left, hw] using h1
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    have e4 := e 4
    simp [Fin.sum_univ_five] at e0 e1 e2 e3 e4
    intro j
    fin_cases j <;> simp <;> linarith
  have := hli.fintype_card_le_finrank
  simpa using this

/-- The coordinates of the six vertices of a unit regular simplex in `ℝ⁵`. -/
noncomputable def k6c (i : Fin 6) (k : Fin 5) : ℝ :=
  if i.val = 5 then (√2 + 2 * √3) / 10 else if i.val = k.val then √2 / 2 else 0

/-- The unit regular simplex in `ℝ⁵`. -/
noncomputable def k6 (i : Fin 6) : ℝ^5 := WithLp.toLp 2 (k6c i)

theorem dist_k6 (u v : Fin 6) (h : u ≠ v) : dist (k6 u) (k6 v) = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
  simp only [k6, Real.dist_eq, sq_abs, Fin.sum_univ_five]
  fin_cases u <;> fin_cases v <;> simp [k6c] at h ⊢ <;>
    first
    | linear_combination (1 / 2 : ℝ) * h2
    | linear_combination (1 / 5 : ℝ) * h2 + (1 / 5 : ℝ) * h3

theorem k6_injective : Function.Injective k6 := by
  intro u v h
  by_contra hne
  have := dist_k6 u v hne
  rw [h, _root_.dist_self] at this
  exact zero_ne_one this

theorem K6_hasDimension_five : (completeGraph (Fin 6)).HasDimension 5 := by
  refine ⟨⟨k6, k6_injective, fun u v huv => dist_k6 u v huv⟩, ?_⟩
  rintro m ⟨f, -, hf⟩
  exact five_le_of_K6 f fun u v huv => hf u v huv

theorem K6_edges : (completeGraph (Fin 6)).edgeSet.ncard = 15 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  rfl

-- `K_{1,3,3}`

/-- The vertex type of `K_{1,3,3}`. -/
abbrev VK := Σ i : Fin 3, Fin (![1, 3, 3] i)

theorem K133_adj {u v : VK} : K133.Adj u v ↔ u.1 ≠ v.1 := by
  simp [K133, completeMultipartiteGraph]

/-- The hub of `K_{1,3,3}`. -/
def hub : VK := ⟨0, (0 : Fin 1)⟩

/-- The first triple of `K_{1,3,3}`. -/
def va (i : Fin 3) : VK := ⟨1, i⟩

/-- The second triple of `K_{1,3,3}`. -/
def vb (j : Fin 3) : VK := ⟨2, j⟩

theorem va_injective : Function.Injective va := fun _ _ h =>
  Fin.ext (congrArg (fun u : VK => u.2.val) h)

theorem vb_injective : Function.Injective vb := fun _ _ h =>
  Fin.ext (congrArg (fun u : VK => u.2.val) h)

/-- Any injective unit-distance image of `K_{1,3,3}` in `ℝ^m` forces `5 ≤ m`. -/
theorem five_le_of_K133 {m : ℕ} (f : VK → ℝ^m) (hinj : Function.Injective f)
    (hf : ∀ u v, K133.Adj u v → dist (f u) (f v) = 1) : 5 ≤ m := by
  let A : Fin 3 → ℝ^m := fun i => f (va i) - f hub
  let B : Fin 3 → ℝ^m := fun j => f (vb j) - f hub
  have hA : ∀ i, ‖A i‖ = 1 := fun i => by
    rw [← dist_eq_norm]; exact hf _ _ (K133_adj.2 (by simp [va, hub]))
  have hB : ∀ j, ‖B j‖ = 1 := fun j => by
    rw [← dist_eq_norm]; exact hf _ _ (K133_adj.2 (by simp [vb, hub]))
  have hAB : ∀ i j, inner ℝ (A i) (B j) = 1 / 2 := by
    intro i j
    simp only [A, B]
    rw [inner_sub_sub, hf _ _ (K133_adj.2 (by simp [va, hub])),
      hf _ _ (K133_adj.2 (by simp [vb, hub])), hf _ _ (K133_adj.2 (by simp [va, vb]))]
    norm_num
  have hBA : ∀ i j, inner ℝ (B j) (A i) = 1 / 2 := fun i j => by
    rw [real_inner_comm]; exact hAB i j
  have hAi : Function.Injective A := fun i j h => va_injective (hinj (sub_left_injective h))
  have hBi : Function.Injective B := fun i j h => vb_injective (hinj (sub_left_injective h))
  have hA01 : A 0 ≠ A 1 := fun h => absurd (hAi h) (by decide)
  have hA02 : A 0 ≠ A 2 := fun h => absurd (hAi h) (by decide)
  have hA12 : A 1 ≠ A 2 := fun h => absurd (hAi h) (by decide)
  have hB01 : B 0 ≠ B 1 := fun h => absurd (hBi h) (by decide)
  have hB02 : B 0 ≠ B 2 := fun h => absurd (hBi h) (by decide)
  have hB12 : B 1 ≠ B 2 := fun h => absurd (hBi h) (by decide)
  let v : Fin 5 → ℝ^m := ![A 0 - A 1, A 0 - A 2, B 0 - B 1, B 0 - B 2, A 0]
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (g 0 • (A 0 - A 1) + g 1 • (A 0 - A 2)) + (g 2 • (B 0 - B 1) + g 3 • (B 0 - B 2))
        + g 4 • A 0 = 0 := by
      rw [← hg, Fin.sum_univ_five]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four]
      abel
    have i1 := congrArg (fun z => inner ℝ (B 0 - B 1) z) hsum
    have i2 := congrArg (fun z => inner ℝ (B 0 - B 2) z) hsum
    have i3 := congrArg (fun z => inner ℝ z (B 0)) hsum
    simp only [inner_zero_right, inner_zero_left, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hAB,
      hBA] at i1 i2 i3
    have hyy : inner ℝ (g 2 • (B 0 - B 1) + g 3 • (B 0 - B 2))
        (g 2 • (B 0 - B 1) + g 3 • (B 0 - B 2)) = 0 := by
      simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right]
      linear_combination g 2 * i1 + g 3 * i2
    have hy := inner_self_eq_zero.1 hyy
    obtain ⟨h2, h3⟩ := pair_indep (hB 0) (hB 1) (hB 2) hB01 hB02 hB12 (by simpa using hy)
    rw [h2, h3] at i3
    have h4 : g 4 = 0 := by linarith
    rw [h4, hy, zero_smul, add_zero, add_zero] at hsum
    obtain ⟨h0, h1⟩ := pair_indep (hA 0) (hA 1) (hA 2) hA01 hA02 hA12 hsum
    intro k
    fin_cases k <;> assumption
  have := hli.fintype_card_le_finrank
  simpa using this

/-- Coordinates of the unit-distance embedding of `K_{1,3,3}` in `ℝ⁵`. -/
noncomputable def kc (u : VK) (k : Fin 5) : ℝ :=
  if u.1 = 0 then (if k = 4 then √2 / 2 else 0)
  else if (u.1 = 1 ∧ k.val < 2) ∨ (u.1 = 2 ∧ 2 ≤ k.val ∧ k.val < 4) then
    (if (u.2.val = 1 ∧ k.val % 2 = 0) ∨ (u.2.val = 2 ∧ k.val % 2 = 1) then -1 / 2 else 1 / 2)
  else 0

/-- The unit-distance embedding of `K_{1,3,3}` in `ℝ⁵`. -/
noncomputable def kemb (u : VK) : ℝ^5 := WithLp.toLp 2 (kc u)

theorem dist_kemb (u v : VK) (h : K133.Adj u v) : dist (kemb u) (kemb v) = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [K133_adj] at h
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
  simp only [kemb, Real.dist_eq, sq_abs, Fin.sum_univ_five]
  fin_cases u <;> fin_cases v <;> simp [kc] at h ⊢ <;>
    first
    | linear_combination (1 / 4 : ℝ) * h2
    | norm_num

theorem kemb_injective : Function.Injective kemb := by
  intro u v h
  have hk : ∀ k, kc u k = kc v k := fun k => congrArg (fun p : ℝ^5 => p k) h
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have hs : (√2 / 2 : ℝ) ≠ 0 := by positivity
  revert h0 h1 h2 h3 h4
  fin_cases u <;> fin_cases v <;> first | (intros; rfl) | (simp [kc, hs, hs.symm]; try norm_num)

theorem K133_hasDimension_five : K133.HasDimension 5 := by
  refine ⟨⟨kemb, kemb_injective, fun u v huv => dist_kemb u v huv⟩, ?_⟩
  rintro m ⟨f, hinj, hf⟩
  exact five_le_of_K133 f hinj hf

/-- Adjacency in `K_{1,3,3}` is decidable (different parts). Used only as a local instance. -/
@[instance_reducible]
def decAdj : DecidableRel K133.Adj := fun u v => decidable_of_iff (u.1 ≠ v.1) K133_adj.symm

attribute [local instance] decAdj

theorem K133_edges : K133.edgeSet.ncard = 15 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- **Erdős #1007, dimension five extremal graphs.** `K₆` and `K_{1,3,3}` both have dimension `5`
and `15` edges. -/
theorem dimension_five_extremal :
    type_of% @_root_.Erdos1007.erdos_1007.variants.dimension_five_extremal :=
  ⟨⟨K6_hasDimension_five, K6_edges⟩, ⟨K133_hasDimension_five, K133_edges⟩⟩

end ErdosSwarm.Erdos1007
