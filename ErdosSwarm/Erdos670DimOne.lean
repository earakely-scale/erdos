import ErdosSwarm.Erdos670

/-!
# Erdős #670 for `d = 1`: diameter at least `(1 - o(1)) n²`

Formal Conjectures `Erdos670.erdos_670.variants.dim_one`
(`FormalConjectures/ErdosProblems/670.lean`, Erdős [Er97f]): if `n` points of `ℝ¹` have
*separated distances* (distinct unordered pairs of distinct points have distances at least `1`
apart), then for every `ε > 0` and all large `n` their diameter is at least `(1 - ε) n²`.

Proof, with a fixed window `k > 2 / ε`. List the points `x₀ < ⋯ < x_{n-1}` and take the
`M = (n - k) k` window distances `x_{i+j+1} - x_i` with `i < n - k` and `j < k`.

* They come from distinct pairs of points, so they are pairwise at least `1` apart. Each is at
  least `1`, by `one_le_dist_of_separated` (needs `n ≥ 3`). So their sum is at least
  `M (M + 1) / 2` (`card_mul_succ_le_two_mul_sum_of_separated`, which reuses
  `card_le_max'_of_separated`).
* For fixed `j`, `∑_{i < n-k} (x_{i+j+1} - x_i) = ∑_{t ≤ j} (x_{n-k+t} - x_t) ≤ (j + 1) D`, where
  `D = x_{n-1} - x₀ ≤ diam` (`sum_range_sub_window`). Summing over `j < k` gives at most
  `k (k + 1) D / 2`.

Hence `M (M + 1) ≤ k (k + 1) D` (`window_bound`), so `D ≥ (k / (k + 1)) (n - k)²`. For `k > 2 / ε`
and `n > 2k² + k + 3` this is at least `(1 - ε) n²`. The transfer from `ℝ¹` to `ℝ` uses the
coordinate isometry `x ↦ x 0`.

All claims here are Lean-checked.
-/

namespace ErdosSwarm.Erdos670

open Finset

/-- `n` reals, each at least `1` and pairwise at least `1` apart, sum to at least
`n (n + 1) / 2`. -/
theorem card_mul_succ_le_two_mul_sum_of_separated (T : Finset ℝ) (h1 : ∀ x ∈ T, 1 ≤ x)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 1 ≤ |x - y|) :
    (T.card : ℝ) * (T.card + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · simp [hTe]
    set M := T.max' hTne with hM
    have hMT : M ∈ T := T.max'_mem hTne
    have hcard : (T.erase M).card + 1 = T.card := Finset.card_erase_add_one hMT
    have ihT := ih (T.erase M) (Finset.erase_ssubset hMT)
      (fun x hx => h1 x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
    have hmax := card_le_max'_of_separated T hTne h1 hsep
    rw [← Finset.add_sum_erase T _ hMT]
    have hc : (T.card : ℝ) = ((T.erase M).card : ℝ) + 1 := by exact_mod_cast hcard.symm
    rw [hc] at hmax ⊢
    nlinarith

/-- A sum of window differences telescopes: both sides equal
`∑_{i < m} ∑_{t < j} (f (i + t + 1) - f (i + t))`. -/
theorem sum_range_sub_window (f : ℕ → ℝ) (m j : ℕ) :
    ∑ i ∈ range m, (f (i + j) - f i) = ∑ t ∈ range j, (f (m + t) - f t) := by
  have h1 : ∀ i, f (i + j) - f i = ∑ t ∈ range j, (f (i + (t + 1)) - f (i + t)) := by
    intro i
    rw [Finset.sum_range_sub (fun t => f (i + t)) j]
    simp
  have h2 : ∀ t, f (m + t) - f t = ∑ i ∈ range m, (f ((i + 1) + t) - f (i + t)) := by
    intro t
    rw [Finset.sum_range_sub (fun i => f (i + t)) m]
    simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_congr rfl (fun t _ => h2 t),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show i + 1 + t = i + (t + 1) by ring]

/-- Gauss: `2 ∑_{j < k} (j + 1) = k (k + 1)`. -/
theorem two_mul_sum_range_cast_succ (k : ℕ) : 2 * ∑ j ∈ range k, ((j : ℝ) + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The window bound on indices. Let `f` be monotone on `[0, n)` and `k < n`. Suppose the
`(n - k) k` differences `f (i + j + 1) - f i` (`i < n - k`, `j < k`) are each at least `1` and
pairwise at least `1` apart. Then with `M = (n - k) k`,
`M (M + 1) ≤ k (k + 1) (f (n - 1) - f 0)`. -/
theorem window_bound (f : ℕ → ℝ) (n k : ℕ) (hkn : k < n)
    (hmono : ∀ a b, a ≤ b → b < n → f a ≤ f b)
    (h1 : ∀ i j, i < n - k → j < k → 1 ≤ f (i + (j + 1)) - f i)
    (hsep : ∀ i j i' j', i < n - k → j < k → i' < n - k → j' < k → (i, j) ≠ (i', j') →
      1 ≤ |(f (i + (j + 1)) - f i) - (f (i' + (j' + 1)) - f i')|) :
    (((n - k) * k : ℕ) : ℝ) * (((n - k) * k : ℕ) + 1) ≤ (k * (k + 1) : ℝ) * (f (n - 1) - f 0) := by
  classical
  set Q := (range (n - k)) ×ˢ (range k) with hQ
  set g : ℕ × ℕ → ℝ := fun p => f (p.1 + (p.2 + 1)) - f p.1 with hg
  have hinj : Set.InjOn g (Q : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq hgg
    simp only [hQ, coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    by_contra hne
    have := hsep i j i' j' hp.1 hp.2 hq.1 hq.2 hne
    simp only [hg] at hgg
    rw [hgg, sub_self, abs_zero] at this
    linarith
  set T := Q.image g with hT
  have hcardT : T.card = (n - k) * k := by
    rw [hT, card_image_of_injOn hinj, hQ, card_product, card_range, card_range]
  have hsumT : ∑ x ∈ T, x = ∑ p ∈ Q, g p := by
    rw [hT, sum_image hinj]
  have hlow := card_mul_succ_le_two_mul_sum_of_separated T
    (by
      intro x hx
      rw [hT, mem_image] at hx
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := hx
      rw [hQ, mem_product, mem_range, mem_range] at hp
      exact h1 i j hp.1 hp.2)
    (by
      intro x hx y hy hxy
      rw [hT, mem_image] at hx hy
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := hx
      obtain ⟨⟨i', j'⟩, hq, rfl⟩ := hy
      rw [hQ, mem_product, mem_range, mem_range] at hp hq
      refine hsep i j i' j' hp.1 hp.2 hq.1 hq.2 ?_
      rintro h
      apply hxy
      rw [h])
  rw [hcardT, hsumT] at hlow
  -- upper bound on the sum
  have hup : ∑ p ∈ Q, g p ≤ ∑ j ∈ range k, ((j : ℝ) + 1) * (f (n - 1) - f 0) := by
    rw [hQ, sum_product, sum_comm]
    refine sum_le_sum fun j hj => ?_
    rw [mem_range] at hj
    simp only [hg]
    rw [sum_range_sub_window f (n - k) (j + 1)]
    calc ∑ t ∈ range (j + 1), (f (n - k + t) - f t)
        ≤ ∑ t ∈ range (j + 1), (f (n - 1) - f 0) := by
          refine sum_le_sum fun t ht => ?_
          rw [mem_range] at ht
          have ha := hmono (n - k + t) (n - 1) (by omega) (by omega)
          have hb := hmono 0 t (by omega) (by omega)
          linarith
      _ = ((j : ℝ) + 1) * (f (n - 1) - f 0) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  rw [← sum_mul] at hup
  have hgauss := two_mul_sum_range_cast_succ k
  calc (((n - k) * k : ℕ) : ℝ) * (((n - k) * k : ℕ) + 1) ≤ 2 * ∑ p ∈ Q, g p := hlow
    _ ≤ 2 * ((∑ j ∈ range k, ((j : ℝ) + 1)) * (f (n - 1) - f 0)) := by linarith
    _ = (k * (k + 1) : ℝ) * (f (n - 1) - f 0) := by rw [← mul_assoc, hgauss]

/-- The window bound for a finset of reals with separated distances, against its diameter. -/
theorem window_bound_real (S : Finset ℝ) (hS : _root_.Erdos670.HasSeparatedDistances S) (k : ℕ)
    (h3 : 3 ≤ S.card) (hkn : k < S.card) :
    (((S.card - k) * k : ℕ) : ℝ) * (((S.card - k) * k : ℕ) + 1) ≤
      (k * (k + 1) : ℝ) * Metric.diam (S : Set ℝ) := by
  classical
  set n := S.card with hn
  set e := S.orderEmbOfFin hn.symm with he
  let f : ℕ → ℝ := fun i => if h : i < n then e ⟨i, h⟩ else 0
  have hf : ∀ i (h : i < n), f i = e ⟨i, h⟩ := fun i h => dif_pos h
  have hmem : ∀ i, i < n → f i ∈ S := fun i h => by
    rw [hf i h]; exact S.orderEmbOfFin_mem hn.symm _
  have hmono : ∀ a b, a ≤ b → b < n → f a ≤ f b := by
    intro a b hab hb
    rw [hf a (by omega), hf b hb]
    exact e.monotone (Fin.mk_le_mk.mpr hab)
  have hstrict : ∀ a b, a < b → b < n → f a < f b := by
    intro a b hab hb
    rw [hf a (by omega), hf b hb]
    exact e.strictMono (Fin.mk_lt_mk.mpr hab)
  have hinj : ∀ a b, a < n → b < n → f a = f b → a = b := by
    intro a b ha hb h
    rw [hf a ha, hf b hb] at h
    exact Fin.mk.inj_iff.mp (e.injective h)
  have hdist : ∀ a b, a < b → b < n → dist (f b) (f a) = f b - f a := by
    intro a b hab hb
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hstrict a b hab hb))]
  have hcore := window_bound f n k hkn hmono ?_ ?_
  · have hD : f (n - 1) - f 0 ≤ Metric.diam (S : Set ℝ) := by
      have := Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
        (hmem (n - 1) (by omega)) (hmem 0 (by omega))
      rw [Real.dist_eq] at this
      linarith [le_abs_self (f (n - 1) - f 0)]
    have hk : (0 : ℝ) ≤ k * (k + 1) := by positivity
    exact hcore.trans (mul_le_mul_of_nonneg_left hD hk)
  · intro i j hi hj
    have hlt : i < i + (j + 1) := by omega
    have hb : i + (j + 1) < n := by omega
    have := one_le_dist_of_separated hS h3 (hmem _ hb) (hmem i (by omega))
      (fun h => hlt.ne (hinj _ _ (by omega) hb h.symm))
    rwa [hdist i _ hlt hb] at this
  · intro i j i' j' hi hj hi' hj' hne
    have hb : i + (j + 1) < n := by omega
    have hb' : i' + (j' + 1) < n := by omega
    have key := hS (f (i + (j + 1))) (hmem _ hb) (f i) (hmem i (by omega))
      (f (i' + (j' + 1))) (hmem _ hb') (f i') (hmem i' (by omega)) ?_ ?_ ?_
    · rwa [hdist i _ (by omega) hb, hdist i' _ (by omega) hb'] at key
    · intro h; have := hinj _ _ hb (by omega) h; omega
    · intro h; have := hinj _ _ hb' (by omega) h; omega
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 := hinj _ _ hb hb' h1
        have e2 := hinj _ _ (by omega) (by omega) h2
        exact hne (Prod.ext e2 (by omega))
      · have e1 := hinj _ _ hb (by omega) h1
        have e2 := hinj _ _ (by omega) hb' h2
        omega

/-- Distance in `ℝ¹` is the distance of the coordinates. -/
theorem dist_fin_one_eq (x y : EuclideanSpace ℝ (Fin 1)) : dist x y = dist (x 0) (y 0) := by
  rw [EuclideanSpace.dist_eq]
  simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- The coordinate map `ℝ¹ → ℝ` is an isometry. -/
theorem isometry_apply_zero : Isometry (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
  Isometry.of_dist_eq fun x y => (dist_fin_one_eq x y).symm

/-- The window bound in `ℝ¹`: if `A` has `n ≥ 3` points with separated distances and `k < n`,
then `M (M + 1) ≤ k (k + 1) diam A` with `M = (n - k) k`. -/
theorem window_bound_euclidean (A : Finset (EuclideanSpace ℝ (Fin 1)))
    (hA : _root_.Erdos670.HasSeparatedDistances A) (k : ℕ) (h3 : 3 ≤ A.card) (hkn : k < A.card) :
    (((A.card - k) * k : ℕ) : ℝ) * (((A.card - k) * k : ℕ) + 1) ≤
      (k * (k + 1) : ℝ) * Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  classical
  set φ := fun x : EuclideanSpace ℝ (Fin 1) => x 0 with hφ
  have hiso : Isometry φ := isometry_apply_zero
  set S := A.image φ with hSdef
  have hcard : S.card = A.card := card_image_of_injective _ hiso.injective
  have hdiam : Metric.diam (S : Set ℝ) = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [hSdef, coe_image, hiso.diam_image]
  have hS : _root_.Erdos670.HasSeparatedDistances S := by
    intro a ha b hb c hc e he hab hce hne
    rw [hSdef, mem_image] at ha hb hc he
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨b, hb, rfl⟩ := hb
    obtain ⟨c, hc, rfl⟩ := hc
    obtain ⟨e, he, rfl⟩ := he
    rw [hiso.dist_eq, hiso.dist_eq]
    refine hA a ha b hb c hc e he (fun h => hab (by rw [h])) (fun h => hce (by rw [h])) ?_
    intro h
    apply hne
    simpa using congrArg (Sym2.map φ) h
  have := window_bound_real S hS k (hcard ▸ h3) (hcard ▸ hkn)
  rwa [hcard, hdiam] at this

/-- Erdős #670 for `d = 1` (Erdős [Er97f]), `Erdos670.erdos_670.variants.dim_one`: `n` points
of `ℝ¹` with separated distances have diameter at least `(1 - ε) n²` for all large `n`. -/
theorem dim_one :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      ∀ A : Finset (EuclideanSpace ℝ (Fin 1)), A.card = n →
        _root_.Erdos670.HasSeparatedDistances A →
        (1 - ε) * (n : ℝ) ^ 2 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (k : ℝ) ^ 2 + k + 3)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn A hcard hA => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < k := lt_trans (div_pos two_pos hε) hk
  have hkn : k < n := by
    have : (k : ℝ) < n := by nlinarith
    exact_mod_cast this
  have h3 : 3 ≤ n := by
    have : (3 : ℝ) < n := by nlinarith
    exact_mod_cast this.le
  have hb := window_bound_euclidean A hA k (hcard ▸ h3) (hcard ▸ hkn)
  rw [hcard] at hb
  set D := Metric.diam (A : Set (EuclideanSpace ℝ (Fin 1))) with hD
  set m : ℝ := (n : ℝ) - k with hm
  have hcast : (((n - k) * k : ℕ) : ℝ) = m * k := by
    rw [hm]; push_cast [Nat.cast_sub hkn.le]; ring
  rw [hcast] at hb
  have hmpos : 0 < m := by rw [hm]; exact sub_pos.mpr (by exact_mod_cast hkn)
  have hεk : 2 < ε * k := by
    have := (div_lt_iff₀ hε).mp hk
    linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have hn2 : 2 * (k : ℝ) ^ 2 < n := by linarith
  -- `m (m k + 1) ≤ (k + 1) D`
  have h1 : m * (m * k + 1) ≤ (k + 1) * D := by
    have : (k : ℝ) * (m * (m * k + 1)) ≤ k * ((k + 1) * D) := by nlinarith
    exact le_of_mul_le_mul_left this hkpos
  -- `(1 - ε) n² (k + 1) ≤ m² k`
  have h2 : (1 - ε) * (n : ℝ) ^ 2 * (k + 1) ≤ m ^ 2 * k := by
    have e1 : m ^ 2 * k - (1 - ε) * (n : ℝ) ^ 2 * (k + 1) =
        n * (ε * (k + 1) * n - n - 2 * k ^ 2) + k ^ 3 := by rw [hm]; ring
    have e2 : 2 * (n : ℝ) < ε * k * n := by nlinarith
    have e3 : 0 ≤ ε * (n : ℝ) := by positivity
    have e4 : 0 ≤ ε * (k + 1) * n - n - 2 * k ^ 2 := by nlinarith
    have e5 : 0 ≤ (n : ℝ) * (ε * (k + 1) * n - n - 2 * k ^ 2) + k ^ 3 := by positivity
    linarith
  have h3' : (1 - ε) * (n : ℝ) ^ 2 * (k + 1) ≤ D * (k + 1) := by nlinarith
  exact le_of_mul_le_mul_right h3' (by linarith)

end ErdosSwarm.Erdos670
