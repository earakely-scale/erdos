import ErdosSwarm.Erdos530Marginal.CliqueTight

/-!
# Erdős #530 P9ej: the clique rows are only needed up to a factor tending to 1

`ApproxCliqueTight δ a G` says that a point of the box `[0, δ]^V` satisfying all clique rows lies
in `a` times the stable-set polytope. The marginal inequality then holds with `a` times the
clique constant, and the deletion theorem still gives `1/√2` if `a = a_K → 1` as `K → ∞`.

* `limsup_le_of_deletion_approx`: the conditional theorem with factors `a_K → 1`.
* `approxCliqueTight_of_covers`: it is enough to cover each integer weighting `n ≤ δ N` whose
  clique sums are at most `N` by `a N` independent sets. This is the form in which edge-colouring
  theorems for hypergraphs with small codegree apply.
* `not_approxCliqueTight_blowup`: the 5-cycle with every vertex replaced by a `t`-clique is not
  `(1/(2t), a)`-tight for any `a < 5/4`, for every `t ≥ 1`. So no `δ > 0` works for all graphs.

**Not Lean-checked:** the deletion hypothesis, which is open. No unconditional bound changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
variable {V : Type*}

/-- If every integer weighting `n ≤ δ N` with clique sums at most `N` is covered by at most `a N`
independent sets, then the clique rows are tight up to `a` in the box of side `δ`. -/
theorem approxCliqueTight_of_covers [Finite V] {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    (h : ∀ (N : ℕ) (n : V → ℕ), 0 < N → (∀ v, (n v : ℚ) ≤ δ * N) →
      (∀ K : Finset V, G.IsClique (K : Set V) → ∑ v ∈ K, n v ≤ N) →
      ∃ (r : ℕ) (S : Fin r → Set V), (r : ℚ) ≤ a * N ∧ (∀ i, G.IsIndepSet (S i)) ∧
        ∀ v, (n v : ℚ) ≤ ∑ i, (S i).indicator 1 v) :
    ApproxCliqueTight δ a G := by
  classical
  cases nonempty_fintype V
  intro x h0 h1 h2
  -- a common denominator
  set N : ℕ := ∏ v, (x v).den with hN
  have hN0 : 0 < N := prod_pos fun v _ => (x v).den_pos
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN0
  have hn : ∀ v, ∃ k : ℕ, (k : ℚ) = x v * N := fun v => by
    obtain ⟨d, hd⟩ : (x v).den ∣ N := dvd_prod_of_mem _ (mem_univ v)
    refine ⟨(x v).num.toNat * d, ?_⟩
    have e : (((x v).num.toNat : ℤ) : ℚ) = (x v).num := by
      rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (h0 v))]
    have e' : (((x v).num.toNat : ℕ) : ℚ) = (x v).num := by exact_mod_cast e
    rw [hd]
    push_cast
    rw [e', ← mul_assoc, Rat.mul_den_eq_num]
  choose n hn using hn
  obtain ⟨r, S, hr, hS, hc⟩ := h N n hN0
    (fun v => by rw [hn]; exact mul_le_mul_of_nonneg_right (h1 v) hN'.le) (fun K hK => by
      have : (∑ v ∈ K, (n v : ℚ)) ≤ N := by
        simp only [hn, ← sum_mul]
        exact mul_le_of_le_one_left hN'.le (h2 K hK)
      exact_mod_cast this)
  have haN : 0 < a * N := mul_pos ha hN'
  -- pad with empty sets
  have hy : (fun v => ∑ i, (1 / (a * N)) * (S i).indicator (1 : V → ℚ) v) ∈ stab G := by
    have hm := (convex_convexHull ℚ
        {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
      (t := (univ : Finset (Option (Fin r))))
      (w := fun o => o.elim (1 - r / (a * N)) fun _ => 1 / (a * N))
      (z := fun o => o.elim ((∅ : Set V).indicator 1) fun i => (S i).indicator 1)
      (by
        rintro (_ | i) _
        · exact sub_nonneg.2 ((div_le_one haN).2 hr)
        · exact div_nonneg zero_le_one haN.le)
      (by
        simp only [Fintype.sum_option, Option.elim, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring)
      (by
        rintro (_ | i) _
        · exact subset_convexHull ℚ _ ⟨∅, by simp [IsIndepSet], rfl⟩
        · exact subset_convexHull ℚ _ ⟨S i, hS i, rfl⟩)
    refine (congrArg (· ∈ stab G) (funext fun v => ?_)).mpr hm
    simp [Fintype.sum_option, Finset.sum_apply]
  refine mem_stab_of_le hy (fun v => div_nonneg (h0 v) ha.le) fun v => ?_
  rw [← mul_sum, one_div, ← div_eq_inv_mul, div_le_div_iff₀ ha haN]
  have := mul_le_mul_of_nonneg_left (hc v) ha.le
  rw [hn] at this
  linarith

/-- The 5-cycle with every vertex replaced by a `t`-clique. -/
def cycleBlowup (t : ℕ) : SimpleGraph (Fin 5 × Fin t) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)
  symm := ⟨fun p q h => ⟨h.1.symm, by
    rcases h.2 with h | h | h
    exacts [.inl h.symm, .inr (.inr h), .inr (.inl h)]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The blown-up 5-cycle is not clique-tight in the box of side `1/(2t)`, even up to a factor
`a < 5/4`. -/
theorem not_approxCliqueTight_blowup {t : ℕ} (ht : 0 < t) {a : ℚ} (ha : 0 < a) (ha' : a < 5 / 4) :
    ¬ ApproxCliqueTight (1 / (2 * (t : ℚ))) a (cycleBlowup t) := by
  classical
  intro h
  have ht' : (0 : ℚ) < t := by exact_mod_cast ht
  have key1 : ∀ T : Finset (Fin 5), (∀ p ∈ T, ∀ q ∈ T, p = q ∨ p = q + 1 ∨ q = p + 1) →
      T.card ≤ 2 := by decide
  have key2 : ∀ T : Finset (Fin 5), (∀ p ∈ T, ∀ q ∈ T, p ≠ q → ¬ (p = q + 1 ∨ q = p + 1)) →
      T.card ≤ 2 := by decide
  have hm := h (fun _ => 1 / (2 * t)) (fun _ => by positivity) (fun _ => le_rfl) (fun K hK => by
    have h1 : K ⊆ (K.image Prod.fst) ×ˢ (univ : Finset (Fin t)) := fun p hp =>
      mem_product.2 ⟨mem_image_of_mem _ hp, mem_univ _⟩
    have h2 : (K.image Prod.fst).card ≤ 2 := key1 _ fun p hp q hq => by
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      by_cases e : p' = q'
      · exact .inl (by rw [e])
      · exact (hK hp' hq' e).2
    have h3 : K.card ≤ 2 * t := by
      refine (card_le_card h1).trans ?_
      rw [card_product, card_univ, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ h2
    have h3' : (K.card : ℚ) ≤ 2 * t := by exact_mod_cast h3
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    exact h3')
  -- every point of the polytope has coordinate sum at most 2
  have hs : stab (cycleBlowup t) ⊆ {x | ∑ v, x v ≤ 2} := by
    refine convexHull_min ?_ (convex_halfSpace_le ⟨fun x y => by simp [sum_add_distrib],
      fun c x => by simp [mul_sum]⟩ 2)
    rintro _ ⟨S, hS, rfl⟩
    have e : ∑ v, S.indicator (1 : Fin 5 × Fin t → ℚ) v = (univ.filter (· ∈ S)).card := by
      simp [Set.indicator_apply]
    have hc : (univ.filter (· ∈ S)).card = ((univ.filter (· ∈ S)).image Prod.fst).card := by
      refine (card_image_of_injOn fun p hp q hq hpq => ?_).symm
      by_contra hne
      exact hS (by simpa using hp) (by simpa using hq) hne ⟨hne, .inl hpq⟩
    have h2 : ((univ.filter (· ∈ S)).image Prod.fst).card ≤ 2 := key2 _ fun p hp q hq hne hadj => by
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hp
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hq
      have hpq : p' ≠ q' := fun e => hne (by rw [e])
      exact hS (by simpa using hp') (by simpa using hq') hpq ⟨hpq, .inr hadj⟩
    change ∑ v, S.indicator (1 : Fin 5 × Fin t → ℚ) v ≤ 2
    rw [e, hc]
    exact_mod_cast h2
  have h5 : ∑ _v : Fin 5 × Fin t, 1 / (2 * (t : ℚ)) / a ≤ 2 := hs hm
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    div_div, mul_one_div, div_le_iff₀ (by positivity)] at h5
  push_cast at h5
  nlinarith

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Conditional theorem, approximate form.** Suppose that, for infinitely many `K`, every final
leaf becomes `(b (2 - b), a_K)`-tight, `b = 1/K`, after deleting `ε_K m` vertices, where
`ε_K / √K → 0` and `a_K → 1`. Then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_approx {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∃ X ⊆ P.live, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_forall_gt fun c hc => ?_
  have h1 : Tendsto (fun K : ℕ => Real.sqrt (a K / (2 - 1 / (K : ℝ)))) atTop
      (𝓝 (1 / Real.sqrt 2)) := by
    have := (halim.div ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 2)
      (by norm_num)).sqrt
    rwa [sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one] at this
  have h3 := h1.add hlim
  rw [add_zero] at h3
  obtain ⟨K, hK, hK2, hKc⟩ := (h.and_eventually
    ((eventually_ge_atTop 2).and (h3.eventually (gt_mem_nhds hc)))).exists
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hK1 : 0 < 2 - 1 / (K : ℝ) := by
    have : 1 / (K : ℝ) < 2 := by
      rw [div_lt_iff₀ hK0]
      have : (2 : ℝ) ≤ K := by exact_mod_cast hK2
      linarith
    linarith
  have ha0 : (0 : ℝ) < a K := by exact_mod_cast ha K
  have hδ : 0 ≤ (a K : ℝ) * ((1 / (K : ℝ)) / (2 - 1 / (K : ℝ))) := by positivity
  refine eventually_atTop.mp (eventually_ell_lt_of_deletion_const hK2 (hε K) hδ
    (lt_of_eq_of_lt ?_ hKc) fun A hA => ?_)
  · rw [← Real.sqrt_mul hδ]
    congr 2
    field_simp
  · filter_upwards [hK A hA] with M hM C hC hcard P hP
    obtain ⟨X, hX, hXc, hp⟩ := hM C hC hcard P hP
    exact ⟨X, hX, hXc, fun sel hsel w =>
      sum_sq_marg_approxCliqueTight sdiff_subset (ha K) hp hK2 le_rfl hsel w⟩

end ErdosSwarm.Erdos530Marginal
