import ErdosSwarm.Erdos530Replication
import ErdosSwarm.Erdos530Marginal.ApproxCliqueTight
import ErdosSwarm.Erdos530Marginal.DenseCore

/-!
# Erdős #530 P9fm: random deletions are enough

The deletion hypothesis of `ApproxCliqueTight.lean` asks for one set of at most `ε_K m` sites whose
removal leaves a clique-tight graph. Here the deleted sets may be large, as long as each prescribed
weight of total at least `ε_K m` loses only a small fraction.

* `ApproxCliqueTight.of_random_deletion`: delete a random set `X` that contains each vertex with
  probability at most `η`. If `G[Y \ X]` is always `(δ, a)`-clique-tight, then `G[Y]` is
  `(δ, a / (1 - η))`-clique-tight.
* `exists_mixed_strategy`: a minimax statement. If every weighting `w ≤ 1` of total at least `B`
  has a set that takes at most an `η`-fraction of it, then one probability distribution on
  the sets takes each point with probability at most `3 η`, except for at most `B` points.
* `exists_deletion_of_weighted` and `limsup_le_of_deletion_weighted`: the resulting weaker form of
  the deletion hypothesis.

The weighted hypothesis is open. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical

section Minimax
variable {α ι : Type*} [Fintype α] [Fintype ι]

/-- **Minimax with bounded weights.** Let `0 ≤ c i v ≤ 1`. Suppose that for every weighting
`0 ≤ w ≤ 1` of total at least `B` some `i` has `∑ v, c i v * w v ≤ η ∑ v, w v`. Then some rational
probability distribution `q` on the indices has `∑ i, q i * c i v ≤ 3 η` for all but at most `B` of
the points `v`. -/
theorem exists_mixed_strategy (c : ι → α → ℝ) {B η : ℝ} (hB : 0 < B) (hη : 0 < η)
    (hα : B ≤ Fintype.card α) (hc0 : ∀ i v, 0 ≤ c i v) (hc1 : ∀ i v, c i v ≤ 1)
    (h : ∀ w : α → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → B ≤ ∑ v, w v →
      ∃ i, ∑ v, c i v * w v ≤ η * ∑ v, w v) :
    ∃ q : ι → ℚ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      ((univ.filter fun v => 3 * η < ∑ i, (q i : ℝ) * c i v).card : ℝ) ≤ B := by
  -- `D`: the points below `t + s` for a cheap pair `(t, s)`; `P`: the achievable loss vectors
  let D : Set (α → ℝ) := {p | ∃ (s : α → ℝ) (t : ℝ), (∀ v, 0 ≤ s v) ∧ 0 ≤ t ∧
    (∀ v, p v < t + s v) ∧ t * B + ∑ v, s v < 5 / 4 * η * B}
  let P : Set (α → ℝ) := {p | ∃ q : ι → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
    p = fun v => ∑ i, q i * c i v}
  have hηB : 0 < η * B := mul_pos hη hB
  have hD : IsOpen D := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨s, t, h1, h2, h3, h4⟩ => ?_
    have : IsOpen (Set.univ.pi fun v => Set.Iio (t + s v)) :=
      isOpen_set_pi Set.finite_univ fun v _ => isOpen_Iio
    exact Filter.mem_of_superset (this.mem_nhds fun v _ => h3 v)
      fun p' hp' => ⟨s, t, h1, h2, fun v => hp' v trivial, h4⟩
  have hDc : Convex ℝ D := by
    rintro p ⟨s, t, h1, h2, h3, h4⟩ p' ⟨s', t', h1', h2', h3', h4'⟩ x y hx hy hxy
    refine ⟨fun v => x * s v + y * s' v, x * t + y * t', fun v => add_nonneg
      (mul_nonneg hx (h1 v)) (mul_nonneg hy (h1' v)), by positivity, fun v => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have a1 := h3 v
      have a2 := h3' v
      rcases hx.eq_or_lt with rfl | hx
      · obtain rfl : y = 1 := by linarith
        linarith
      · nlinarith [mul_pos hx (sub_pos.2 a1), mul_nonneg hy (sub_pos.2 a2).le]
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      rcases hx.eq_or_lt with rfl | hx
      · obtain rfl : y = 1 := by linarith
        linarith
      · nlinarith [mul_pos hx (sub_pos.2 h4), mul_nonneg hy (sub_pos.2 h4').le]
  have hPc : Convex ℝ P := by
    rintro _ ⟨q, h1, h2, rfl⟩ _ ⟨q', h1', h2', rfl⟩ x y hx hy hxy
    refine ⟨fun i => x * q i + y * q' i, fun i => add_nonneg (mul_nonneg hx (h1 i))
      (mul_nonneg hy (h1' i)), ?_, funext fun v => ?_⟩
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, h2', mul_one, mul_one, hxy]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
  have hmeet : ¬ Disjoint D P := by
    intro hdis
    obtain ⟨f, u, hfD, hfP⟩ := geometric_hahn_banach_open hDc hD hPc hdis
    let w : α → ℝ := fun v => f (Pi.single v 1)
    have hf : ∀ p : α → ℝ, f p = ∑ v, p v * w v := fun p => by
      conv_lhs => rw [← Finset.univ_sum_single p]
      rw [map_sum]
      refine sum_congr rfl fun v _ => ?_
      have : (Pi.single v (p v) : α → ℝ) = p v • Pi.single v 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    have hsingle : ∀ v x, f (Pi.single v x) = x * w v := fun v x => by
      have : (Pi.single v x : α → ℝ) = x • Pi.single v 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul]
    have hu : 0 < u := by
      have := hfD 0 ⟨0, η, fun _ => le_rfl, hη.le, fun v => by simpa using hη, by
        simp only [Pi.zero_apply, sum_const_zero]; linarith⟩
      rwa [map_zero] at this
    have hw0 : ∀ v, 0 ≤ w v := by
      intro v
      by_contra hv
      push Not at hv
      have := hfD (Pi.single v (u / w v)) ⟨0, η, fun _ => le_rfl, hη.le, fun z => ?_, by
        simp only [Pi.zero_apply, sum_const_zero]; linarith⟩
      · rw [hsingle, div_mul_cancel₀ _ hv.ne] at this
        exact lt_irrefl _ this
      · rw [Pi.zero_apply, add_zero]
        rcases eq_or_ne z v with rfl | hz
        · rw [Pi.single_eq_same]
          exact (div_neg_of_pos_of_neg hu hv).trans hη
        · rwa [Pi.single_eq_of_ne hz]
    -- the weights are bounded by `μ` and have total at most `μ B`
    let μ := u / (9 / 8 * η * B)
    have hμ : 0 < μ := by positivity
    have hμu : μ * (9 / 8 * η * B) = u := div_mul_cancel₀ _ (by positivity)
    have hw1 : ∀ v, w v ≤ μ := by
      intro v
      have := hfD (Pi.single v (9 / 8 * η * B)) ⟨Pi.single v (9 / 8 * η * B), η / 16, fun z => ?_,
        by positivity, fun z => by linarith, by
          rw [Finset.sum_pi_single']
          simp only [mem_univ, if_true]
          linarith⟩
      · rw [hsingle] at this
        exact (le_div_iff₀ (by positivity)).2 (by linarith)
      · rcases eq_or_ne z v with rfl | hz
        · rw [Pi.single_eq_same]; positivity
        · rw [Pi.single_eq_of_ne hz]
    have hwB : ∑ v, w v ≤ μ * B := by
      have := hfD (fun _ => 9 / 8 * η) ⟨0, 9 / 8 * η + η / 16, fun _ => le_rfl, by positivity,
        fun v => by simp only [Pi.zero_apply]; linarith, by
          simp only [Pi.zero_apply, sum_const_zero]; linarith⟩
      rw [hf, ← mul_sum, ← hμu] at this
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 9 / 8 * η)
      linarith
    -- raise them to total exactly `μ B`
    obtain ⟨w', hww', hw'1, hw'B⟩ : ∃ w' : α → ℝ, (∀ v, w v ≤ w' v) ∧ (∀ v, w' v ≤ μ) ∧
        ∑ v, w' v = μ * B := by
      have hcard : μ * B ≤ μ * Fintype.card α := mul_le_mul_of_nonneg_left hα hμ.le
      rcases hwB.eq_or_lt with he | hlt
      · exact ⟨w, fun _ => le_rfl, hw1, he⟩
      have hden : 0 < μ * Fintype.card α - ∑ v, w v := by linarith
      let l := (μ * B - ∑ v, w v) / (μ * Fintype.card α - ∑ v, w v)
      have hl0 : 0 ≤ l := div_nonneg (by linarith) hden.le
      have hl1 : l ≤ 1 := (div_le_one hden).2 (by linarith)
      refine ⟨fun v => w v + l * (μ - w v), fun v => ?_, fun v => ?_, ?_⟩
      · linarith [mul_nonneg hl0 (sub_nonneg.2 (hw1 v))]
      · nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 (hw1 v))]
      · rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
          mul_comm (Fintype.card α : ℝ), div_mul_cancel₀ _ hden.ne']
        ring
    have hsum : ∑ v, w' v / μ = B := by rw [← sum_div, hw'B, mul_div_cancel_left₀ _ hμ.ne']
    obtain ⟨i, hi⟩ := h (fun v => w' v / μ)
      (fun v => div_nonneg ((hw0 v).trans (hww' v)) hμ.le)
      (fun v => (div_le_one hμ).2 (hw'1 v)) hsum.ge
    rw [hsum] at hi
    have h1 : u ≤ ∑ v, c i v * w v := by
      have := hfP (fun v => c i v) ⟨Pi.single i 1, fun j => ?_, by simp, funext fun v => ?_⟩
      · rwa [hf] at this
      · rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]; exact zero_le_one
        · rw [Pi.single_eq_of_ne hj]
      · rw [sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
          fun hh => absurd (mem_univ i) hh, Pi.single_eq_same, one_mul]
    have h2 : ∑ v, c i v * w v ≤ μ * ∑ v, c i v * (w' v / μ) := by
      rw [mul_sum]
      refine sum_le_sum fun v _ => ?_
      have : μ * (c i v * (w' v / μ)) = c i v * w' v := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left (hww' v) (hc0 i v)
    have h3 := mul_le_mul_of_nonneg_left hi hμ.le
    nlinarith [mul_pos hμ hηB]
  obtain ⟨p, ⟨s, t, hs, ht, hp, hcost⟩, q, hq0, hq1, rfl⟩ := Set.not_disjoint_iff.1 hmeet
  -- round `q` up to rationals and normalise
  let e : ℝ := η / (2 * (Fintype.card ι + 1))
  have he : 0 < e := by positivity
  have heN : Fintype.card ι * e ≤ η / 2 := by
    have : (Fintype.card ι + 1 : ℝ) * e = η / 2 := by simp only [e]; field_simp
    linarith
  choose r hr1 hr2 using fun i => exists_rat_btwn (lt_add_of_pos_right (q i) he)
  have hr0 : ∀ i, (0 : ℝ) ≤ r i := fun i => (hq0 i).trans (hr1 i).le
  have hR : (1 : ℝ) ≤ ((∑ i, r i : ℚ) : ℝ) := by
    rw [← hq1]
    push_cast
    exact sum_le_sum fun i _ => (hr1 i).le
  have hR' : (1 : ℚ) ≤ ∑ i, r i := by exact_mod_cast hR
  refine ⟨fun i => r i / ∑ j, r j, fun i => div_nonneg (by exact_mod_cast hr0 i) (by linarith),
    by rw [← sum_div, div_self (by linarith)], ?_⟩
  have hbad : ∀ v, 3 * η < ∑ i, ((r i / ∑ j, r j : ℚ) : ℝ) * c i v → 5 / 4 * η ≤ s v := by
    intro v hv
    have h1 : ∑ i, ((r i / ∑ j, r j : ℚ) : ℝ) * c i v ≤ ∑ i, (q i * c i v + e) := by
      refine sum_le_sum fun i _ => ?_
      have a1 : ((r i / ∑ j, r j : ℚ) : ℝ) ≤ r i := by
        rw [Rat.cast_div]
        exact div_le_self (hr0 i) hR
      have a2 := mul_le_mul_of_nonneg_right (a1.trans (hr2 i).le) (hc0 i v)
      nlinarith [mul_le_mul_of_nonneg_left (hc1 i v) he.le]
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 := hp v
    have h3 : t ≤ 5 / 4 * η := by
      refine le_of_mul_le_mul_right ?_ hB
      linarith [sum_nonneg fun v (_ : v ∈ univ) => hs v]
    linarith
  have h1 := card_nsmul_le_sum (univ.filter fun v => 3 * η <
    ∑ i, ((r i / ∑ j, r j : ℚ) : ℝ) * c i v) s (5 / 4 * η) fun v hv => hbad v (mem_filter.1 hv).2
  have h2 := sum_le_sum_of_subset_of_nonneg (filter_subset (fun v => 3 * η <
    ∑ i, ((r i / ∑ j, r j : ℚ) : ℝ) * c i v) univ) fun v _ _ => hs v
  rw [nsmul_eq_mul] at h1
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 5 / 4 * η)
  linarith [mul_nonneg ht hB.le]

end Minimax

variable {V : Type*} [DecidableEq V]

/-- If `G[Z]` is `(δ, a)`-clique-tight and `Z ⊆ Y`, then `x / a`, set to `0` outside `Z`, lies in
the stable-set polytope of `G[Y]` for every `x` in the box that satisfies the clique rows. -/
theorem ApproxCliqueTight.indicator_mem_stab {G : SimpleGraph V} {δ a : ℚ} {Y Z : Finset V}
    (hZY : Z ⊆ Y) (h : ApproxCliqueTight δ a (G.induce (Z : Set V)))
    {x : ↥(Y : Set V) → ℚ} (h0 : ∀ u, 0 ≤ x u) (h1 : ∀ u, x u ≤ δ)
    (h2 : ∀ K : Finset (Y : Set V), (G.induce (Y : Set V)).IsClique (K : Set (Y : Set V)) →
      ∑ u ∈ K, x u ≤ 1) :
    (fun u : ↥(Y : Set V) => if u.1 ∈ Z then x u / a else 0) ∈ stab (G.induce (Y : Set V)) := by
  let f : G.induce (Z : Set V) ↪g G.induce (Y : Set V) :=
    induceHomOfLE G (by exact_mod_cast hZY)
  have hx := extend_mem_stab f (h (x ∘ f) (fun _ => h0 _) (fun _ => h1 _) fun K hK => by
    have := h2 (K.map f.toEmbedding) (by
      intro p hp q hq hpq
      obtain ⟨p, hp', rfl⟩ := mem_map.1 (mem_coe.1 hp)
      obtain ⟨q, hq', rfl⟩ := mem_map.1 (mem_coe.1 hq)
      exact f.map_adj_iff.2 (hK hp' hq' fun e => hpq (by rw [e])))
    rwa [sum_map] at this)
  refine (congrArg (· ∈ stab _) (funext fun u => ?_)).mpr hx
  by_cases hu : u.1 ∈ Z
  · have hu' : u = f ⟨u.1, mem_coe.2 hu⟩ := rfl
    rw [if_pos hu]
    conv_rhs => rw [hu']
    rw [f.injective.extend_apply]
    rfl
  · rw [if_neg hu, Function.extend_apply', Pi.zero_apply]
    rintro ⟨w, hw⟩
    exact hu (congrArg Subtype.val hw ▸ mem_coe.1 w.2)

/-- **Random deletions.** Let `q` be a probability distribution on sets `X i` such that every vertex
of `Y` lies in `X i` with probability at most `η < 1`. If every `G[Y \ X i]` is
`(δ, a)`-clique-tight, then `G[Y]` is `(δ, a / (1 - η))`-clique-tight. The sets may be large. -/
theorem ApproxCliqueTight.of_random_deletion {ι : Type*} [Fintype ι] {G : SimpleGraph V}
    {δ a η : ℚ} (ha : 0 < a) (hη : η < 1) {Y : Finset V} (X : ι → Finset V) (q : ι → ℚ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hq : ∀ v ∈ Y, ∑ i, (if v ∈ X i then q i else 0) ≤ η)
    (h : ∀ i, ApproxCliqueTight δ a (G.induce ((Y \ X i : Finset V) : Set V))) :
    ApproxCliqueTight δ (a / (1 - η)) (G.induce (Y : Set V)) := by
  intro x h0 h1 h2
  have hη' : 0 < 1 - η := sub_pos.2 hη
  have hm := (convex_convexHull ℚ {x : ↥(Y : Set V) → ℚ | ∃ S : Set ↥(Y : Set V),
    (G.induce (Y : Set V)).IsIndepSet S ∧ x = S.indicator 1}).sum_mem (t := univ) (w := q)
    (fun i _ => hq0 i) hq1 fun i _ => (h i).indicator_mem_stab sdiff_subset h0 h1 h2
  refine mem_stab_of_le hm (fun v => div_nonneg (h0 v) (div_pos ha hη').le) fun v => ?_
  have hv : v.1 ∈ Y := mem_coe.1 v.2
  have e : ∑ i, (if v.1 ∈ X i then q i else 0) + ∑ i, (if v.1 ∈ X i then 0 else q i) = 1 := by
    rw [← sum_add_distrib, ← hq1]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  have e' : (∑ i, q i • fun u : ↥(Y : Set V) => if u.1 ∈ Y \ X i then x u / a else 0) v =
      (∑ i, if v.1 ∈ X i then 0 else q i) * (x v / a) := by
    rw [Finset.sum_apply, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : v.1 ∈ X i <;> simp [hi]
  rw [e', div_div_eq_mul_div, mul_comm (x v), mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [hq v hv]) (div_nonneg (h0 v) ha.le)

/-- **Small losses for every weighting are enough.** Suppose that for every weighting `0 ≤ w ≤ 1` of
total at least `B` on `U`, some `X ⊆ U` carries at most an `η`-fraction of `w` and leaves `G[U \ X]`
`(δ, a)`-clique-tight. Then `U` becomes `(δ, a / (1 - 3 η))`-clique-tight after deleting at most `B`
vertices. -/
theorem exists_deletion_of_weighted {G : SimpleGraph V} {δ a η : ℚ} (ha : 0 < a) (hη : 0 < η)
    (hη1 : 3 * η < 1) {B : ℝ} (hB : 0 < B) (U : Finset V)
    (h : ∀ w : V → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → B ≤ ∑ v ∈ U, w v →
      ∃ X ⊆ U, ∑ v ∈ X, w v ≤ η * ∑ v ∈ U, w v ∧
        ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧
      ApproxCliqueTight δ (a / (1 - 3 * η)) (G.induce ((U \ X : Finset V) : Set V)) := by
  rcases lt_or_ge (U.card : ℝ) B with hU | hU
  · exact ⟨U, subset_rfl, hU.le, by rw [Finset.sdiff_self]; exact .induce_empty⟩
  let T := U.powerset.filter fun X =>
    ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V))
  have hT : ∀ X : T, X.1 ⊆ U ∧ ApproxCliqueTight δ a (G.induce ((U \ X.1 : Finset V) : Set V)) :=
    fun X => by
      obtain ⟨h1, h2⟩ := mem_filter.1 X.2
      exact ⟨mem_powerset.1 h1, h2⟩
  obtain ⟨q, hq0, hq1, hq⟩ := exists_mixed_strategy (α := U) (ι := T)
    (fun X v => if v.1 ∈ X.1 then 1 else 0) hB (η := (η : ℝ)) (by exact_mod_cast hη)
    (by simpa using hU) (fun X v => by split_ifs <;> norm_num)
    (fun X v => by split_ifs <;> norm_num)
    fun w hw0 hw1 hwB => by
      let w' : V → ℝ := fun v => if hv : v ∈ U then w ⟨v, hv⟩ else 0
      have e : ∑ v ∈ U, w' v = ∑ v, w v := by
        rw [← sum_coe_sort U]
        exact sum_congr rfl fun v _ => dif_pos v.2
      obtain ⟨X, hXU, hX, hXt⟩ := h w' (fun v => by
          by_cases hv : v ∈ U <;> simp [w', hv, hw0]) (fun v => by
          by_cases hv : v ∈ U <;> simp [w', hv, hw1]) (e ▸ hwB)
      refine ⟨⟨X, mem_filter.2 ⟨mem_powerset.2 hXU, hXt⟩⟩, ?_⟩
      rw [← e]
      refine le_trans (le_of_eq ?_) hX
      have e2 : ∑ v ∈ X, w' v = ∑ v ∈ U, if v ∈ X then w' v else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hXU]
      rw [e2, ← sum_coe_sort U]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 ∈ X <;> simp [w', hv]
  let bad : Finset V := (univ.filter fun v : U => 3 * (η : ℝ) <
    ∑ X : T, (q X : ℝ) * if v.1 ∈ X.1 then 1 else 0).map (Function.Embedding.subtype _)
  refine ⟨bad, fun v hv => ?_, by rw [card_map]; exact hq, ?_⟩
  · obtain ⟨v, -, rfl⟩ := mem_map.1 hv
    exact v.2
  refine .of_random_deletion ha hη1 (fun X : T => X.1) q hq0 hq1 (fun v hv => ?_) fun X => ?_
  · obtain ⟨hvU, hv⟩ := mem_sdiff.1 hv
    have := not_lt.1 fun hc => hv (mem_map.2 ⟨⟨v, hvU⟩, mem_filter.2 ⟨mem_univ _, hc⟩, rfl⟩)
    have e : ((∑ X : T, if v ∈ X.1 then q X else 0 : ℚ) : ℝ) =
        ∑ X : T, (q X : ℝ) * if v ∈ X.1 then 1 else 0 := by
      push_cast
      exact sum_congr rfl fun X _ => by split_ifs <;> simp
    have h3 : ((∑ X : T, if v ∈ X.1 then q X else 0 : ℚ) : ℝ) ≤ ((3 * η : ℚ) : ℝ) := by
      rw [e]
      push_cast
      exact this
    exact_mod_cast h3
  · intro x h0 h1 h2
    have hs : (U \ bad) \ X.1 ⊆ U \ X.1 := sdiff_subset_sdiff sdiff_subset subset_rfl
    rcases le_or_gt 0 δ with hδ | hδ
    · exact (hT X).2.of_embedding (induceHomOfLE G (by exact_mod_cast hs)) hδ x h0 h1 h2
    · rcases ((U \ bad) \ X.1).eq_empty_or_nonempty with he | ⟨v, hv⟩
      · have := ApproxCliqueTight.induce_empty (G := G) (δ := δ) (a := a)
        rw [← he] at this
        exact this x h0 h1 h2
      · exact absurd ((h0 ⟨v, hv⟩).trans (h1 ⟨v, hv⟩)) (not_le.2 hδ)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **A weaker deletion hypothesis.** Let `ε_K / √K → 0`, `a_K → 1` and `η_K → 0`, with `ε_K` and
`η_K` positive. Suppose that, for infinitely many `K`, the live sites of every final leaf have the
following property: for every weighting `0 ≤ w ≤ 1` of total at least `ε_K m`, some set `X` of live
sites carries at most `η_K` of the weight, and the graph without `X` is `(b (2 - b), a_K)`-tight,
`b = 1/K`. Then `limsup ℓ(N)/√N ≤ 1/√2`. The set `X` depends on `w` and may have far more than
`ε_K m` sites. The hypothesis is open. -/
theorem limsup_le_of_deletion_weighted {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ P.live, w v →
        ∃ X ⊆ P.live, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ P.live, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((P.live \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hη1 : ∀ᶠ K in atTop, 3 * η K < 1 := by
    filter_upwards [hηlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))] with K hK
    have : (3 : ℝ) * η K < 1 := by linarith
    exact_mod_cast this
  let a' : ℕ → ℚ := fun K => if 3 * η K < 1 then a K / (1 - 3 * η K) else a K
  have ha' : ∀ K, 0 < a' K := fun K => by
    simp only [a']
    split_ifs with hK
    · exact div_pos (ha K) (by linarith)
    · exact ha K
  have halim' : Tendsto (fun K => (a' K : ℝ)) atTop (𝓝 1) := by
    have h1 := halim.div ((hηlim.const_mul 3).const_sub 1) (by norm_num)
    rw [mul_zero, sub_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [hη1] with K hK
    simp only [a', if_pos hK, Pi.div_apply]
    push_cast
    rfl
  refine limsup_le_of_deletion_approx (fun K => (hε K).le) ha' hlim halim'
    ((h.and_eventually hη1).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  filter_upwards [hK A hA, eventually_gt_atTop 0] with M hM hM0 C hC hcard P hP
  have hm : 0 < m M := Real.sqrt_pos.mpr (by exact_mod_cast hM0)
  simp only [a', if_pos hK1]
  exact exists_deletion_of_weighted (ha K) (hη K) hK1 (mul_pos (hε K) hm) P.live
    (hM C hC hcard P hP)

end ErdosSwarm.Erdos530Marginal
