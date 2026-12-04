import ErdosSwarm.Erdos530Gap.GraphMoment
import ErdosSwarm.Erdos530Gap.Data

/-!
# The tail of the independence number of the retained graph (brief B1)

`Erdos530Gap78/PLAN.md`, brief B1 (`Plan.lean`, `indep_tail`): for `U ⊆ Ω`, deletion
probability `p` and retention `q = 1 − p`,

  `P[α(G[U ∖ D]) ≥ t] ≤ y^(−t) (A²/B)^α(G[U]) (B/A)^|U|`,
  `A = 1 − q + q y`, `B = (1 − q)² + (1 − (1 − q)²) y`.

The law of `U ∖ D` under `deletionLaw Ω p` is the retention law on subsets of `U`
(`prob_retained_eq`: `P[U ∖ D = S] = q^|S| p^(|U|−|S|)` for `S ⊆ U`). So `E[y^α(G[U ∖ D])]`
is the finite Bernoulli sum bounded by the accepted graph exponential moment
(`Erdos530Gap.graph_exponential_moment`, `upper-threshold/NOTES.md` §5 Lemma 2), applied to
`G[U]`; Markov's inequality on `y^α` gives the tail.

Lean-checked and unconditional; a supporting lemma of the 77/78 plan.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap

noncomputable section

theorem mem_deleted_iff {Ω : Finset ℕ} (ω : Mask Ω) (i : Ω) :
    i.val ∈ deleted Ω ω ↔ ω i = true := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := mem_map.mp hi
    obtain rfl : j = i := Subtype.ext he
    exact (mem_filter.mp hj).2
  · intro hi
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_attach _ _, hi⟩, rfl⟩

theorem deleted_subset {Ω : Finset ℕ} (ω : Mask Ω) : deleted Ω ω ⊆ Ω := by
  intro x hx
  obtain ⟨v, _, rfl⟩ := mem_map.mp hx
  exact v.prop

/-- The box of masks with `U ∖ D = S`. -/
def retainedBox (U S : Finset ℕ) (Ω : Finset ℕ) (i : Ω) : Set Bool :=
  if i.val ∈ S then {false} else if i.val ∈ U then {true} else Set.univ

theorem retained_eq_iff {Ω U S : Finset ℕ} (hU : U ⊆ Ω) (hS : S ⊆ U) (ω : Mask Ω) :
    U \ deleted Ω ω = S ↔ ω ∈ Set.univ.pi (retainedBox U S Ω) := by
  simp only [Set.mem_univ_pi, retainedBox]
  constructor
  · rintro h i
    split_ifs with h1 h2
    · rw [← h] at h1
      have := (mem_sdiff.mp h1).2
      rw [mem_deleted_iff] at this
      simpa using this
    · have : i.val ∉ U \ deleted Ω ω := h ▸ h1
      have h3 : i.val ∈ deleted Ω ω := by
        by_contra h4
        exact this (mem_sdiff.mpr ⟨h2, h4⟩)
      simpa using (mem_deleted_iff ω i).mp h3
    · trivial
  · intro h
    ext x
    constructor
    · intro hx
      obtain ⟨hxU, hxD⟩ := mem_sdiff.mp hx
      have hi := h ⟨x, hU hxU⟩
      by_contra hxS
      simp only [hxS, hxU, if_false, if_true, Set.mem_singleton_iff] at hi
      exact hxD ((mem_deleted_iff ω ⟨x, hU hxU⟩).mpr hi)
    · intro hx
      have hi := h ⟨x, hU (hS hx)⟩
      simp only [hx, if_true, Set.mem_singleton_iff] at hi
      refine mem_sdiff.mpr ⟨hS hx, fun hd => ?_⟩
      have := (mem_deleted_iff ω ⟨x, hU (hS hx)⟩).mp hd
      simp_all

/-- `P[U ∖ D = S] = q^|S| p^(|U| − |S|)` for `S ⊆ U ⊆ Ω`. -/
theorem prob_retained_eq {Ω U S : Finset ℕ} (hU : U ⊆ Ω) (hS : S ⊆ U) (p : unitInterval) :
    (deletionLaw Ω p).real {ω | U \ deleted Ω ω = S} =
      (1 - (p : ℝ)) ^ S.card * (p : ℝ) ^ (U.card - S.card) := by
  classical
  have hev : {ω : Mask Ω | U \ deleted Ω ω = S} = Set.univ.pi (retainedBox U S Ω) := by
    ext ω
    exact retained_eq_iff hU hS ω
  rw [hev, measureReal_def, deletionLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac (i : Ω) : ((bernoulliMeasure true false p) (retainedBox U S Ω i)).toReal =
      (if i.val ∈ S then 1 - (p : ℝ) else 1) * (if i.val ∈ U \ S then (p : ℝ) else 1) := by
    rw [← measureReal_def, bernoulliMeasure_real_apply p (by measurability)]
    unfold retainedBox
    by_cases h1 : i.val ∈ S
    · have : i.val ∉ U \ S := fun h => (mem_sdiff.mp h).2 h1
      simp [h1, this, unitInterval.coe_symm_eq]
    · by_cases h2 : i.val ∈ U
      · have : i.val ∈ U \ S := mem_sdiff.mpr ⟨h2, h1⟩
        simp [h1, h2, this]
      · have : i.val ∉ U \ S := fun h => h2 (mem_sdiff.mp h).1
        simp [h1, h2, this]
  simp_rw [hfac]
  rw [prod_mul_distrib,
    prod_coe_sort Ω (fun x => if x ∈ S then 1 - (p : ℝ) else 1),
    prod_coe_sort Ω (fun x => if x ∈ U \ S then (p : ℝ) else 1),
    prod_ite_mem, prod_ite_mem, prod_const, prod_const,
    inter_eq_right.mpr (hS.trans hU), inter_eq_right.mpr (sdiff_subset.trans hU),
    card_sdiff_of_subset hS]

/-- An embedding of graphs does not decrease the independence number. -/
theorem indepNum_le_of_embedding {α β : Type*} [Finite β] {G : SimpleGraph α}
    {H : SimpleGraph β} (f : G ↪g H) : G.indepNum ≤ H.indepNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hind : H.IsIndepSet (s.map f.toEmbedding) := by
    intro a ha b hb hab
    simp only [coe_map, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hne : a' ≠ b' := fun h => hab (by rw [h])
    have := hs.isIndepSet ha' hb' hne
    simpa [f.map_adj_iff] using this
  have := hind.card_le_indepNum
  rwa [card_map, hs.card_eq] at this

/-- `G[S]` embeds in `G[U][S]` for `S ⊆ U`. -/
def induceEmb (G : SimpleGraph ℕ) {U S : Finset ℕ} (hS : S ⊆ U) :
    G.induce (S : Set ℕ) ↪g (G.induce (U : Set ℕ)).induce
      ((S.subtype (· ∈ (U : Set ℕ)) : Finset (U : Set ℕ)) : Set (U : Set ℕ)) where
  toFun x := ⟨⟨x.1, hS x.2⟩, by simp⟩
  inj' a b h := by
    apply Subtype.ext
    have := congrArg (fun z => z.1.1) h
    simpa using this
  map_rel_iff' := Iff.rfl

theorem indepNum_induce_le (G : SimpleGraph ℕ) {U S : Finset ℕ} (hS : S ⊆ U) :
    (G.induce (S : Set ℕ)).indepNum ≤ ((G.induce (U : Set ℕ)).induce
      ((S.subtype (· ∈ (U : Set ℕ)) : Finset (U : Set ℕ)) : Set (U : Set ℕ))).indepNum :=
  indepNum_le_of_embedding (induceEmb G hS)

/-- **Brief B1** (`Plan.lean`, `indep_tail`): Markov's inequality on `y ^ α(G[U ∖ D])` with
the graph exponential moment of `G[U]`. -/
theorem indep_tail {Ω U : Finset ℕ} (hU : U ⊆ Ω) (G : SimpleGraph ℕ) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {y : ℝ} (hy : 1 < y) (t : ℝ) :
    let q := 1 - (p : ℝ)
    let A := 1 - q + q * y
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * y
    (deletionLaw Ω p).real
        {ω | t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      y ^ (-t) * (A ^ 2 / B) ^ (G.induce (U : Set ℕ)).indepNum * (B / A) ^ U.card := by
  classical
  intro q A B
  set μ := deletionLaw Ω p
  set H := G.induce (U : Set ℕ)
  have hq0 : 0 < q := by simp only [q]; linarith
  have hq1 : q < 1 := by simp only [q]; linarith
  have hy0 : 0 < y := by linarith
  have h1q : 1 - q = (p : ℝ) := by simp only [q]; ring
  let F := U.powerset.filter (fun S : Finset ℕ => t ≤ ((G.induce (S : Set ℕ)).indepNum : ℝ))
  let w : Finset ℕ → ℝ := fun S => q ^ S.card * (p : ℝ) ^ (U.card - S.card)
  -- union bound over the value of `U ∖ D`
  have hcover : {ω : Mask Ω | t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
      ⊆ ⋃ S ∈ F, {ω | U \ deleted Ω ω = S} := by
    intro ω hω
    simp only [Set.mem_iUnion]
    exact ⟨U \ deleted Ω ω, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hω⟩, rfl⟩
  have step1 : μ.real {ω | t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
      ≤ ∑ S ∈ F, w S := by
    calc _ ≤ μ.real (⋃ S ∈ F, {ω | U \ deleted Ω ω = S}) :=
          measureReal_mono hcover (measure_ne_top μ _)
      _ ≤ ∑ S ∈ F, μ.real {ω | U \ deleted Ω ω = S} := measureReal_biUnion_finset_le _ _
      _ = ∑ S ∈ F, w S := by
          refine sum_congr rfl fun S hS => ?_
          exact prob_retained_eq hU (mem_powerset.mp (mem_filter.mp hS).1) p
  -- Markov
  have hw0 : ∀ S, 0 ≤ w S := fun S => by positivity
  have step2 : ∑ S ∈ F, w S ≤
      y ^ (-t) * ∑ S ∈ U.powerset, w S * y ^ (G.induce (S : Set ℕ)).indepNum := by
    rw [mul_sum]
    calc ∑ S ∈ F, w S ≤ ∑ S ∈ F, y ^ (-t) * (w S * y ^ (G.induce (S : Set ℕ)).indepNum) := by
          refine sum_le_sum fun S hS => ?_
          have ht := (mem_filter.mp hS).2
          have h1 : 1 ≤ y ^ (-t) * y ^ (G.induce (S : Set ℕ)).indepNum := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hy0]
            exact Real.one_le_rpow hy.le (by linarith)
          calc w S = w S * 1 := (mul_one _).symm
            _ ≤ w S * (y ^ (-t) * y ^ (G.induce (S : Set ℕ)).indepNum) :=
                mul_le_mul_of_nonneg_left h1 (hw0 S)
            _ = _ := by ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ => by positivity
  -- reindex onto subsets of the vertex type of `G[U]`
  have hcardV : Fintype.card (U : Set ℕ) = U.card := by simp
  have step3 : ∑ S ∈ U.powerset, w S * y ^ (G.induce (S : Set ℕ)).indepNum ≤
      ∑ S' : Finset (U : Set ℕ), q ^ S'.card * (1 - q) ^ (Fintype.card (U : Set ℕ) - S'.card) *
        y ^ (H.induce (S' : Set (U : Set ℕ))).indepNum := by
    have hre : ∑ S' : Finset (U : Set ℕ), q ^ S'.card * (1 - q) ^ (Fintype.card (U : Set ℕ) - S'.card) *
        y ^ (H.induce (S' : Set (U : Set ℕ))).indepNum =
        ∑ S ∈ U.powerset, q ^ (S.subtype (· ∈ (U : Set ℕ))).card *
          (1 - q) ^ (Fintype.card (U : Set ℕ) - (S.subtype (· ∈ (U : Set ℕ))).card) *
          y ^ (H.induce ((S.subtype (· ∈ (U : Set ℕ)) : Finset (U : Set ℕ)) :
            Set (U : Set ℕ))).indepNum := by
      symm
      refine sum_nbij' (fun S => S.subtype (· ∈ (U : Set ℕ)))
        (fun S' => S'.map (Function.Embedding.subtype _)) ?_ ?_ ?_ ?_ ?_
      · intro S _; exact mem_univ _
      · intro S' _
        simp only [mem_powerset]
        intro x hx
        obtain ⟨z, _, rfl⟩ := mem_map.mp hx
        exact z.2
      · intro S hS
        simp only [mem_powerset] at hS
        exact subtype_map_of_mem (fun x hx => by simpa using hS hx)
      · intro S' _
        ext z
        simp
      · intro S _; rfl
    rw [hre]
    refine sum_le_sum fun S hS => ?_
    have hSU := mem_powerset.mp hS
    have hc : (S.subtype (· ∈ (U : Set ℕ))).card = S.card := by
      rw [card_subtype, filter_true_of_mem (fun x hx => by simpa using hSU hx)]
    rw [hc, hcardV, h1q]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le (indepNum_induce_le G hSU))
      (hw0 S)
  have step4 := graph_exponential_moment H hq0 hq1 hy
  simp only at step4
  rw [hcardV] at step4
  have hyt : 0 ≤ y ^ (-t) := Real.rpow_nonneg hy0.le _
  calc _ ≤ ∑ S ∈ F, w S := step1
    _ ≤ _ := step2
    _ ≤ y ^ (-t) * ((A ^ 2 / B) ^ H.indepNum * (B / A) ^ U.card) :=
        mul_le_mul_of_nonneg_left (step3.trans (by rw [hcardV]; exact step4)) hyt
    _ = _ := by ring

end

end ErdosSwarm.Erdos530Gap78
