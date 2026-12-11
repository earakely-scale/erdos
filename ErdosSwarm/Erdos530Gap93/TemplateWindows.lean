import ErdosSwarm.Erdos530Gap93.DeletionWords
import ErdosSwarm.Erdos530Gap93.FixedSize

/-!
# Joint survivor counts on a template and its complement (Erdős #530)

Fix a template `T ⊆ [1,M] = host M` with `|T| = s`. The `M`-window with offset `b` is the set of
sites `b + 1, …, b + M` of the single infinite deletion mask (`infiniteDeletionLaw p`, where
`true` marks a deletion). The translate of `T` in it is `b + T`, and the remaining `M - s`
sites are `b + ([1,M] \ T)`. `jointEvent M T u v b` says that exactly `u` sites of `b + T` and
exactly `v` sites of `b + ([1,M] \ T)` survive.

* `prob_jointEvent`: for every deletion parameter `p` (including `p = 0` and `p = 1`) and every
  offset `b`, the event has probability
  `r = C(s,u) C(M-s,v) (1-p)^(u+v) p^((s-u)+(M-s-v))`.
  For infeasible counts (`u > s` or `v > M - s`) a binomial coefficient vanishes, so `r = 0`.
* `prob_no_jointEvent`: the event fails in each of the `J` aligned disjoint windows with offsets
  `a, a + M, …, a + (J-1)M` with probability `(1 - r)^J` (equal to `1` for `J = 0`).

The offset is removed by `measurePreserving_infiniteDeletionLaw_comp`. At offset `0` the event
depends only on the prefix survivors, which form a set in the family of `(u+v)`-subsets of
`[1,M]` meeting `T` in `u` points. The family has `C(s,u) C(M-s,v)` members, so the equal-mass
identity `FixedSize.prob_survivors_mem` gives `r`. For the `J` windows, the aligned blocks of
the translated mask are independent with the word law (`measurePreserving_deletionBlock`), and
the event in window `j` is a condition on block `j` alone.
-/

namespace ErdosSwarm.Erdos530Gap93.TemplateWindows

open Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

noncomputable section

/-- The number of sites `b + t`, `t ∈ T`, that survive (deletion bit `false`). -/
def shiftCount (T : Finset ℕ) (b : ℕ) (ω : ℕ → Bool) : ℕ :=
  (T.filter fun t => ω (b + t) = false).card

/-- In the window `b + [1,M]`, exactly `u` sites of `b + T` and exactly `v` sites of
`b + ([1,M] \ T)` survive. -/
def jointEvent (M : ℕ) (T : Finset ℕ) (u v b : ℕ) : Set (ℕ → Bool) :=
  {ω | shiftCount T b ω = u ∧ shiftCount (host M \ T) b ω = v}

/-- The subsets of `[1,M]` that meet `T` in `u` points and its complement in `v` points. -/
def jointFamily (M : ℕ) (T : Finset ℕ) (u v : ℕ) : Finset (Finset ℕ) :=
  (host M).powerset.filter fun S => (S ∩ T).card = u ∧ (S \ T).card = v

/-- `shiftCount` counts the surviving sites of the translated set `b + T`. -/
theorem shiftCount_eq_card_image (T : Finset ℕ) (b : ℕ) (ω : ℕ → Bool) :
    shiftCount T b ω = ((T.image (b + ·)).filter fun x => ω x = false).card := by
  rw [shiftCount, filter_image, card_image_of_injective _ (add_right_injective b)]

theorem card_host (M : ℕ) : (host M).card = M := by
  simp [host, Nat.card_Icc]

/-- The event only reads the window sites. -/
theorem mem_jointEvent_congr {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v : ℕ) {b b' : ℕ}
    {ω ω' : ℕ → Bool} (h : ∀ t ∈ host M, ω (b + t) = ω' (b' + t)) :
    ω ∈ jointEvent M T u v b ↔ ω' ∈ jointEvent M T u v b' := by
  have h1 : shiftCount T b ω = shiftCount T b' ω' := by
    unfold shiftCount
    rw [filter_congr fun t ht => by rw [h t (hT ht)]]
  have h2 : shiftCount (host M \ T) b ω = shiftCount (host M \ T) b' ω' := by
    unfold shiftCount
    rw [filter_congr fun t ht => by rw [h t (mem_sdiff.mp ht).1]]
  simp only [jointEvent, Set.mem_ofPred_eq, h1, h2]

theorem jointFamily_subset {M : ℕ} (T : Finset ℕ) (u v : ℕ) :
    jointFamily M T u v ⊆ (host M).powersetCard (u + v) := by
  intro S hS
  obtain ⟨hS, hu, hv⟩ := mem_filter.mp hS
  rw [mem_powersetCard, ← hu, ← hv, card_inter_add_card_sdiff]
  exact ⟨mem_powerset.mp hS, rfl⟩

/-- The family has `C(s,u) C(M-s,v)` members. -/
theorem card_jointFamily {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v : ℕ) :
    (jointFamily M T u v).card = T.card.choose u * (M - T.card).choose v := by
  rw [show T.card.choose u * (M - T.card).choose v =
      (T.powersetCard u ×ˢ (host M \ T).powersetCard v).card by
    rw [card_product, card_powersetCard, card_powersetCard, card_sdiff_of_subset hT, card_host]]
  refine card_nbij' (fun S => (S ∩ T, S \ T)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hS, hu, hv⟩ := mem_filter.mp hS
    have hS := mem_powerset.mp hS
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_right, hu⟩, ⟨sdiff_subset_sdiff hS le_rfl, hv⟩⟩
  · rintro ⟨A, B⟩ hAB
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hAB
    obtain ⟨⟨hA, hu⟩, ⟨hB, hv⟩⟩ := hAB
    have hiA : (A ∪ B) ∩ T = A := by
      ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_inter, mem_sdiff] at *
      tauto
    have hdB : (A ∪ B) \ T = B := by
      ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_sdiff] at *
      tauto
    simp only [mem_coe, jointFamily, mem_filter, mem_powerset]
    refine ⟨union_subset (hA.trans hT) (hB.trans sdiff_subset), ?_, ?_⟩
    · rw [hiA, hu]
    · rw [hdB, hv]
  · intro S _
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  · rintro ⟨A, B⟩ hAB
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at hAB
    obtain ⟨⟨hA, -⟩, ⟨hB, -⟩⟩ := hAB
    simp only [Prod.mk.injEq]
    constructor
    · ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_inter, mem_sdiff] at *
      tauto
    · ext x
      have := @hA x
      have := @hB x
      simp only [mem_union, mem_sdiff] at *
      tauto

/-- At offset `0` the event is a condition on the prefix survivors. -/
theorem mem_jointEvent_zero_iff {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v : ℕ)
    (ω : ℕ → Bool) :
    ω ∈ jointEvent M T u v 0 ↔ prefixSurvivors M ω ∈ jointFamily M T u v := by
  have e1 : prefixSurvivors M ω ∩ T = T.filter fun t => ω (0 + t) = false := by
    ext t
    simp only [prefixSurvivors_eq_filter, mem_inter, mem_filter, zero_add]
    constructor
    · rintro ⟨⟨-, h⟩, ht⟩
      exact ⟨ht, h⟩
    · rintro ⟨ht, h⟩
      exact ⟨⟨hT ht, h⟩, ht⟩
  have e2 : prefixSurvivors M ω \ T = (host M \ T).filter fun t => ω (0 + t) = false := by
    ext t
    simp only [prefixSurvivors_eq_filter, mem_sdiff, mem_filter, zero_add]
    tauto
  have hsub : prefixSurvivors M ω ⊆ host M := by
    rw [prefixSurvivors_eq_filter]
    exact filter_subset _ _
  simp only [jointEvent, Set.mem_ofPred_eq, jointFamily, mem_filter, mem_powerset, e1, e2,
    shiftCount, hsub, true_and]

theorem jointEvent_zero_eq {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v : ℕ) :
    jointEvent M T u v 0 =
      (fun ω : ℕ → Bool => (host M).restrict ω) ⁻¹' {x | survivors M x ∈ jointFamily M T u v} := by
  ext ω
  exact mem_jointEvent_zero_iff hT u v ω

/-- Reading the mask from offset `b` turns the event at offset `b` into the event at `0`. -/
theorem jointEvent_eq_preimage {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v b : ℕ) :
    jointEvent M T u v b = (fun ω : ℕ → Bool => ω ∘ (b + ·)) ⁻¹' jointEvent M T u v 0 := by
  ext ω
  exact mem_jointEvent_congr hT u v fun t _ => by simp

theorem measurableSet_jointEvent {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M) (u v b : ℕ) :
    MeasurableSet (jointEvent M T u v b) := by
  rw [jointEvent_eq_preimage hT, jointEvent_zero_eq hT]
  exact (Finset.measurable_restrict _ (Set.toFinite _).measurableSet).preimage
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (b + i))

theorem prob_jointEvent_zero (p : unitInterval) {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M)
    (u v : ℕ) :
    (infiniteDeletionLaw p).real (jointEvent M T u v 0) =
      (jointFamily M T u v).card * ((1 - (p : ℝ)) ^ (u + v) * (p : ℝ) ^ (M - (u + v))) := by
  rw [jointEvent_zero_eq hT, ← map_measureReal_apply (Finset.measurable_restrict _)
    (Set.toFinite _).measurableSet, infiniteDeletionLaw_map_restrict]
  exact FixedSize.prob_survivors_mem p (jointFamily_subset T u v)

/-- **Joint survivor counts.** For a template `T ⊆ [1,M]`, any deletion parameter `p` and any
offset `b`, exactly `u` survivors on `b + T` and exactly `v` on `b + ([1,M] \ T)` has
probability `C(s,u) C(M-s,v) (1-p)^(u+v) p^((s-u)+(M-s-v))`, where `s = |T|`. -/
theorem prob_jointEvent (p : unitInterval) {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M)
    (u v b : ℕ) :
    (infiniteDeletionLaw p).real (jointEvent M T u v b) =
      (T.card.choose u : ℝ) * ((M - T.card).choose v : ℝ) *
        ((1 - (p : ℝ)) ^ (u + v) * (p : ℝ) ^ ((T.card - u) + (M - T.card - v))) := by
  rw [jointEvent_eq_preimage hT,
    (measurePreserving_infiniteDeletionLaw_comp p (add_right_injective b)).measureReal_preimage
      (measurableSet_jointEvent hT u v 0).nullMeasurableSet,
    prob_jointEvent_zero p hT, card_jointFamily hT]
  have hs : T.card ≤ M := (card_le_card hT).trans (card_host M).le
  by_cases hu : u ≤ T.card
  · by_cases hv : v ≤ M - T.card
    · have : M - (u + v) = (T.card - u) + (M - T.card - v) := by omega
      rw [this]
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : M - T.card < v)]
      simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : T.card < u)]
    simp

/-- **Disjoint block trials.** For the `J` aligned disjoint windows with offsets
`a, a + M, …, a + (J-1)M`, the joint event fails in every one of them with probability
`(1 - r)^J`, where `r = C(s,u) C(M-s,v) (1-p)^(u+v) p^((s-u)+(M-s-v))` is its probability in
one window. -/
theorem prob_no_jointEvent (p : unitInterval) {M : ℕ} {T : Finset ℕ} (hT : T ⊆ host M)
    (u v a J : ℕ) :
    (infiniteDeletionLaw p).real {ω | ∀ j < J, ω ∉ jointEvent M T u v (a + j * M)} =
      (1 - (T.card.choose u : ℝ) * ((M - T.card).choose v : ℝ) *
        ((1 - (p : ℝ)) ^ (u + v) * (p : ℝ) ^ ((T.card - u) + (M - T.card - v)))) ^ J := by
  set μw := Measure.infinitePi fun _ : Fin M => bernoulliMeasure true false p with hμw
  have hφ : MeasurePreserving (fun ω : ℕ → Bool => deletionBlock M (ω ∘ (a + ·)))
      (infiniteDeletionLaw p) (Measure.infinitePi fun _ : ℕ => μw) :=
    (measurePreserving_deletionBlock p M).comp
      (measurePreserving_infiniteDeletionLaw_comp p (add_right_injective a))
  let extend : (Fin M → Bool) → ℕ → Bool := fun w n => if h : n - 1 < M then w ⟨n - 1, h⟩ else false
  let E : Set (Fin M → Bool) := {w | extend w ∈ jointEvent M T u v 0}
  have hE : MeasurableSet E := (Set.toFinite E).measurableSet
  have hmem (ω : ℕ → Bool) (j : ℕ) :
      ω ∈ jointEvent M T u v (a + j * M) ↔ deletionBlock M (ω ∘ (a + ·)) j ∈ E := by
    refine mem_jointEvent_congr hT u v fun t ht => ?_
    have ht1 : 1 ≤ t ∧ t ≤ M := by simpa [host] using ht
    have hlt : t - 1 < M := by omega
    simp only [extend, zero_add, dif_pos hlt, deletionBlock, Function.comp_apply]
    congr 1
    omega
  have hr : μw.real E = (infiniteDeletionLaw p).real (jointEvent M T u v a) := by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ => μw) 0).measureReal_preimage
      hE.nullMeasurableSet, ← hφ.measureReal_preimage (measurable_pi_apply 0 hE).nullMeasurableSet]
    congr 1
    ext ω
    simpa using (hmem ω 0).symm
  have hset : {ω | ∀ j < J, ω ∉ jointEvent M T u v (a + j * M)} =
      (fun ω : ℕ → Bool => deletionBlock M (ω ∘ (a + ·))) ⁻¹'
        Set.pi (↑(range J)) fun _ => Eᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, mem_coe, mem_range,
      Set.mem_compl_iff, hmem]
  have hpi : MeasurableSet (Set.pi (↑(range J) : Set ℕ) fun _ => Eᶜ) :=
    MeasurableSet.pi (range J).countable_toSet fun _ _ => hE.compl
  have : IsProbabilityMeasure μw := by
    rw [hμw]
    infer_instance
  rw [hset, hφ.measureReal_preimage hpi.nullMeasurableSet, measureReal_def,
    Measure.infinitePi_pi (μ := fun _ : ℕ => μw) (fun _ _ => hE.compl), prod_const, card_range, ENNReal.toReal_pow,
    ← measureReal_def, probReal_compl_eq_one_sub hE, hr, prob_jointEvent p hT]

end

end ErdosSwarm.Erdos530Gap93.TemplateWindows
