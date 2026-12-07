import ErdosSwarm.Erdos530Gap.Data
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fingerprints for the one-step Sidon covering in Erdős #530

A triple representing an outside point excludes it from the extension as soon as
all points in the triple have been sampled. The Sidon property bounds the number
of supports through any seed point, giving a large disjoint family for each
nonexceptional point. We sample from the seed with the finite Bernoulli product
measure of `Data.lean`.

The packing and sampling argument is due to Phal and Gemini, Lemma 4.4 of
[`erdos_530.tex`](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
The parameters here are those of §5 of
`experiments/erdos530/upper-large-deficit/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset MeasureTheory ProbabilityTheory

noncomputable section

private def triples (S : Finset ℕ) (x : ℕ) :=
  (S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 = x + t.2.2

private def support (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

private def supports (S : Finset ℕ) (x : ℕ) := (triples S x).image support

private lemma mem_supports {S e : Finset ℕ} {x : ℕ} :
    e ∈ supports S x ↔ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b = x + c ∧ e = {a, b, c} := by
  constructor
  · rintro he
    obtain ⟨⟨a, b, c⟩, ht, rfl⟩ := mem_image.mp he
    obtain ⟨hm, hsum⟩ := mem_filter.mp ht
    obtain ⟨ha, hb, hc⟩ := by simpa only [mem_product] using hm
    exact ⟨a, ha, b, hb, c, hc, hsum, rfl⟩
  · rintro ⟨a, ha, b, hb, c, hc, hsum, rfl⟩
    exact mem_image.mpr ⟨(a, b, c), mem_filter.mpr ⟨by simp [ha, hb, hc], hsum⟩, rfl⟩

private lemma support_properties {S e : Finset ℕ} {x : ℕ} (he : e ∈ supports S x) :
    e.Nonempty ∧ e ⊆ S ∧ e.card ≤ 3 := by
  obtain ⟨a, ha, b, hb, c, hc, _, rfl⟩ := mem_supports.mp he
  exact ⟨insert_nonempty _ _, insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc)),
    card_le_three⟩

/-- Each support accounts for at most its cardinality cubed many ordered triples. -/
private lemma tripleCount_le {S : Finset ℕ} {x : ℕ} :
    tripleCount S x ≤ 27 * (supports S x).card := by
  let F := supports S x
  have cover : triples S x ⊆ F.biUnion fun e => e ×ˢ e ×ˢ e := by
    intro t ht
    exact mem_biUnion.mpr ⟨support t, mem_image_of_mem _ ht, by simp [support]⟩
  calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ e ∈ F, (e ×ˢ e ×ˢ e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ F, 3 * (3 * 3) := by
      apply sum_le_sum
      intro e he
      have hc := (support_properties he).2.2
      simp only [card_product]
      exact Nat.mul_le_mul hc (Nat.mul_le_mul hc hc)
    _ = _ := by simp [F, mul_comm]

private lemma excludes_extension {M x : ℕ} {S e T : Finset ℕ}
    (hx : x ∉ S) (he : e ∈ supports S x) (hT : e ⊆ T) : x ∉ extension M T := by
  obtain ⟨a, ha, b, hb, c, hc, hsum, rfl⟩ := mem_supports.mp he
  intro hxT
  have hsid : IsSidon ((insert x T : Finset ℕ) : Set ℕ) := (mem_filter.mp hxT).2
  rcases hsid a (mem_insert_of_mem (hT (by simp))) x (mem_insert_self x T)
    b (mem_insert_of_mem (hT (by simp))) c (mem_insert_of_mem (hT (by simp))) hsum with h | h
  · exact hx (h.1 ▸ ha)
  · exact hx (h.2 ▸ hb)

/-- A negative occurrence of `u` fixes an unordered sum. A positive occurrence
fixes a nonzero signed difference, and thus fixes an ordered pair. -/
private lemma supports_through_le_two {S : Finset ℕ} {x u : ℕ}
    (hsid : IsSidon (S : Set ℕ)) (hx : x ∉ S) (hu : u ∈ S) :
    ((supports S x).filter fun e => u ∈ e).card ≤ 2 := by
  classical
  let F := supports S x
  let negative := F.filter fun e => ∃ a ∈ S, ∃ b ∈ S, a + b = x + u ∧ e = {a, b, u}
  let positive := F.filter fun e => ∃ b ∈ S, ∃ c ∈ S, u + b = x + c ∧ e = {u, b, c}
  have cover : (F.filter fun e => u ∈ e) ⊆ negative ∪ positive := by
    intro e he
    obtain ⟨heF, hue⟩ := mem_filter.mp he
    obtain ⟨a, ha, b, hb, c, hc, hab, rfl⟩ := mem_supports.mp heF
    simp only [mem_insert, mem_singleton] at hue
    rcases hue with rfl | rfl | rfl
    · exact mem_union_right _ (mem_filter.mpr ⟨heF, b, hb, c, hc, hab, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heF, a, ha, c, hc, by omega, insert_comm ..⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨heF, a, ha, b, hb, hab, rfl⟩)
  have hn : negative.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨_, a, ha, b, hb, hab, rfl⟩ := mem_filter.mp he
    obtain ⟨_, c, hc, d, hd, hcd, rfl⟩ := mem_filter.mp hf
    rcases hsid a ha c hc b hb d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact insert_comm ..
  have hp : positive.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨_, b, hb, c, hc, hbc, rfl⟩ := mem_filter.mp he
    obtain ⟨_, d, hd, v, hv, hdv, rfl⟩ := mem_filter.mp hf
    rcases hsid b hb d hd v hv c hc (by omega) with ⟨rfl, rfl⟩ | ⟨h, _⟩
    · rfl
    · have hxu : u = x := by omega
      exact (hx (hxu ▸ hu)).elim
  exact (card_le_card cover).trans ((card_union_le _ _).trans (by omega))

/-- The union of a maximal disjoint subfamily meets every support. Its vertices
have degree at most two, so each selected support pays for at most six. -/
private lemma disjoint_supports {S : Finset ℕ} {x : ℕ}
    (hsid : IsSidon (S : Set ℕ)) (hx : x ∉ S) :
    ∃ D ⊆ supports S x, (D : Set (Finset ℕ)).PairwiseDisjoint id ∧
      tripleCount S x ≤ 162 * D.card := by
  classical
  let F := supports S x
  let families := F.powerset.filter fun D : Finset (Finset ℕ) =>
    (D : Set (Finset ℕ)).PairwiseDisjoint id
  obtain ⟨D, hD, hmax⟩ := exists_max_image families card (show families.Nonempty from
    ⟨∅, by simp [families]⟩)
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hD
  rw [mem_powerset] at hsub
  let U := D.biUnion id
  have cover : F ⊆ U.biUnion fun u => F.filter (u ∈ ·) := by
    intro e he
    by_contra hmiss
    have sep (f) (hf : f ∈ D) : Disjoint e f := by
      apply disjoint_left.mpr
      intro u hue huf
      exact hmiss (mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨f, hf, huf⟩, mem_filter.mpr ⟨he, hue⟩⟩)
    have hnew : e ∉ D := by
      intro heD
      obtain ⟨u, hu⟩ := (support_properties he).1
      exact disjoint_left.mp (sep e heD) hu hu
    have hins : insert e D ∈ families := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset he hsub), ?_⟩
      rw [coe_insert]
      exact hdis.insert fun f hf _ => sep f hf
    have := hmax _ hins
    rw [card_insert_of_notMem hnew] at this
    omega
  have hU : U.card ≤ 3 * D.card := calc
    _ ≤ ∑ e ∈ D, e.card := card_biUnion_le
    _ ≤ ∑ _e ∈ D, 3 := sum_le_sum fun e he => (support_properties (hsub he)).2.2
    _ = _ := by simp [mul_comm]
  have hF : F.card ≤ 2 * U.card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ u ∈ U, (F.filter (u ∈ ·)).card := card_biUnion_le
    _ ≤ ∑ _u ∈ U, 2 := by
      apply sum_le_sum
      intro u hu
      obtain ⟨e, he, hue⟩ := mem_biUnion.mp hu
      exact supports_through_le_two hsid hx ((support_properties (hsub he)).2.1 hue)
    _ = _ := by simp [mul_comm]
  have htrip : tripleCount S x ≤ 27 * F.card := tripleCount_le
  exact ⟨D, hsub, hdis, by omega⟩

private lemma sample_subset {S : Finset ℕ} (ω : Mask S) : deleted S ω ⊆ S := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_map.mp ha
  exact i.property

private lemma mem_sample {S : Finset ℕ} (ω : Mask S) (i : S) :
    i.val ∈ deleted S ω ↔ ω i = true := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := mem_map.mp hi
    obtain rfl : j = i := Subtype.ext he
    exact (mem_filter.mp hj).2
  · intro hi
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_attach _ _, hi⟩, rfl⟩

/-- Specifying true on a set of coordinates gives a rectangle in the product measure. -/
private lemma prob_subset_sample {S U : Finset ℕ} (hU : U ⊆ S) (p : unitInterval) :
    (deletionLaw S p).real {ω | U ⊆ deleted S ω} = (p : ℝ) ^ U.card := by
  classical
  let V := U.subtype (· ∈ S)
  have hcard : V.card = U.card := by
    simpa only [card_map] using congrArg Finset.card (subtype_map_of_mem fun _ hi => hU hi)
  have event : {ω : Mask S | U ⊆ deleted S ω} = (V : Set S).pi (fun _ => {true}) := by
    ext ω
    constructor
    · intro h i hi
      exact (mem_sample ω i).mp (h (mem_subtype.mp hi))
    · intro h a ha
      exact (mem_sample ω ⟨a, hU ha⟩).mpr (h _ (mem_subtype.mpr ha))
  rw [measureReal_def, event, deletionLaw, Measure.pi_pi_finset]
  simp [hcard]

/-- Sample every point of `U` and avoid sampling any entire member of `D`. -/
private def hitAndAvoid (S U : Finset ℕ) (D : Finset (Finset ℕ)) : Set (Mask S) :=
  {ω | U ⊆ deleted S ω ∧ ∀ e ∈ D, ¬ e ⊆ deleted S ω}

private lemma prob_hitAndAvoid {S U : Finset ℕ} {D : Finset (Finset ℕ)} (p : unitInterval)
    (hU : U ⊆ S) (hS : ∀ e ∈ D, e ⊆ S) (hdis : (D : Set (Finset ℕ)).PairwiseDisjoint id)
    (hUD : ∀ e ∈ D, Disjoint U e) :
    (deletionLaw S p).real (hitAndAvoid S U D) =
      (p : ℝ) ^ U.card * ∏ e ∈ D, (1 - (p : ℝ) ^ e.card) := by
  classical
  induction D using Finset.induction_on generalizing U with
  | empty => simpa [hitAndAvoid] using prob_subset_sample hU p
  | @insert e D he ih =>
    have hS' (f) (hf : f ∈ D) := hS f (mem_insert_of_mem hf)
    have hdis' := hdis.subset (show (D : Set (Finset ℕ)) ⊆ (↑(insert e D) : Set _) from
      fun _ => mem_insert_of_mem)
    have hUD' (f) (hf : f ∈ D) := hUD f (mem_insert_of_mem hf)
    have hUe := hUD e (mem_insert_self _ _)
    have heD (f) (hf : f ∈ D) : Disjoint e f :=
      hdis (mem_insert_self _ _) (mem_insert_of_mem hf) (ne_of_mem_of_not_mem hf he).symm
    have event : hitAndAvoid S U (insert e D) =
        hitAndAvoid S U D \ hitAndAvoid S (U ∪ e) D := by
      ext ω
      simp only [hitAndAvoid, Set.mem_ofPred_eq, Set.mem_sdiff, forall_mem_insert, union_subset_iff]
      tauto
    have subset : hitAndAvoid S (U ∪ e) D ⊆ hitAndAvoid S U D :=
      fun _ h => ⟨subset_union_left.trans h.1, h.2⟩
    rw [event, measureReal_sdiff (μ := deletionLaw S p) subset .of_discrete, ih hU hS' hdis' hUD',
      ih (union_subset hU (hS e (mem_insert_self _ _))) hS' hdis'
        (fun f hf => disjoint_union_left.mpr ⟨hUD' f hf, heD f hf⟩),
      card_union_of_disjoint hUe, pow_add, prod_insert he]
    ring

private lemma mean_sample_card (S : Finset ℕ) (p : unitInterval) :
    (∫ ω, ((deleted S ω).card : ℝ) ∂deletionLaw S p) = (p : ℝ) * S.card := by
  classical
  let E (a : ℕ) : Set (Mask S) := {ω | {a} ⊆ deleted S ω}
  have hcount (ω : Mask S) : ((deleted S ω).card : ℝ) = ∑ a ∈ S, (E a).indicator 1 ω := by
    have hfilter : S.filter (· ∈ deleted S ω) = deleted S ω := by
      ext a
      exact mem_filter.trans (and_iff_right_of_imp fun h => sample_subset ω h)
    simp only [E, Set.indicator_apply, Set.mem_ofPred_eq, singleton_subset_iff, Pi.one_apply]
    rw [sum_boole, hfilter]
  simp_rw [hcount]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ = ∑ _a ∈ S, (p : ℝ) := by
      apply sum_congr rfl
      intro a ha
      rw [integral_indicator_one (s := E a) .of_discrete]
      simpa only [card_singleton, pow_one] using prob_subset_sample (singleton_subset_iff.mpr ha) p
    _ = _ := by simp [mul_comm]

/-- The chance of retaining an outside point decreases exponentially in its
number of representations. The factor 162 is the product of the multiplicity
bound 27 and the overlap bound 6. -/
private lemma prob_extension_le {S : Finset ℕ} {M x : ℕ}
    (p : unitInterval) (hsid : IsSidon (S : Set ℕ)) (hx : x ∉ S) :
    (deletionLaw S p).real {ω | x ∈ extension M (deleted S ω)} ≤
      Real.exp (-(p : ℝ) ^ 3 * (tripleCount S x : ℝ) / 162) := by
  obtain ⟨D, hD, hdis, hcard⟩ := disjoint_supports hsid hx
  have avoid : {ω : Mask S | x ∈ extension M (deleted S ω)} ⊆ hitAndAvoid S ∅ D := by
    intro ω hxT
    exact ⟨empty_subset _, fun e he heT => excludes_extension hx (hD he) heT hxT⟩
  have hp := prob_hitAndAvoid (D := D) p (empty_subset S)
    (fun e he => (support_properties (hD he)).2.1) hdis (fun e _ => disjoint_empty_left e)
  calc
    _ ≤ _ := measureReal_mono avoid
    _ = ∏ e ∈ D, (1 - (p : ℝ) ^ e.card) := by simpa using hp
    _ ≤ ∏ _e ∈ D, Real.exp (-(p : ℝ) ^ 3) := by
      apply prod_le_prod (fun e _ => sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))
      intro e he
      have hpow := pow_le_pow_of_le_one p.2.1 p.2.2 (support_properties (hD he)).2.2
      linarith only [hpow, Real.add_one_le_exp (-(p : ℝ) ^ 3)]
    _ = Real.exp (D.card * (-(p : ℝ) ^ 3)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hc : (tripleCount S x : ℝ) ≤ 162 * (D.card : ℝ) := by exact_mod_cast hcard
      linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg p.2.1 3)]

/-- A union bound over outside points and Markov's inequality for the sample
size leave a positive probability of satisfying both conditions. -/
private lemma exists_small_sample {M : ℕ} {S X : Finset ℕ} {m : ℝ} (p : unitInterval)
    (hM : 2 < (M : ℝ)) (hm : 0 < m) (hp : 0 < (p : ℝ)) (hk : (S.card : ℝ) ≤ m)
    (hX : X ⊆ host M)
    (hprob : ∀ x ∈ X, (deletionLaw S p).real {ω | x ∈ extension M (deleted S ω)} ≤
      1 / (M : ℝ) ^ 2) :
    ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * (p : ℝ) * m ∧ ∀ x ∈ X, x ∉ extension M T := by
  let μ := deletionLaw S p
  let bad : Set (Mask S) := ⋃ x ∈ X, {ω | x ∈ extension M (deleted S ω)}
  let large : Set (Mask S) := {ω | 2 * (p : ℝ) * m ≤ ((deleted S ω).card : ℝ)}
  have hMpos : 0 < (M : ℝ) := by linarith
  have hXcard : (X.card : ℝ) ≤ M := by
    exact_mod_cast (show X.card ≤ M by simpa [host, Nat.card_Icc] using card_le_card hX)
  have hbad : μ.real bad ≤ 1 / M := calc
    _ ≤ ∑ x ∈ X, μ.real {ω | x ∈ extension M (deleted S ω)} :=
      measureReal_biUnion_finset_le X _
    _ ≤ ∑ _x ∈ X, 1 / (M : ℝ) ^ 2 := sum_le_sum hprob
    _ = (X.card : ℝ) * (1 / (M : ℝ) ^ 2) := by simp
    _ ≤ (M : ℝ) * (1 / (M : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hXcard (by positivity)
    _ = _ := by field_simp
  have hlarge : μ.real large ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left (a := 2 * (p : ℝ) * m) _ (by positivity)
    calc
      _ ≤ ∫ ω, ((deleted S ω).card : ℝ) ∂μ := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ => Nat.cast_nonneg _) Integrable.of_finite _
      _ = (p : ℝ) * S.card := mean_sample_card S p
      _ ≤ (p : ℝ) * m := mul_le_mul_of_nonneg_left hk hp.le
      _ = _ := by ring
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ bad ∪ large := by
    by_contra! h
    have hu := measureReal_union_le (μ := μ) bad large
    rw [Set.eq_univ_iff_forall.mpr h, probReal_univ] at hu
    linarith only [hu, hbad, hlarge, one_div_lt_one_div_of_lt (by norm_num) hM]
  have hsmall : ¬ 2 * (p : ℝ) * m ≤ ((deleted S ω).card : ℝ) := fun h => hω (Or.inr h)
  refine ⟨deleted S ω, sample_subset ω, (lt_of_not_ge hsmall).le, ?_⟩
  intro x hx hxT
  exact hω (Or.inl (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hxT⟩⟩))

/-- Every Sidon seed has a small fingerprint whose extension covers the seed
and has size at most `√M` plus the number of exceptional points. -/
theorem exists_fingerprint_le_add_exceptional {M : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ) :
    ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * fingerprintRate M τ * Real.sqrt M ∧
      S ⊆ extension M T ∧ ((extension M T).card : ℝ) ≤ Real.sqrt M + (exceptional M τ S).card := by
  classical
  let m := Real.sqrt M
  let q := fingerprintRate M τ
  let E := exceptional M τ S
  let X := host M \ (S ∪ E)
  have hmpos : 0 < m := (div_pos (by norm_num) (sq_pos_of_pos hτ)).trans_le hm
  have hscale : 10 ^ 14 ≤ τ * m := by
    have hτsq : τ ^ 2 ≤ τ := by nlinarith only [mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
    have h := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
    linarith only [h, mul_le_mul_of_nonneg_left hτsq hmpos.le]
  have hM : 2 < (M : ℝ) := by
    have hbig := hscale.trans (mul_le_of_le_one_left hmpos.le hτ1)
    have hsq : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
    nlinarith only [hbig, hsq, sq_nonneg (m - 2)]
  have hMpos : 0 < (M : ℝ) := by linarith
  have hlog : 0 < Real.log M := Real.log_pos (by linarith)
  have hsize : (S.card : ℝ) ≤ m := by
    have hceil : (S.card : ℝ) < (1 - τ) * m + 1 := hk ▸
      Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hτ1) hmpos.le)
    linarith only [hceil, hscale]
  have hxdata {x : ℕ} (hx : x ∈ X) : x ∉ S ∧ τ * m / 10000 ≤ (tripleCount S x : ℝ) := by
    obtain ⟨hhost, hnot⟩ := mem_sdiff.mp hx
    have hxs : x ∉ S := fun hs => hnot (mem_union_left _ hs)
    refine ⟨hxs, le_of_not_gt fun hlt => ?_⟩
    exact hnot (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hhost, hxs⟩, hlt⟩))
  obtain ⟨T, hTS, hTcard, hTX⟩ :
      ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * q * m ∧ ∀ x ∈ X, x ∉ extension M T := by
    by_cases hq : q < 1
    · have hbase : 0 < 3240000 * Real.log M / (τ * m) := by positivity
      have hqpos : 0 < q := Real.rpow_pos_of_pos hbase _
      let p : unitInterval := ⟨q, hqpos.le, hq.le⟩
      have hcube : q ^ 3 = 3240000 * Real.log M / (τ * m) := by
        change (_ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
        norm_num
      apply exists_small_sample p hM hmpos hqpos hsize (sdiff_subset (s := host M))
      intro x hx
      obtain ⟨hxs, ht⟩ := hxdata hx
      have hexp : 2 * Real.log M ≤ q ^ 3 * (tripleCount S x : ℝ) / 162 := calc
        _ = q ^ 3 * (τ * m / 10000) / 162 := by rw [hcube]; field_simp; ring
        _ ≤ _ := by gcongr
      calc
        _ ≤ Real.exp (-q ^ 3 * (tripleCount S x : ℝ) / 162) := prob_extension_le p hsid hxs
        _ ≤ Real.exp (-(2 * Real.log M)) := Real.exp_le_exp.mpr (by linarith only [hexp])
        _ = 1 / (M : ℝ) ^ 2 := by rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hMpos]; ring
    · -- At the capped rate every seed point is sampled.
      refine ⟨S, Subset.rfl, ?_, ?_⟩
      · exact hsize.trans (le_mul_of_one_le_left hmpos.le (by linarith))
      · intro x hx
        obtain ⟨hxs, ht⟩ := hxdata hx
        have hpos : (0 : ℝ) < (tripleCount S x : ℝ) :=
          (div_pos (mul_pos hτ hmpos) (by norm_num)).trans_le ht
        obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (triples S x).card by exact_mod_cast hpos)
        have he : support t ∈ supports S x := mem_image_of_mem _ ht
        exact excludes_extension hxs he (support_properties he).2.1
  have hcontainer : extension M T ⊆ S ∪ E := by
    intro x hx
    by_contra h
    exact hTX x (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, h⟩) hx
  have hc : (extension M T).card ≤ S.card + E.card :=
    (card_le_card hcontainer).trans (card_union_le _ _)
  have hcR : ((extension M T).card : ℝ) ≤ (S.card : ℝ) + E.card := by exact_mod_cast hc
  refine ⟨T, hTS, hTcard, ?_, hcR.trans (add_le_add_left hsize _)⟩
  intro x hx
  exact mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx hTS)⟩

/-- If at most `96 τ √M` points are exceptional, every seed admits a fingerprint
whose extension contains the seed and has size at most `(1 + 96 τ) √M`. -/
theorem exists_fingerprint_of_few_exceptions {M : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ)
    (hE : ((exceptional M τ S).card : ℝ) ≤ 96 * τ * Real.sqrt M) :
    ∃ T ∈ fingerprints M τ, T ⊆ S ∧ S ⊆ extension M T := by
  obtain ⟨T, hTS, hTcard, hST, hsize⟩ :=
    exists_fingerprint_le_add_exceptional hτ (by linarith) hm hS hsid hk
  refine ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS), hTcard, ?_⟩, hTS, hST⟩
  linarith only [hsize, hE]

end

end ErdosSwarm.Erdos530Gap
