import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap93.Probability
import ErdosSwarm.Erdos530Gap94.FirstCover
import ErdosSwarm.Erdos530Gap.Fingerprint

/-!
# K1: the sampled first container for the 93/100 row of Erdős #530

Lemma 6 of `experiments/erdos530/upper-slope2/NOTES.md` (threshold Lemma 3 with 16 cells and
the cap `193 m`). A point `x` outside a Sidon target `I` is represented by the triples
`a + b = x + c` in `I` with `b ≠ c`. Each point of `I` lies in at most four of these triples,
so a greedy disjoint family of supports has at least a twelfth of them. At the prescribed rate,
a Bernoulli sample of `I` excludes each outside point with at least `m/1024` representing triples
with probability at least `1 - M⁻²` (`prob_nonexc_le`).
-/

namespace ErdosSwarm.Erdos530Gap93

namespace SampleCoverProof

open Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap

noncomputable section

/- ### K1a: represented points and disjoint supports -/

/-- The triples `a + b = x + c` in `I` with `b ≠ c`. Their first coordinates are the points
`a` of `I` for which `a - x` is a signed difference of `I`. -/
def reps (I : Finset ℕ) (x : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (I ×ˢ I ×ˢ I).filter fun t => t.2.1 ≠ t.2.2 ∧ t.1 + t.2.1 = x + t.2.2

/-- The support of a triple. -/
def supp (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

theorem mem_reps {I : Finset ℕ} {x : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ reps I x ↔ t.1 ∈ I ∧ t.2.1 ∈ I ∧ t.2.2 ∈ I ∧ t.2.1 ≠ t.2.2 ∧
      t.1 + t.2.1 = x + t.2.2 := by
  simp [reps, and_assoc]

theorem supp_subset {I : Finset ℕ} {x : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ reps I x) : supp t ⊆ I := by
  obtain ⟨ha, hb, hc, -⟩ := mem_reps.mp ht
  exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))

theorem supp_nonempty (t : ℕ × ℕ × ℕ) : (supp t).Nonempty := insert_nonempty _ _

theorem supp_card_le (t : ℕ × ℕ × ℕ) : (supp t).card ≤ 3 := card_le_three

/-- A sampled support excludes `x` from the extension. -/
theorem not_mem_extension {M x : ℕ} {I T : Finset ℕ} {t : ℕ × ℕ × ℕ}
    (hx : x ∉ I) (ht : t ∈ reps I x) (hT : supp t ⊆ T) : x ∉ extension M T := by
  obtain ⟨ha, hb, -, -, hsum⟩ := mem_reps.mp ht
  intro hxT
  have hsid : IsSidon ((insert x T : Finset ℕ) : Set ℕ) := (mem_filter.mp hxT).2
  rcases hsid t.1 (mem_insert_of_mem (hT (by simp [supp]))) x (mem_insert_self x T)
    t.2.1 (mem_insert_of_mem (hT (by simp [supp]))) t.2.2
    (mem_insert_of_mem (hT (by simp [supp]))) hsum with h | h
  · exact hx (h.1 ▸ ha)
  · exact hx (h.2 ▸ hb)

/-- A point of `I` is the first summand of at most one triple, the second summand of at most
one (it fixes the difference `c - a`) and the third coordinate of at most two (it fixes the
sum `a + b`). -/
theorem reps_through_le_four {I : Finset ℕ} {x y : ℕ} (hsid : IsSidon (I : Set ℕ))
    (hx : x ∉ I) : ((reps I x).filter fun t => y ∈ supp t).card ≤ 4 := by
  classical
  let R := reps I x
  let A := R.filter fun t => t.1 = y
  let B := R.filter fun t => t.2.1 = y
  let C := R.filter fun t => t.2.2 = y
  have cover : (R.filter fun t => y ∈ supp t) ⊆ A ∪ B ∪ C := by
    intro t ht
    obtain ⟨htR, hy⟩ := mem_filter.mp ht
    simp only [supp, mem_insert, mem_singleton] at hy
    rcases hy with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨htR, h.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨htR, h.symm⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨htR, h.symm⟩)
  have hA : A.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht'
    obtain ⟨htR, h1⟩ := mem_filter.mp ht
    obtain ⟨htR', h2⟩ := mem_filter.mp ht'
    obtain ⟨-, hb, hc, hbc, hs⟩ := mem_reps.mp htR
    obtain ⟨-, hb', hc', -, hs'⟩ := mem_reps.mp htR'
    simp only at h1 h2 hb hc hbc hs hb' hc' hs'
    rcases hsid b hb b' hb' c' hc' c hc (by omega) with ⟨e1, e2⟩ | ⟨e1, -⟩
    · simp only [Prod.mk.injEq]; omega
    · exact absurd e1 hbc
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a, b, c⟩ ht ⟨a', b', c'⟩ ht'
    obtain ⟨htR, h1⟩ := mem_filter.mp ht
    obtain ⟨htR', h2⟩ := mem_filter.mp ht'
    obtain ⟨ha, hb, hc, -, hs⟩ := mem_reps.mp htR
    obtain ⟨ha', -, hc', -, hs'⟩ := mem_reps.mp htR'
    simp only at h1 h2 ha hb hc hs ha' hc' hs'
    rcases hsid a ha a' ha' c' hc' c hc (by omega) with ⟨e1, e2⟩ | ⟨e1, -⟩
    · simp only [Prod.mk.injEq]; omega
    · exact absurd (show b = x by omega) (fun h => hx (h ▸ hb))
  have hC : C.card ≤ 2 := by
    by_cases hne : C.Nonempty
    · obtain ⟨⟨a, b, c⟩, ht⟩ := hne
      obtain ⟨htR, -⟩ := mem_filter.mp ht
      obtain ⟨ha, hb, -, -, hs⟩ := mem_reps.mp htR
      simp only at ha hb hs
      have hsub : C ⊆ {(a, b, c), (b, a, c)} := by
        rintro ⟨a', b', c'⟩ ht'
        obtain ⟨htR', h'⟩ := mem_filter.mp ht'
        obtain ⟨ha', hb', -, -, hs'⟩ := mem_reps.mp htR'
        obtain ⟨-, hcy⟩ := mem_filter.mp ht
        simp only at ha' hb' hs' h' hcy
        rcases hsid a' ha' a ha b' hb' b hb (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
        · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
      exact (card_le_card hsub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty.mp hne]
      simp
  calc
    _ ≤ (A ∪ B ∪ C).card := card_le_card cover
    _ ≤ (A ∪ B).card + C.card := card_union_le _ _
    _ ≤ A.card + B.card + C.card := by gcongr; exact card_union_le _ _
    _ ≤ 4 := by omega

/-- K1a. A maximal family of triples with pairwise disjoint supports has at least a twelfth
of the representing triples: their union has at most `3 |D|` points, each in at most four
triples, and it meets every support. -/
theorem disjoint_reps {I : Finset ℕ} {x : ℕ} (hsid : IsSidon (I : Set ℕ)) (hx : x ∉ I) :
    ∃ D ⊆ reps I x, (D : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint supp ∧
      (reps I x).card ≤ 12 * D.card := by
  classical
  let F := reps I x
  let families := F.powerset.filter fun D : Finset (ℕ × ℕ × ℕ) =>
    (D : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint supp
  obtain ⟨D, hD, hmax⟩ := exists_max_image families card (show families.Nonempty from
    ⟨∅, by simp [families]⟩)
  obtain ⟨hsub, hdis⟩ := mem_filter.mp hD
  rw [mem_powerset] at hsub
  let U := D.biUnion supp
  have cover : F ⊆ U.biUnion fun u => F.filter fun t => u ∈ supp t := by
    intro e he
    by_contra hmiss
    have sep (f) (hf : f ∈ D) : Disjoint (supp e) (supp f) := by
      apply disjoint_left.mpr
      intro u hue huf
      exact hmiss (mem_biUnion.mpr ⟨u, mem_biUnion.mpr ⟨f, hf, huf⟩, mem_filter.mpr ⟨he, hue⟩⟩)
    have hnew : e ∉ D := by
      intro heD
      obtain ⟨u, hu⟩ := supp_nonempty e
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
    _ ≤ ∑ e ∈ D, (supp e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ D, 3 := sum_le_sum fun e _ => supp_card_le e
    _ = _ := by simp [mul_comm]
  have hF : F.card ≤ 4 * U.card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ u ∈ U, (F.filter fun t => u ∈ supp t).card := card_biUnion_le
    _ ≤ ∑ _u ∈ U, 4 := sum_le_sum fun u _ => reps_through_le_four hsid hx
    _ = _ := by simp [mul_comm]
  exact ⟨D, hsub, hdis, show F.card ≤ 12 * D.card by omega⟩

/- ### Bernoulli samples (the private lemmas of `Erdos530Gap/Fingerprint.lean`, copied) -/

theorem sample_subset {S : Finset ℕ} (ω : Mask S) : deleted S ω ⊆ S := by
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_map.mp ha
  exact i.property

theorem mem_sample {S : Finset ℕ} (ω : Mask S) (i : S) :
    i.val ∈ deleted S ω ↔ ω i = true := by
  constructor
  · intro hi
    obtain ⟨j, hj, he⟩ := mem_map.mp hi
    obtain rfl : j = i := Subtype.ext he
    exact (mem_filter.mp hj).2
  · intro hi
    exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_attach _ _, hi⟩, rfl⟩

/-- Specifying true on a set of coordinates gives a rectangle in the product measure. -/
theorem prob_subset_sample {S U : Finset ℕ} (hU : U ⊆ S) (p : unitInterval) :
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
def hitAndAvoid (S U : Finset ℕ) (D : Finset (Finset ℕ)) : Set (Mask S) :=
  {ω | U ⊆ deleted S ω ∧ ∀ e ∈ D, ¬ e ⊆ deleted S ω}

theorem prob_hitAndAvoid {S U : Finset ℕ} {D : Finset (Finset ℕ)} (p : unitInterval)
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

theorem mean_sample_card (S : Finset ℕ) (p : unitInterval) :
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

/-- A union bound over outside points and Markov's inequality for the sample
size leave a positive probability of satisfying both conditions. -/
theorem exists_small_sample {M : ℕ} {S X : Finset ℕ} {m : ℝ} (p : unitInterval)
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

/-- The chance that `x` survives in the extension of a `p`-sample of `I` is at most
`exp(-p³ |reps I x| / 12)`. -/
theorem prob_extension_le {I : Finset ℕ} {M x : ℕ} (p : unitInterval)
    (hsid : IsSidon (I : Set ℕ)) (hx : x ∉ I) :
    (deletionLaw I p).real {ω | x ∈ extension M (deleted I ω)} ≤
      Real.exp (-(p : ℝ) ^ 3 * ((reps I x).card : ℝ) / 12) := by
  classical
  obtain ⟨D, hD, hdis, hcard⟩ := disjoint_reps hsid hx
  let E := D.image supp
  have hinj : Set.InjOn supp (D : Set (ℕ × ℕ × ℕ)) := by
    intro t ht t' ht' he
    by_contra hne
    obtain ⟨u, hu⟩ := supp_nonempty t
    exact disjoint_left.mp (hdis ht ht' hne) hu (he ▸ hu)
  have hEcard : E.card = D.card := card_image_of_injOn hinj
  have hEdis : (E : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro e he f hf hef
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hf
    exact hdis ht ht' fun h => hef (h ▸ rfl)
  have hEsub (e) (he : e ∈ E) : e ⊆ I := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    exact supp_subset (hD ht)
  have avoid : {ω : Mask I | x ∈ extension M (deleted I ω)} ⊆ hitAndAvoid I ∅ E := by
    intro ω hxT
    refine ⟨empty_subset _, fun e he heT => ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_image.mp he
    exact not_mem_extension hx (hD ht) heT hxT
  have hp := prob_hitAndAvoid (D := E) p (empty_subset I) hEsub hEdis
    (fun e _ => disjoint_empty_left e)
  calc
    _ ≤ _ := measureReal_mono avoid
    _ = ∏ e ∈ E, (1 - (p : ℝ) ^ e.card) := by simpa using hp
    _ ≤ ∏ _e ∈ E, Real.exp (-(p : ℝ) ^ 3) := by
      apply prod_le_prod (fun e _ => sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))
      intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.mp he
      have hpow := pow_le_pow_of_le_one p.2.1 p.2.2 (supp_card_le t)
      linarith only [hpow, Real.add_one_le_exp (-(p : ℝ) ^ 3)]
    _ = Real.exp (E.card * (-(p : ℝ) ^ 3)) := by rw [prod_const, Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hc : ((reps I x).card : ℝ) ≤ 12 * (E.card : ℝ) := by
        rw [hEcard]; exact_mod_cast hcard
      linarith only [mul_le_mul_of_nonneg_left hc (pow_nonneg p.2.1 3)]

/- ### K1b: the signed difference count -/

/-- The signed differences `v - u` of distinct points of `I`. -/
def signedDiffs (I : Finset ℕ) : Finset ℤ := I.offDiag.image fun p => (p.2 : ℤ) - p.1

/-- Ordered pairs of distinct points of `I` with `v - u > t`. -/
def longPairs (I : Finset ℕ) (t : ℤ) : Finset (ℕ × ℕ) :=
  I.offDiag.filter fun p => t < (p.2 : ℤ) - p.1

theorem longPairs_swap (I : Finset ℕ) (t : ℤ) :
    (I.offDiag.filter fun p => t < (p.1 : ℤ) - p.2).card = (longPairs I t).card := by
  apply card_nbij' Prod.swap Prod.swap
  · intro p hp
    simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq] at hp
    simp only [longPairs, coe_filter, mem_offDiag, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
  · intro p hp
    simp only [longPairs, coe_filter, mem_offDiag, Set.mem_ofPred_eq] at hp
    simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    exact ⟨⟨hp.1.2.1, hp.1.1, fun h => hp.1.2.2 h.symm⟩, hp.2⟩
  · intro p _; simp
  · intro p _; simp

/-- The long differences beyond `b` join the two end strips of length `a`, while the
differences inside the strips are at most `a`. Hence `2 (G(a) + G(b)) ≤ k²`. -/
theorem long_pairs_le {M : ℕ} {I : Finset ℕ} (hI : I ⊆ host M) {a b : ℕ} (hab : a ≤ b)
    (hM : a + b + 1 = M) :
    2 * ((longPairs I a).card + (longPairs I b).card) ≤ I.card ^ 2 := by
  classical
  have hmem {u : ℕ} (hu : u ∈ I) : 1 ≤ u ∧ u ≤ M := mem_Icc.mp (hI hu)
  let Il := I.filter (· ≤ a)
  let Ir := I.filter (b + 2 ≤ ·)
  let swapLong := I.offDiag.filter fun p => (a : ℤ) < (p.1 : ℤ) - p.2
  have hdisLR : Disjoint Il Ir := by
    apply disjoint_left.mpr
    intro u hl hr
    have := (mem_filter.mp hl).2
    have := (mem_filter.mp hr).2
    omega
  have hij : Il.card + Ir.card ≤ I.card := by
    rw [← card_union_of_disjoint hdisLR]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hb : (longPairs I b).card ≤ Il.card * Ir.card := by
    rw [← card_product]
    apply card_le_card
    intro p hp
    simp only [longPairs, mem_filter, mem_offDiag] at hp
    obtain ⟨⟨hu, hv, -⟩, hlt⟩ := hp
    have := hmem hu
    have := hmem hv
    simp only [Il, Ir, mem_product, mem_filter]
    exact ⟨⟨hu, by omega⟩, hv, by omega⟩
  have hsub : (Il.offDiag ∪ Ir.offDiag) ∪ (longPairs I a ∪ swapLong) ⊆ I.offDiag := by
    apply union_subset (union_subset ?_ ?_) (union_subset (filter_subset _ _) (filter_subset _ _))
    · exact offDiag_mono (filter_subset _ _)
    · exact offDiag_mono (filter_subset _ _)
  have hd1 : Disjoint Il.offDiag Ir.offDiag := by
    apply disjoint_left.mpr
    intro p hl hr
    exact disjoint_left.mp hdisLR (mem_offDiag.mp hl).1 (mem_offDiag.mp hr).1
  have hd2 : Disjoint (longPairs I a) swapLong := by
    apply disjoint_left.mpr
    intro p h1 h2
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hd3 : Disjoint (Il.offDiag ∪ Ir.offDiag) (longPairs I a ∪ swapLong) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hshort : (p.2 : ℤ) - p.1 ≤ a ∧ (p.1 : ℤ) - p.2 ≤ a := by
      rcases mem_union.mp hp with h | h
      · obtain ⟨h1, h2, -⟩ := mem_offDiag.mp h
        obtain ⟨h1, h1'⟩ := mem_filter.mp h1
        obtain ⟨h2, h2'⟩ := mem_filter.mp h2
        have := hmem h1
        have := hmem h2
        omega
      · obtain ⟨h1, h2, -⟩ := mem_offDiag.mp h
        obtain ⟨h1, h1'⟩ := mem_filter.mp h1
        obtain ⟨h2, h2'⟩ := mem_filter.mp h2
        have := hmem h1
        have := hmem h2
        omega
    rcases mem_union.mp hq with h | h
    · have := (mem_filter.mp h).2; omega
    · have := (mem_filter.mp h).2; omega
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd1, card_union_of_disjoint hd2,
    offDiag_card, offDiag_card, offDiag_card] at hcard
  have hswap : swapLong.card = (longPairs I a).card := longPairs_swap I a
  have hi : Il.card ≤ Il.card * Il.card := Nat.le_mul_self _
  have hj : Ir.card ≤ Ir.card * Ir.card := Nat.le_mul_self _
  have hk : I.card ≤ I.card * I.card := Nat.le_mul_self _
  zify [hi, hj, hk] at hcard hb hij ⊢
  nlinarith [sq_nonneg ((Il.card : ℤ) - Ir.card)]

/-- The interval `[1 - x, M - x]` contains at least `k²/2 - k` signed differences. -/
theorem signed_count {M x : ℕ} {I : Finset ℕ} (hI : I ⊆ host M) (hsid : IsSidon (I : Set ℕ))
    (hx : x ∈ host M) :
    (I.card : ℝ) ^ 2 / 2 - I.card ≤
      ((signedDiffs I).filter fun d => 1 - (x : ℤ) ≤ d ∧ d ≤ (M : ℤ) - x).card := by
  classical
  obtain ⟨hx1, hxM⟩ := mem_Icc.mp hx
  let inRange := I.offDiag.filter fun p => 1 - (x : ℤ) ≤ (p.2 : ℤ) - p.1 ∧ (p.2 : ℤ) - p.1 ≤ (M : ℤ) - x
  have hinj : inRange.card ≤ ((signedDiffs I).filter fun d => 1 - (x : ℤ) ≤ d ∧ d ≤ (M : ℤ) - x).card := by
    apply card_le_card_of_injOn (fun p => (p.2 : ℤ) - p.1)
    · intro p hp
      obtain ⟨hpo, hr⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p, hpo, rfl⟩, hr⟩
    · intro p hp p' hp' he
      obtain ⟨hpo, -⟩ := mem_filter.mp (mem_coe.mp hp)
      obtain ⟨hpo', -⟩ := mem_filter.mp (mem_coe.mp hp')
      obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp hpo
      obtain ⟨hu', hv', -⟩ := mem_offDiag.mp hpo'
      simp only at he
      rcases hsid p.2 hv p'.2 hv' p'.1 hu' p.1 hu (by omega) with ⟨e1, e2⟩ | ⟨e1, -⟩
      · exact Prod.ext e2.symm e1
      · exact absurd e1.symm hne
  have hcover : I.offDiag ⊆ inRange ∪ (longPairs I ((M - x : ℕ) : ℤ) ∪
      I.offDiag.filter fun p => (((x - 1 : ℕ) : ℤ)) < (p.1 : ℤ) - p.2) := by
    intro p hp
    by_cases h1 : 1 - (x : ℤ) ≤ (p.2 : ℤ) - p.1
    · by_cases h2 : (p.2 : ℤ) - p.1 ≤ (M : ℤ) - x
      · exact mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, by omega⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩))
  have hP0 := card_le_card hcover
  have hU1 := card_union_le inRange (longPairs I ((M - x : ℕ) : ℤ) ∪
      I.offDiag.filter fun p => (((x - 1 : ℕ) : ℤ)) < (p.1 : ℤ) - p.2)
  have hU2 := card_union_le (longPairs I ((M - x : ℕ) : ℤ))
      (I.offDiag.filter fun p => (((x - 1 : ℕ) : ℤ)) < (p.1 : ℤ) - p.2)
  rw [longPairs_swap] at hU2
  have hP : I.offDiag.card ≤ inRange.card + ((longPairs I ((M - x : ℕ) : ℤ)).card +
      (longPairs I ((x - 1 : ℕ) : ℤ)).card) := by omega
  rw [offDiag_card] at hP
  have hlong : 2 * ((longPairs I ((x - 1 : ℕ) : ℤ)).card +
      (longPairs I ((M - x : ℕ) : ℤ)).card) ≤ I.card ^ 2 := by
    rcases le_total (x - 1) (M - x) with h | h
    · exact long_pairs_le hI h (by omega)
    · rw [add_comm]; exact long_pairs_le hI h (by omega)
  have hk : I.card ≤ I.card * I.card := Nat.le_mul_self _
  have hP' : (I.card : ℝ) * I.card - I.card ≤ inRange.card +
      ((longPairs I ((M - x : ℕ) : ℤ)).card + (longPairs I ((x - 1 : ℕ) : ℤ)).card) := by
    have : I.card * I.card - I.card + I.card = I.card * I.card := Nat.sub_add_cancel hk
    have h' : (I.card * I.card : ℕ) ≤ inRange.card + ((longPairs I ((M - x : ℕ) : ℤ)).card +
        (longPairs I ((x - 1 : ℕ) : ℤ)).card) + I.card := by omega
    have h'' : ((I.card * I.card : ℕ) : ℝ) ≤ ((inRange.card + ((longPairs I ((M - x : ℕ) : ℤ)).card +
        (longPairs I ((x - 1 : ℕ) : ℤ)).card) + I.card : ℕ) : ℝ) := by exact_mod_cast h'
    push_cast at h''
    linarith
  have hlongR : 2 * (((longPairs I ((x - 1 : ℕ) : ℤ)).card : ℝ) +
      (longPairs I ((M - x : ℕ) : ℤ)).card) ≤ (I.card : ℝ) ^ 2 := by exact_mod_cast hlong
  have hinjR : (inRange.card : ℝ) ≤
      (((signedDiffs I).filter fun d => 1 - (x : ℤ) ≤ d ∧ d ≤ (M : ℤ) - x).card : ℕ) := by
    exact_mod_cast hinj
  nlinarith

/-- Cauchy–Schwarz on the multiplicities of a family of sets inside `U` whose pairwise
intersections have at most one point. -/
theorem family_cs {B : Finset ℕ} {T : ℕ → Finset ℤ} {U : Finset ℤ} (hT : ∀ x ∈ B, T x ⊆ U)
    (hint : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (T x ∩ T y).card ≤ 1) {s k : ℝ} (hs0 : 0 ≤ s)
    (hs : ∀ x ∈ B, s ≤ (T x).card) (hk : ∀ x ∈ B, ((T x).card : ℝ) ≤ k) :
    (B.card : ℝ) ^ 2 * s ^ 2 ≤ U.card * (B.card * k + B.card * (B.card - 1)) := by
  classical
  let f : ℤ → ℝ := fun y => ∑ x ∈ B, if y ∈ T x then (1 : ℝ) else 0
  have hcard (V : Finset ℤ) (hV : V ⊆ U) : ∑ y ∈ U, (if y ∈ V then (1 : ℝ) else 0) = V.card := by
    rw [sum_boole, filter_mem_eq_inter, inter_eq_right.mpr hV]
  have h1 : ∑ y ∈ U, f y = ∑ x ∈ B, ((T x).card : ℝ) := by
    simp only [f]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => hcard (T x) (hT x hx)
  have h2 : ∑ y ∈ U, f y ^ 2 = ∑ x ∈ B, ∑ x' ∈ B, ((T x ∩ T x').card : ℝ) := by
    have hsq (y : ℤ) : f y ^ 2 = ∑ x ∈ B, ∑ x' ∈ B, if y ∈ T x ∩ T x' then (1 : ℝ) else 0 := by
      simp only [f, sq, sum_mul_sum, mem_inter, ite_zero_mul_ite_zero, mul_one]
    simp only [hsq]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    exact sum_congr rfl fun x' _ => hcard _ (inter_subset_left.trans (hT x hx))
  have h3 : ∑ x ∈ B, ∑ x' ∈ B, ((T x ∩ T x').card : ℝ) ≤ ∑ _x ∈ B, (k + (B.card - 1)) := by
    refine sum_le_sum fun x hx => ?_
    rw [← add_sum_erase B _ hx, inter_self]
    have herase : ∑ x' ∈ B.erase x, ((T x ∩ T x').card : ℝ) ≤ ∑ _x' ∈ B.erase x, (1 : ℝ) :=
      sum_le_sum fun x' hx' => by
        exact_mod_cast hint x hx x' (mem_of_mem_erase hx') (ne_of_mem_erase hx').symm
    rw [sum_const, card_erase_of_mem hx, nsmul_eq_mul, mul_one,
      Nat.cast_sub (card_pos.mpr ⟨x, hx⟩)] at herase
    push_cast at herase
    linarith [hk x hx]
  have h4 : (B.card : ℝ) * s ≤ ∑ y ∈ U, f y := by
    rw [h1]
    calc
      _ = ∑ _x ∈ B, s := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hs
  have hcs : (∑ y ∈ U, f y) ^ 2 ≤ U.card * ∑ y ∈ U, f y ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [h2] at hcs
  have h3' : ∑ _x ∈ B, (k + ((B.card : ℝ) - 1)) = B.card * k + B.card * (B.card - 1) := by
    rw [sum_const, nsmul_eq_mul]; ring
  have hU : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  calc
    (B.card : ℝ) ^ 2 * s ^ 2 = ((B.card : ℝ) * s) ^ 2 := by ring
    _ ≤ (∑ y ∈ U, f y) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ ≤ _ := hcs
    _ ≤ _ := by rw [← h3']; exact mul_le_mul_of_nonneg_left h3 hU

/-- The exceptional sites: points outside `I` with fewer than `m/1024` representing triples. -/
def exc (M : ℕ) (I : Finset ℕ) : Finset ℕ :=
  (host M \ I).filter fun x => ((reps I x).card : ℝ) < m M / 1024

/-- The available displacements of `x`: `a - x` for the points `a ∈ I` that represent nothing. -/
def avail (I : Finset ℕ) (x : ℕ) : Finset ℤ :=
  (I.filter fun a => ∀ t ∈ reps I x, t.1 ≠ a).image fun a : ℕ => (a : ℤ) - x

theorem avail_card_le (I : Finset ℕ) (x : ℕ) : (avail I x).card ≤ I.card :=
  card_image_le.trans (card_filter_le _ _)

theorem card_le_avail (I : Finset ℕ) (x : ℕ) : I.card ≤ (avail I x).card + (reps I x).card := by
  classical
  have hinj : Function.Injective (fun a : ℕ => (a : ℤ) - x) := fun a b h => by
    simp only at h; omega
  rw [avail, card_image_of_injective _ hinj]
  have hsplit := card_filter_add_card_filter_not (s := I) (fun a => ∀ t ∈ reps I x, t.1 ≠ a)
  have hneg : (I.filter fun a => ¬ ∀ t ∈ reps I x, t.1 ≠ a).card ≤ (reps I x).card := by
    calc
      _ ≤ ((reps I x).image Prod.fst).card := by
        apply card_le_card
        intro a ha
        obtain ⟨-, hna⟩ := mem_filter.mp ha
        push Not at hna
        obtain ⟨t, ht, rfl⟩ := hna
        exact mem_image_of_mem _ ht
      _ ≤ _ := card_image_le
  omega

theorem avail_subset {M x : ℕ} {I : Finset ℕ} (hI : I ⊆ host M)
    {lo hi : ℤ} (hlo : lo ≤ 1 - x) (hhi : (M : ℤ) - x ≤ hi) :
    avail I x ⊆ Icc lo hi \ signedDiffs I := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
  obtain ⟨haI, hrep⟩ := mem_filter.mp ha
  obtain ⟨ha1, haM⟩ := mem_Icc.mp (hI haI)
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun hs => ?_⟩
  obtain ⟨⟨u, v⟩, huv, he⟩ := mem_image.mp hs
  obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp huv
  simp only at he
  exact hrep (a, u, v) (mem_reps.mpr ⟨haI, hu, hv, hne, by simp only; omega⟩) rfl

theorem avail_inter_le {I : Finset ℕ} (hsid : IsSidon (I : Set ℕ)) {x y : ℕ} (hxy : x ≠ y) :
    (avail I x ∩ avail I y).card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨hdx, hdy⟩ := mem_inter.mp hd
  obtain ⟨hex, hey⟩ := mem_inter.mp he
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hdx
  obtain ⟨a', ha', had⟩ := mem_image.mp hdy
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hex
  obtain ⟨b', hb', hbd⟩ := mem_image.mp hey
  have ha := (mem_filter.mp ha).1
  have ha' := (mem_filter.mp ha').1
  have hb := (mem_filter.mp hb).1
  have hb' := (mem_filter.mp hb').1
  rcases hsid a ha b hb b' hb' a' ha' (by omega) with ⟨e1, -⟩ | ⟨e1, -⟩
  · rw [e1]
  · exact absurd (by omega : x = y) hxy

theorem q_eq : q = 186757 / 216000 := by
  simp only [q, delta]; norm_num

/-- The numerical heart of the exceptional count: `n ≥ 12 m` sites in one cell would violate
Cauchy–Schwarz, since `(q - 1/1024)² > (17/16 - q²/2 + 1/4096)(1 + 9/120)`. -/
theorem cell_numeric {mm K N n : ℝ} (hm : 4096 ≤ mm) (hk1 : q * mm ≤ K) (hk2 : K ≤ 9 / 10 * mm)
    (hN0 : 0 ≤ N) (hN : N ≤ 17 / 16 * mm ^ 2 - K ^ 2 / 2 + K) (hn : 12 * mm ≤ n)
    (hcs : n ^ 2 * (K - mm / 1024) ^ 2 ≤ N * (n * K + n * (n - 1))) : False := by
  rw [q_eq] at hk1
  have hmpos : 0 < mm := by linarith
  have hnpos : 0 < n := by linarith
  set c₀ : ℝ := (186757 / 216000 - 1 / 1024) ^ 2
  set c₁ : ℝ := 17 / 16 - (186757 / 216000) ^ 2 / 2 + 1 / 4096
  have hgap : c₁ * (129 / 120) < c₀ := by norm_num [c₀, c₁]
  have hc₁ : 0 < c₁ := by norm_num [c₁]
  have hs : (186757 / 216000 - 1 / 1024) * mm ≤ K - mm / 1024 := by linarith
  have hs0 : 0 ≤ (186757 / 216000 - 1 / 1024) * mm := by positivity
  have hs2 : c₀ * mm ^ 2 ≤ (K - mm / 1024) ^ 2 := by
    have := pow_le_pow_left₀ hs0 hs 2
    calc c₀ * mm ^ 2 = ((186757 / 216000 - 1 / 1024) * mm) ^ 2 := by ring
      _ ≤ _ := this
  have hK2 : (186757 / 216000) ^ 2 * mm ^ 2 ≤ K ^ 2 := by
    have h0 : 0 ≤ 186757 / 216000 * mm := by positivity
    have := pow_le_pow_left₀ h0 hk1 2
    calc (186757 / 216000 : ℝ) ^ 2 * mm ^ 2 = (186757 / 216000 * mm) ^ 2 := by ring
      _ ≤ _ := this
  have hKm : K ≤ mm ^ 2 / 4096 := by nlinarith
  have hN' : N ≤ c₁ * mm ^ 2 := by simp only [c₁]; nlinarith
  have hdiv : n * (K - mm / 1024) ^ 2 ≤ N * (K + n) := by
    have h1 : N * (n * K + n * (n - 1)) ≤ N * (n * (K + n)) := by
      apply mul_le_mul_of_nonneg_left _ hN0; nlinarith
    have h2 : n * (n * (K - mm / 1024) ^ 2) ≤ n * (N * (K + n)) := by nlinarith
    exact le_of_mul_le_mul_left h2 hnpos
  have hK0 : 0 ≤ K + n := by nlinarith
  have h3 : n * (c₀ * mm ^ 2) ≤ c₁ * mm ^ 2 * (K + n) := by
    calc n * (c₀ * mm ^ 2) ≤ n * (K - mm / 1024) ^ 2 := by gcongr
      _ ≤ N * (K + n) := hdiv
      _ ≤ _ := by gcongr
  have h4 : n * c₀ ≤ c₁ * (K + n) := by
    have hm2 : 0 < mm ^ 2 := by positivity
    nlinarith
  nlinarith

/-- In a cell of width below `M/16`, fewer than `12 m` sites are exceptional: their available
displacements lie in an interval of length below `17 M / 16` that avoids the `k²/2 - k`
signed differences of `I`. -/
theorem cell_card_lt {M : ℕ} {I B : Finset ℕ} (hI : I ⊆ host M) (hsid : IsSidon (I : Set ℕ))
    (hm : 4096 ≤ m M) (hk1 : q * m M ≤ I.card) (hk2 : (I.card : ℝ) ≤ 9 / 10 * m M)
    (hB : B ⊆ exc M I) (hcell : ∀ x ∈ B, ∀ y ∈ B, 16 * x < 16 * y + M) :
    (B.card : ℝ) < 12 * m M := by
  classical
  by_contra! hn
  have hBne : B.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < B.card := by linarith
    exact_mod_cast this
  have hxB (x) (hx : x ∈ B) : x ∈ host M ∧ ((reps I x).card : ℝ) < m M / 1024 := by
    obtain ⟨h1, h2⟩ := mem_filter.mp (hB hx)
    exact ⟨(mem_sdiff.mp h1).1, h2⟩
  set xmin := B.min' hBne
  set xmax := B.max' hBne
  have hmin (x) (hx : x ∈ B) : xmin ≤ x := min'_le B x hx
  have hmax (x) (hx : x ∈ B) : x ≤ xmax := le_max' B x hx
  have hxmaxB : xmax ∈ B := max'_mem B hBne
  have hxminB : xmin ∈ B := min'_mem B hBne
  have hmm := hmax xmin hxminB
  have hwidth := hcell xmax hxmaxB xmin hxminB
  let lo : ℤ := 1 - xmax
  let hi : ℤ := (M : ℤ) - xmin
  let U := Icc lo hi \ signedDiffs I
  have hT (x) (hx : x ∈ B) : avail I x ⊆ U :=
    avail_subset hI (by have := hmax x hx; omega) (by have := hmin x hx; omega)
  have hint : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (avail I x ∩ avail I y).card ≤ 1 :=
    fun x _ y _ hxy => avail_inter_le hsid hxy
  have hq : (1 : ℝ) / 1024 < q := by rw [q_eq]; norm_num
  have hs0 : 0 ≤ (I.card : ℝ) - m M / 1024 := by nlinarith
  have hs : ∀ x ∈ B, (I.card : ℝ) - m M / 1024 ≤ (avail I x).card := by
    intro x hx
    have h1 : (I.card : ℝ) ≤ (avail I x).card + (reps I x).card := by
      exact_mod_cast card_le_avail I x
    have := (hxB x hx).2
    linarith
  have hk : ∀ x ∈ B, ((avail I x).card : ℝ) ≤ I.card :=
    fun x _ => by exact_mod_cast avail_card_le I x
  have hcs := family_cs hT hint hs0 hs hk
  have hsub : ((signedDiffs I).filter fun d => 1 - (xmax : ℤ) ≤ d ∧ d ≤ (M : ℤ) - xmax) ⊆
      Icc lo hi ∩ signedDiffs I := by
    intro d hd
    obtain ⟨hd1, hd2, hd3⟩ := mem_filter.mp hd
    exact mem_inter.mpr ⟨mem_Icc.mpr ⟨hd2, by omega⟩, hd1⟩
  have hsc := signed_count hI hsid (hxB xmax hxmaxB).1
  have hsplit := card_sdiff_add_card_inter (Icc lo hi) (signedDiffs I)
  have hIcc : ((Icc lo hi).card : ℤ) = M + xmax - xmin := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    omega
  have hIccR : ((Icc lo hi).card : ℝ) = M + xmax - xmin := by
    have h : (((Icc lo hi).card : ℤ) : ℝ) = ((M + xmax - xmin : ℤ) : ℝ) := by rw [hIcc]
    push_cast at h
    exact h
  have hsubR : (((signedDiffs I).filter fun d => 1 - (xmax : ℤ) ≤ d ∧ d ≤ (M : ℤ) - xmax).card : ℝ)
      ≤ (Icc lo hi ∩ signedDiffs I).card := by exact_mod_cast card_le_card hsub
  have hsplitR : (U.card : ℝ) + (Icc lo hi ∩ signedDiffs I).card = (Icc lo hi).card := by
    exact_mod_cast hsplit
  have hwidthR : (16 : ℝ) * xmax < 16 * xmin + M := by exact_mod_cast hwidth
  have hMsq : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hN : (U.card : ℝ) ≤ 17 / 16 * m M ^ 2 - (I.card : ℝ) ^ 2 / 2 + I.card := by
    rw [← hMsq]
    linarith
  exact cell_numeric hm hk1 hk2 (Nat.cast_nonneg _) hN hn hcs

/-- Splitting the host into 16 cells of width `M/16` gives fewer than `192 m` exceptional sites. -/
theorem exc_card_lt {M : ℕ} {I : Finset ℕ} (hI : I ⊆ host M) (hsid : IsSidon (I : Set ℕ))
    (hm : 4096 ≤ m M) (hk1 : q * m M ≤ I.card) (hk2 : (I.card : ℝ) ≤ 9 / 10 * m M) :
    ((exc M I).card : ℝ) < 192 * m M := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp [m] at hm; linarith
    · exact h
  have hhost {x : ℕ} (hx : x ∈ exc M I) : 1 ≤ x ∧ x ≤ M :=
    mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hx).1).1
  let f : ℕ → ℕ := fun x => 16 * (x - 1) / M
  have hmaps : ∀ x ∈ exc M I, f x ∈ range 16 := by
    intro x hx
    have := hhost hx
    simp only [mem_range, f]
    apply Nat.div_lt_of_lt_mul
    omega
  have hcellb : ∀ j ∈ range 16, (((exc M I).filter fun x => f x = j).card : ℝ) < 12 * m M := by
    intro j _
    apply cell_card_lt hI hsid hm hk1 hk2 (filter_subset _ _)
    intro x hx y hy
    obtain ⟨hxe, hfx⟩ := mem_filter.mp hx
    obtain ⟨hye, hfy⟩ := mem_filter.mp hy
    have hx1 := hhost hxe
    have hy1 := hhost hye
    have a1 : 16 * (x - 1) < j * M + M := by
      have := Nat.lt_div_mul_add (a := 16 * (x - 1)) hM
      simp only [f] at hfx
      rw [hfx] at this
      exact this
    have a2 : j * M ≤ 16 * (y - 1) := by
      have := Nat.div_mul_le_self (16 * (y - 1)) M
      simp only [f] at hfy
      rw [hfy] at this
      exact this
    generalize j * M = t at a1 a2
    omega
  have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by norm_num)) hcellb
  rw [card_eq_sum_card_fiberwise hmaps]
  push_cast
  simp only [sum_const, card_range, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/- ### K1c: the containers -/

/-- `q m ≤ target ≤ 9m/10`, since `target = ⌈κ m⌉` with `q ≤ κ ≤ 9/10 - 1/100`. -/
theorem target_bounds {M : ℕ} (hm : LargeHost M) :
    q * m M ≤ target M ∧ (target M : ℝ) ≤ 9 / 10 * m M := by
  have hx : (2 : ℝ) ^ 166 ≤ m M := hm
  have hk : (1 - (1 - kappa)) * Real.sqrt M = kappa * m M := by ring
  have hkq : q ≤ kappa := by rw [kappa]; norm_num [gamma]
  have hk9 : kappa ≤ 9 / 10 - 1 / 100 := by rw [kappa, q_eq]; norm_num [gamma]
  have hk0 : 0 ≤ kappa * m M := by
    have : 0 ≤ kappa := le_trans (by rw [q_eq]; norm_num) hkq
    positivity
  have hc := Nat.le_ceil (kappa * m M)
  have hc' := Nat.ceil_lt_add_one hk0
  unfold target seedSize
  rw [hk]
  constructor
  · nlinarith
  · nlinarith

/-- The sample rate lies in `(0, 1]` and `p³ = 24576 log M / m`. -/
theorem rate_facts {M : ℕ} (hm : LargeHost M) :
    0 < sampleRate M ∧ sampleRate M ≤ 1 ∧ sampleRate M ^ 3 = 24576 * Real.log M / m M := by
  have hx : (2 : ℝ) ^ 166 ≤ m M := hm
  have hx0 : 0 < m M := lt_of_lt_of_le (by positivity) hx
  have hMx : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hlogM : Real.log M = 2 * Real.log (m M) := by rw [hMx, Real.log_pow]; push_cast; ring
  have hu : 115 ≤ Real.log (m M) := by
    have h1 : Real.log ((2 : ℝ) ^ 166) ≤ Real.log (m M) := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hu4 := log_pow_four_le hx
  have hu_small : Real.log (m M) ≤ m M / 10 ^ 40 := by
    have hu3 : (115 : ℝ) ^ 3 ≤ Real.log (m M) ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
    nlinarith
  have hX : 0 < 24576 * Real.log M / m M := by rw [hlogM]; exact div_pos (by linarith) hx0
  have hp3 : sampleRate M ^ 3 = 24576 * Real.log M / m M := by
    rw [sampleRate, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hX.le (by norm_num)
  have hp0 : 0 < sampleRate M := Real.rpow_pos_of_pos hX _
  refine ⟨hp0, ?_, hp3⟩
  have h3 : sampleRate M ^ 3 ≤ 1 ^ 3 := by
    rw [hp3, div_le_iff₀ hx0, hlogM]
    linarith
  exact (pow_le_pow_iff_left₀ hp0.le (by norm_num) (by norm_num)).mp h3

/-- A non-exceptional outside point survives a `p`-sample with probability at most `M⁻²`. -/
theorem prob_nonexc_le {M : ℕ} (hm : LargeHost M) (p : unitInterval) (hp : (p : ℝ) = sampleRate M)
    {I : Finset ℕ} (hsid : IsSidon (I : Set ℕ)) {x : ℕ} (hxh : x ∈ host M) (hx : x ∉ I)
    (hxe : x ∉ exc M I) :
    (deletionLaw I p).real {ω | x ∈ extension M (deleted I ω)} ≤ 1 / (M : ℝ) ^ 2 := by
  obtain ⟨-, -, hp3⟩ := rate_facts hm
  have hx0 : 0 < m M := lt_of_lt_of_le (by positivity) (show (2 : ℝ) ^ 166 ≤ m M from hm)
  have hMx : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hM0 : (0 : ℝ) < M := by rw [hMx]; positivity
  have hrep : m M / 1024 ≤ (reps I x).card := by
    by_contra h
    push Not at h
    exact hxe (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxh, hx⟩, h⟩)
  refine (prob_extension_le p hsid hx).trans ?_
  rw [hp, hp3]
  have hA : 0 ≤ 24576 * Real.log M / m M := by
    have h1 : (1 : ℝ) ≤ m M := le_trans (by norm_num) (show (2 : ℝ) ^ 166 ≤ m M from hm)
    have : 0 ≤ Real.log M := Real.log_nonneg (by rw [hMx]; exact one_le_pow₀ h1)
    positivity
  have hmul := mul_le_mul_of_nonneg_left hrep hA
  have e1 : 24576 * Real.log M / m M * (m M / 1024) = 24 * Real.log M := by
    field_simp
    ring
  have e2 : -(24576 * Real.log M / m M) * ((reps I x).card : ℝ) / 12 =
      -(24576 * Real.log M / m M * (reps I x).card) / 12 := by ring
  have e3 : Real.exp (-(2 * Real.log M)) = 1 / (M : ℝ) ^ 2 := by
    rw [show 2 * Real.log M = Real.log ((M : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg, Real.exp_log (by positivity), one_div]
  rw [e2, ← e3]
  apply Real.exp_le_exp.mpr
  linarith

end

end SampleCoverProof

open Finset ErdosSwarm.Erdos530Gap SampleCoverProof in
open ErdosSwarm.Erdos530Gap94 (Cover) in
/-- K1 (slope2 Lemma 6). A `p`-sample `T` of a target-size subset of `I` excludes every
non-exceptional outside point, so `extension M T` holds `I` and has fewer than
`target + 192 m ≤ 193 m` points. Gap94's `small_subsets_card` counts the samples. -/
theorem sample_cover {M : ℕ} (_hm : LargeHost M) :
    Cover M (target M) (193 * m M) (sampleCost M) := by
  classical
  obtain ⟨hp0, hp1, -⟩ := rate_facts _hm
  obtain ⟨hk1, hk2⟩ := target_bounds _hm
  have hx : (2 : ℝ) ^ 166 ≤ m M := _hm
  have hx0 : 0 < m M := lt_of_lt_of_le (by positivity) hx
  have hm4 : 4096 ≤ m M := le_trans (by norm_num) hx
  have hMx : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  have hM2 : (2 : ℝ) < M := by rw [hMx]; nlinarith
  have hM2n : 2 ≤ M := by exact_mod_cast hM2.le
  let pu : unitInterval := ⟨sampleRate M, hp0.le, hp1⟩
  let Ts := (host M).powerset.filter fun T => (T.card : ℝ) ≤ (⌊2 * sampleRate M * m M⌋₊ : ℝ)
  let family := (Ts.image (extension M)).filter fun C => C ⊆ host M ∧ (C.card : ℝ) ≤ 193 * m M
  refine ⟨family, ?_, fun C hC => (mem_filter.mp hC).2, ?_⟩
  · calc (family.card : ℝ) ≤ (Ts.card : ℝ) := by
          exact_mod_cast (card_filter_le _ _).trans card_image_le
      _ ≤ Real.exp (((⌊2 * sampleRate M * m M⌋₊ : ℝ) + 1) * Real.log M) :=
          Erdos530Gap94.small_subsets_card hM2n (Nat.cast_nonneg _)
      _ = Real.exp (sampleCost M) := rfl
  · intro I hI hsid hIk
    obtain ⟨J, hJI, hJcard⟩ := exists_subset_card_eq hIk
    have hJh : J ⊆ host M := hJI.trans hI
    have hJs : IsSidon (J : Set ℕ) := Set.IsSidon.subset hsid (coe_subset.mpr hJI)
    have hJk1 : q * m M ≤ J.card := by rw [hJcard]; exact hk1
    have hJk2 : (J.card : ℝ) ≤ 9 / 10 * m M := by rw [hJcard]; exact hk2
    have hexc := exc_card_lt hJh hJs hm4 hJk1 hJk2
    have hY : (host M \ J) \ exc M J ⊆ host M := sdiff_subset.trans sdiff_subset
    have hprob : ∀ x ∈ (host M \ J) \ exc M J,
        (deletionLaw J pu).real {ω | x ∈ extension M (deleted J ω)} ≤ 1 / (M : ℝ) ^ 2 := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      obtain ⟨hxh, hxJ⟩ := mem_sdiff.mp hx1
      exact prob_nonexc_le _hm pu rfl hJs hxh hxJ hx2
    have hJm : (J.card : ℝ) ≤ m M := by linarith
    obtain ⟨T, hTJ, hTcard, hTY⟩ := exists_small_sample pu hM2 hx0 hp0 hJm hY hprob
    have hTh : T ⊆ host M := hTJ.trans hJh
    refine ⟨extension M T, mem_filter.mpr ⟨mem_image.mpr ⟨T, ?_, rfl⟩, filter_subset _ _, ?_⟩, ?_⟩
    · refine mem_filter.mpr ⟨mem_powerset.mpr hTh, ?_⟩
      exact_mod_cast Nat.le_floor hTcard
    · have hsub : extension M T ⊆ J ∪ exc M J := by
        intro x hx
        have hxh : x ∈ host M := (mem_filter.mp hx).1
        by_contra hn
        rw [mem_union, not_or] at hn
        exact hTY x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxh, hn.1⟩, hn.2⟩) hx
      have hc : ((extension M T).card : ℝ) ≤ J.card + (exc M J).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      linarith
    · intro x hxI
      exact mem_filter.mpr ⟨hI hxI, Set.IsSidon.subset hsid
        (coe_subset.mpr (insert_subset hxI (hTJ.trans hJI)))⟩

end ErdosSwarm.Erdos530Gap93
