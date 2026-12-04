import ErdosSwarm.Erdos530Gap78.Constants
import ErdosSwarm.Erdos530Gap78.Host
import ErdosSwarm.Erdos530Gap78.IndepTail
import ErdosSwarm.Erdos530Gap78.Parameters

/-!
# The assembly of the 77/78 bound (brief B5)

`Erdos530Gap78/PLAN.md`, "How the lemmas imply the target", steps 1–7. The stage-2 lemmas
that are not yet proved (`indep_tail`, `refined_count`, `refined_leaf`, `graph_size_96`,
`pair_tail_78`) enter as hypotheses whose statements are copied verbatim from `Plan.lean`
(`IndepTail`, `RefinedCount`, `RefinedLeaf`, `GraphSize96`, `PairTail78`); the cover is the
hypothesis `Cover7` of `Host.lean` (the conclusion of the proved `cover_7_of_inputs`).
`Plan.lean` proves `visible_gap_78_of_inputs` by applying `visible_gap_78_of_parts` to the
fields of `Inputs`.

Lean-checked, conditional on the five hypotheses above (and the cover).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (recordLog leaves adjacentPairs edgeFreeQuadruples leaf_census)

noncomputable section

set_option exponentiation.threshold 1024

/- ## The hypotheses, copied from `Plan.lean` -/

/-- The statement of `indep_tail` (brief B1). -/
def IndepTail : Prop :=
  ∀ {Ω U : Finset ℕ} (_hU : U ⊆ Ω) (G : SimpleGraph ℕ) (p : unitInterval)
    (_hp0 : 0 < (p : ℝ)) (_hp1 : (p : ℝ) < 1) {y : ℝ} (_hy : 1 < y) (t : ℝ),
    let q := 1 - (p : ℝ)
    let A := 1 - q + q * y
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * y
    (deletionLaw Ω p).real
        {ω | t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      y ^ (-t) * (A ^ 2 / B) ^ (G.induce (U : Set ℕ)).indepNum * (B / A) ^ U.card

/-- The hypothesis `IndepTail` holds: it is the accepted `indep_tail` (brief B1,
`IndepTail.lean`). -/
theorem indepTail_holds : IndepTail := fun hU G p hp0 hp1 _ hy t =>
  indep_tail hU G p hp0 hp1 hy t

/-- The statement of `refined_count` (brief B2). -/
def RefinedCount : Prop :=
  ∀ {M : ℕ} {C : Finset ℕ} (_hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (_hn : (C.card : ℝ) ≤ 2 * Real.sqrt M),
    ((leaves C (level532 (Real.sqrt M))).card : ℝ) ≤ Real.exp (refinedLog (Real.sqrt M))

/-- The statement of `refined_leaf` (brief B2). -/
def RefinedLeaf : Prop :=
  ∀ {M : ℕ} {C I : Finset ℕ} (_hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (_hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) (_hI : I ⊆ C) (_hsid : IsSidon (I : Set ℕ)),
    let L := (follow C (level532 (Real.sqrt M)) I).1.leaf
    L ∈ leaves C (level532 (Real.sqrt M)) ∧ L.follows I ∧
      L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
      (L.fixed.card : ℝ) ≤ 64 * Real.sqrt M ^ (27 / 32 : ℝ)

/-- The statement of `graph_size_96` (brief B3). -/
def GraphSize96 : Prop :=
  ∀ {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (_hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (_hU : U ⊆ host M)
    (_hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (_hedges : ((adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (_hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    {lam : ℝ} (_hlam0 : 4 / 10 ^ 6 ≤ lam) (_hlam1 : lam ≤ 1 / 100)
    (_hα : (1 - lam) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum),
    (U.card : ℝ) < (1 + 96 * lam) * Real.sqrt M

/-- The statement of `pair_tail_78` (brief B4). -/
def PairTail78 : Prop :=
  ∀ {M : ℕ} (_hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) {α n : ℕ}
    (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (_hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (_hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M),
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M tau + recordLog (Real.sqrt M) + refinedLog (Real.sqrt M)) *
      (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4

/-- The hypothesis `PairTail78` holds: it is the accepted `pair_tail_78` (brief B4,
`Parameters.lean`). -/
theorem pairTail78_holds : PairTail78 := fun hm _ _ hα hn hsize =>
  pair_tail_78 hm hα hn hsize

/- ## Graph facts -/

/-- An independent finite set of `G` inside `V` is at most the independence number of `G[V]`. -/
theorem card_le_indepNum_induce {G : SimpleGraph ℕ} {V J : Finset ℕ} (hJ : J ⊆ V)
    (hind : G.IsIndepSet (J : Set ℕ)) : J.card ≤ (G.induce (V : Set ℕ)).indepNum := by
  classical
  let J' : Finset (V : Set ℕ) := J.subtype (· ∈ (V : Set ℕ))
  have hcard : J'.card = J.card := by
    rw [card_subtype]
    congr 1
    exact filter_true_of_mem fun x hx => mem_coe.mpr (hJ hx)
  have hJ' : (G.induce (V : Set ℕ)).IsIndepSet (J' : Set (V : Set ℕ)) := by
    intro a ha b hb hab
    have ha' : (a : ℕ) ∈ J := by simpa [J'] using ha
    have hb' : (b : ℕ) ∈ J := by simpa [J'] using hb
    have hne : (a : ℕ) ≠ b := fun h => hab (Subtype.ext h)
    simpa using hind ha' hb' hne
  rw [← hcard]
  exact hJ'.card_le_indepNum

/-- Some independent finite set of `G` inside `V` has `α(G[V])` elements. -/
theorem exists_indep_card_eq (G : SimpleGraph ℕ) (V : Finset ℕ) :
    ∃ J ⊆ V, G.IsIndepSet (J : Set ℕ) ∧ J.card = (G.induce (V : Set ℕ)).indepNum := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (V : Set ℕ)).exists_isNIndepSet_indepNum
  refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, by rw [card_map, hs.card_eq]⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact mem_coe.mp y.2
  · intro a ha b hb hab
    simp only [coe_map, Set.mem_image, mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    have hne : a' ≠ b' := fun h => hab (by rw [h])
    simpa using hs.isIndepSet ha' hb' hne

/- ## Arithmetic of the level `⌈m^(5/32)⌉` -/

theorem rpow_ge_of_ge {m : ℝ} (hm : (2 : ℝ) ^ 32 ≤ m) (k : ℕ) :
    (2 : ℝ) ^ k ≤ m ^ ((k : ℝ) / 32) := by
  have h := Real.rpow_le_rpow (by positivity) hm (by positivity : (0 : ℝ) ≤ (k : ℝ) / 32)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
  have he : ((32 : ℕ) : ℝ) * ((k : ℝ) / 32) = (k : ℕ) := by push_cast; ring
  rwa [he, Real.rpow_natCast] at h

/-- `3 ≤ ⌈m^(5/32)⌉` and `⌈m^(5/32)⌉ ≤ 2 m^(5/32)`. -/
theorem level532_bounds {m : ℝ} (hm : (2 : ℝ) ^ 32 ≤ m) :
    3 ≤ level532 m ∧ (level532 m : ℝ) ≤ 2 * m ^ (5 / 32 : ℝ) := by
  have h5 := rpow_ge_of_ge hm 5
  norm_num at h5
  constructor
  · have h := Nat.le_ceil (m ^ (5 / 32 : ℝ))
    have h3 : (3 : ℝ) ≤ (level532 m : ℝ) := by unfold level532; linarith
    exact_mod_cast h3
  · have := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ m) (5 / 32 : ℝ))
    unfold level532
    linarith

/-- Step 4 of the plan: the independence number of the live graph from the quadruple count
of `leaf_census`, by the accepted interval lemma `card_le_of_few_additiveQuadruples`. -/
theorem indepNum_le_of_quads {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 32 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2)) :
    ((G.induce (U : Set ℕ)).indepNum : ℝ) ≤
      (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M := by
  classical
  obtain ⟨J, hJU, hind, hcard⟩ := exists_indep_card_eq G U
  rw [← hcard]
  apply card_le_of_few_additiveQuadruples (hJU.trans hU)
  set m := Real.sqrt M with hmdef
  have hpos : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hsub : additiveQuadruples J ⊆ edgeFreeQuadruples G U := by
    rintro ⟨a, b, c, f⟩ hq
    have hq' := mem_additiveQuadruples.mp hq
    unfold edgeFreeQuadruples
    rw [mem_filter]
    refine ⟨mem_additiveQuadruples.mpr ⟨hJU hq'.1, hJU hq'.2.1, hJU hq'.2.2.1,
      hJU hq'.2.2.2.1, hq'.2.2.2.2⟩, ?_⟩
    apply hind.mono
    intro x hx
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_coe.mpr hq'.1
    · exact mem_coe.mpr hq'.2.1
    · exact mem_coe.mpr hq'.2.2.1
    · exact mem_coe.mpr hq'.2.2.2.1
  have hQ : ((additiveQuadruples J).card : ℝ) ≤ (edgeFreeQuadruples G U).card := by
    exact_mod_cast card_le_card hsub
  have hJ : (J.card : ℝ) ≤ 2 * m := le_trans (by exact_mod_cast card_le_card hJU) hn
  obtain ⟨_, hl⟩ := level532_bounds hm
  set a := m ^ (5 / 32 : ℝ) with hadef
  set l := level532 m
  have ha : 32 ≤ a := by have := rpow_ge_of_ge hm 5; norm_num at this; exact this
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hl3 : (l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 2 ≤ 9 * a ^ 3 := by
    have h1 : (l : ℝ) ^ 3 ≤ (2 * a) ^ 3 := pow_le_pow_left₀ hl0 hl 3
    have h2 : (l : ℝ) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    nlinarith [sq_nonneg a]
  have hr : (2 : ℝ) ^ 9 ≤ m ^ (9 / 32 : ℝ) := by
    have := rpow_ge_of_ge hm 9; norm_num at this ⊢; exact this
  have hid : m ^ (7 / 4 : ℝ) = m * a ^ 3 * m ^ (9 / 32 : ℝ) := by
    have h3 : a ^ 3 = m ^ (15 / 32 : ℝ) := by
      rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
    rw [h3, ← Real.rpow_one_add' hpos.le (by norm_num), ← Real.rpow_add hpos]
    norm_num
  rw [hid]
  have hX : m ≤ m * a ^ 3 := le_mul_of_one_le_right hpos.le (one_le_pow₀ (by linarith))
  have hX0 : 0 ≤ m * a ^ 3 := by positivity
  have hQ' : 4 * ((additiveQuadruples J).card : ℝ) ≤ 18 * (m * a ^ 3) := by
    nlinarith [mul_le_mul_of_nonneg_left hl3 (by linarith : (0 : ℝ) ≤ 2 * m)]
  nlinarith [mul_le_mul_of_nonneg_left hr hX0]

/- ## The host `M = ⌊N/(1 − δ − η)⌋` and the short event -/

/-- The floor uses `1 − δ − η`. The last bound supplies the deviation for the accepted upper
Hoeffding tail on the full host. -/
theorem host78_bounds (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host78 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 360 ≤ Real.sqrt M ∧
      (1 - tau) * Real.sqrt M < (77 / 78 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  let M := host78 N
  let keep : ℝ := 1 - (delta : ℝ) - eta
  have hu : 0 < keep := by norm_num [keep, delta, eta]
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have hfloor : (M : ℝ) ≤ N / keep := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / keep < M + 1 := Nat.lt_floor_add_one _
  have hleft := (le_div_iff₀ hu).mp hfloor
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hu).mpr
    exact mul_le_of_le_one_right hN₀.le (by norm_num [keep, delta, eta])
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hMN : M ≤ 2 * N := by
    norm_num [keep, delta, eta] at hleft
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - tau) ^ 2 < (77 / 78 : ℝ) ^ 2 * keep := by
      norm_num [tau, Erdos530Gap103.tau, keep, delta, eta]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [tau, Erdos530Gap103.tau]) (Real.sqrt_nonneg _))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((77 / 78 : ℝ) ^ 2 * keep) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (77 / 78 : ℝ) ^ 2 * (M * keep) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta : ℝ) * M + eta / 2 * N ≤ (M : ℝ) - N
    norm_num [keep, delta, eta] at hr ⊢
    linarith only [hr, hNM', hN']

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- The full-host upper tail works with excess `ηN/2` (accepted Hoeffding tail); a copy of
`short_probability_89` with `host78`. -/
theorem short_probability_78 (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host78 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host78 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host78_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have htail := (bernoulli_card_hoeffding (Ω := Ω) (B := Ω) Subset.rfl delta hN₀
    (by norm_num [eta] : 0 < eta / 2) hcap).2
  have hsmall : Real.exp (-((eta / 2) ^ 2) * N) < 1 / 4 := by
    rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [eta]
    linarith only [hN']
  refine (measureReal_mono (μ := deletionLaw Ω delta) ?_ (measure_ne_top _ _)).trans_lt
    (htail.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change (delta : ℝ) * Ω.card + (eta / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have hs : M ≤ D.card + N := by omega
  have hs' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast hs
  linarith

/- ## The large event (steps 2–6) -/

/-- Steps 2–6 of the plan: a union over the `K = 7` cover and the refined leaves of the
tails of `indep_tail`, summed by `pair_tail_78`. -/
theorem large_sidon_probability_78 (hcover : Cover7) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96) (hest : PairTail78)
    (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host78 N
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M tau)} < 1 / 4 := by
  classical
  intro M
  obtain ⟨_, _, hm, _, _⟩ := host78_bounds N hN
  set m := Real.sqrt M with hmdef
  set l := level532 m with hldef
  set k := seedSize M tau with hkdef
  set t : ℝ := (k : ℝ) - 64 * m ^ (27 / 32 : ℝ) with htdef
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm32 : (2 : ℝ) ^ 32 ≤ m := le_trans (by norm_num) hm
  have hm256 : (2 : ℝ) ^ 256 ≤ m := le_trans (by norm_num) hm
  obtain ⟨hl3, _⟩ := level532_bounds hm32
  obtain ⟨𝒞, hcountC, hsizeC, hseed⟩ := hcover (M := M) (le_trans (by norm_num) hm)
  let Ω := host M
  let μ := deletionLaw Ω delta
  let bad (L : Leaf) : Set (Mask Ω) :=
    {ω | t ≤ ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hC2 (C : Finset ℕ) (hC : C ∈ 𝒞) : (C.card : ℝ) ≤ 2 * m :=
    (hsizeC C hC).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num [tau, Erdos530Gap103.tau]) hm0)
  -- Step 5: a surviving Sidon set of size `k` lies in some refined leaf's tail event.
  have hcov : {ω | containsSidon (Ω \ deleted Ω ω) k} ⊆
      ⋃ C ∈ 𝒞, ⋃ L ∈ leaves C l, bad L := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨C, hC, hSC⟩ := hseed S (hS.trans sdiff_subset) hsid hk.ge
    obtain ⟨hL, hfol, _, _, hfix⟩ := hleaf hm256 (hC2 C hC) hSC hsid
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, _, hL, ?_⟩
    set L := (follow C l S).1.leaf
    let J := S ∩ L.live
    have hJ : J ⊆ L.live \ deleted Ω ω := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (hS (mem_inter.mp hx).1)).2⟩
    have hle := card_le_indepNum_induce hJ hfol.2
    have hSJ : S.card ≤ L.fixed.card + J.card := by
      calc S.card ≤ (L.fixed ∪ J).card := card_le_card (fun x hx => by
              rcases mem_union.mp (hfol.1 hx) with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩))
        _ ≤ _ := card_union_le _ _
    have h1 : (k : ℝ) ≤ L.fixed.card + J.card := by rw [← hk]; exact_mod_cast hSJ
    have h2 : (J.card : ℝ) ≤
        ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ) := by
      exact_mod_cast hle
    show t ≤ _
    rw [htdef]
    linarith
  -- Steps 3–5: each leaf's tail, times the total count, is below `1/4`.
  set E := Real.exp (coverLog M tau + recordLog m + refinedLog m) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hbad (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C l) :
      E * μ.real (bad L) < 1 / 4 := by
    have hL' := hL
    simp only [leaves, mem_image, mem_filter, mem_powerset] at hL'
    obtain ⟨I, ⟨hIC, hIsid⟩, rfl⟩ := hL'
    obtain ⟨hedgesN, hquadsN⟩ := leaf_census C I l hl3 hIC hIsid
    obtain ⟨_, _, hsub, _, _⟩ := hleaf hm256 (hC2 C hC) hIC hIsid
    set s := (follow C l I).1
    have hUC : s.live ⊆ C := fun x hx => hsub (mem_union_right _ hx)
    have hUhost : s.live ⊆ host M := hUC.trans (hsizeC C hC).1
    have hUC' : (s.live.card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hUC
    have hU2 : (s.live.card : ℝ) ≤ 2 * m := hUC'.trans (hC2 C hC)
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hedges : ((adjacentPairs s.leaf.graph s.live).card : ℝ) ≤ 2 * m * l := by
      have h : ((adjacentPairs s.leaf.graph s.live).card : ℝ) ≤ C.card * l := by
        exact_mod_cast hedgesN
      exact h.trans (mul_le_mul_of_nonneg_right (hC2 C hC) hl0)
    have hquads : 4 * ((edgeFreeQuadruples s.leaf.graph s.live).card : ℝ) ≤
        2 * m * ((l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 2) := by
      have h : 4 * ((edgeFreeQuadruples s.leaf.graph s.live).card : ℝ) ≤
          C.card * ((l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 2) := by
        exact_mod_cast hquadsN
      exact h.trans (mul_le_mul_of_nonneg_right (hC2 C hC) (by positivity))
    have hα := indepNum_le_of_quads hm32 hUhost hU2 hquads
    have hn : (s.live.card : ℝ) ≤ (1 + K * tau) * m := by
      have := (hsizeC C hC).2
      unfold K
      linarith
    have hsz : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
        (1 - lam) * m ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) →
        (s.live.card : ℝ) < (1 + 96 * lam) * m := fun lam h0 h1 h2 =>
      hsize hm256 hUhost hU2 hedges hquads h0 h1 h2
    have hpt := hest hm hα hn hsz
    have htl := htail hUhost s.leaf.graph delta (by norm_num [delta]) (by norm_num [delta])
      (by norm_num [tilt] : (1 : ℝ) < tilt) t
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htl hE.le) hpt
  -- Step 6: the union bound.
  let c : ℝ := 1 / 4 / E
  have hc0 : 0 ≤ c := by positivity
  have hbc (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C l) :
      μ.real (bad L) < c := by
    rw [lt_div_iff₀ hE, mul_comm]
    exact hbad C hC L hL
  have hsum : ∑ C ∈ 𝒞, ∑ L ∈ leaves C l, μ.real (bad L) < 1 / 4 := by
    by_cases hne : ∃ C ∈ 𝒞, (leaves C l).Nonempty
    · calc
        _ < ∑ C ∈ 𝒞, ∑ _L ∈ leaves C l, c := by
          obtain ⟨C₀, hC₀, hL₀⟩ := hne
          exact sum_lt_sum (fun C hC => sum_le_sum fun L hL => (hbc C hC L hL).le)
            ⟨C₀, hC₀, sum_lt_sum_of_nonempty hL₀ fun L hL => hbc C₀ hC₀ L hL⟩
        _ = ∑ C ∈ 𝒞, ((leaves C l).card : ℝ) * c := by simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ _C ∈ 𝒞, Real.exp (refinedLog m) * c :=
          sum_le_sum fun C hC => mul_le_mul_of_nonneg_right (hcount hm256 (hC2 C hC)) hc0
        _ = (𝒞.card : ℝ) * (Real.exp (refinedLog m) * c) := by simp [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (coverLog M tau + recordLog m) * (Real.exp (refinedLog m) * c) :=
          mul_le_mul_of_nonneg_right hcountC (by positivity)
        _ = 1 / 4 := by
          have : E = Real.exp (coverLog M tau + recordLog m) * Real.exp (refinedLog m) := by
            rw [hEdef, ← Real.exp_add]
          simp only [c]
          rw [this]
          field_simp
    · simp only [not_exists, not_and, not_nonempty_iff_eq_empty] at hne
      have h0 : ∑ C ∈ 𝒞, ∑ L ∈ leaves C l, μ.real (bad L) = 0 :=
        sum_eq_zero fun C hC => by rw [hne C hC]; simp
      rw [h0]
      norm_num
  calc
    _ ≤ μ.real (⋃ C ∈ 𝒞, ⋃ L ∈ leaves C l, bad L) := measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ C ∈ 𝒞, μ.real (⋃ L ∈ leaves C l, bad L) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ C ∈ 𝒞, ∑ L ∈ leaves C l, μ.real (bad L) :=
      sum_le_sum fun C _ => measureReal_biUnion_finset_le _ _
    _ < 1 / 4 := hsum

/- ## The target (step 7) -/

/-- **Brief B5.** The assembly of `visible_gap_78_of_inputs`: from the cover and the five
stage-2 statements, `ℓ(N) < (77/78)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_78_of_parts (hcover : Cover7) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96) (hest : PairTail78)
    (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N := by
  let Ω := host (host78 N)
  let μ := deletionLaw Ω delta
  let k := seedSize (host78 N) tau
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge : μ.real large < 1 / 4 :=
    large_sidon_probability_78 hcover htail hcount hleaf hsize hest N hN
  have hshort : μ.real short < 1 / 4 := short_probability_78 N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge, hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host78_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h


/-- `visible_gap_78_of_parts` with the accepted B1 (`indep_tail`) and B4 (`pair_tail_78`)
discharged: what remains is the cover and B2, B3. -/
theorem visible_gap_78_of_cover_count_leaf_size (hcover : Cover7) (hcount : RefinedCount)
    (hleaf : RefinedLeaf) (hsize : GraphSize96) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N :=
  visible_gap_78_of_parts hcover indepTail_holds hcount hleaf hsize pairTail78_holds N hN

end

end ErdosSwarm.Erdos530Gap78
