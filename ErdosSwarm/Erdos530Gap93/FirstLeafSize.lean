import ErdosSwarm.Erdos530Gap93.Rows
import ErdosSwarm.Erdos530Gap.RefinementPath
import ErdosSwarm.Erdos530Gap103.Recorded
import ErdosSwarm.Erdos530Gap94.OuterLeafSize
import ErdosSwarm.Erdos530Gap96.LeafDegree
import ErdosSwarm.Erdos530Gap96.Progressions

/-!
# The first leaf size for the 93/100 row of Erdős #530

Brief C1 of `PLAN.md`, with the statement of `Plan.lean`. Run the ordinary five rules at
`L₁ = firstLevel` on a container of size at most `193 m`. Gap103's record bound at density
`ρ = 18/L₁` gives `|F₁| ≤ f₁ m`, so by C0 (`κ - f₁ ≥ 43/50`) at least `43m/50` target points
stay live. If `|F ∪ U| ≥ A m`, take `S` of `⌈43m/50⌉` live target points and `B` of `⌈m⌉`
other live points, and pack on `U = S ∪ B` (P4 with `K = J = 2`, `H = 3√m`). The ordinary
census on the subset `U` (`subset_census`, a filtered `terminal_quadruple_bound`) gives
`4 Q₄ ≤ |U| (L₁³ + 8 L₁²)` and `P₃² ≤ 39 (2m)³ L₁`. The Sidon seed has `V = 0`, and the loss
of P4 then gives `e₀ = |S| + 2D ≤ ξ² M` directly at `m ≥ 2^166` (the rational row `E₁ < ξ²`
of C0 is not needed). G2 at `θ = ξ` bounds the groups by `(5/2)((1 + ξ) m - |S|)`, since
`√2 - 1 ≥ 2/5`. Its second inequality gives `T(x, b') ≤ 2 + ξ²` with `x ≥ 43/50`, `b' ≥ 1`,
while `T(x, b') ≥ T(43/50, 1) > 2 + ξ²`; this last comparison (the first exclusion of G2′) is
checked inline. Hence `|F ∪ U| < A m`.
Source: `experiments/erdos530/upper-slope2/NOTES.md` §5 (first refinement).
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap.Refinement.Accounting
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)
open ErdosSwarm.Erdos530Gap96 (progCount progCount_sq_le)

open scoped Classical

noncomputable section

/-- Passing from increasing quadruples to their supports preserves the independent ones. -/
theorem card_edgeFreeQuadruples_eq_filter_quads (G : SimpleGraph ℕ) (U : Finset ℕ) :
    (edgeFreeQuadruples G U).card =
      ((quads U).filter fun q : Finset ℕ => G.IsIndepSet (q : Set ℕ)).card := by
  classical
  rw [quads, filter_image]
  exact (card_image_of_injOn ((injOn_of_card_image_eq (card_quads U)).mono
    (filter_subset _ _))).symm

/-- Each independent quadruple in `U` is active or extends one of its stored triples.
The two vertex degree bounds are applied only to faces contained in `U`. -/
theorem subset_quadruple_bound_of_degrees {s : State} {dA dT : ℕ}
    (he : Uniform s.edges s.live 2) (ht : Uniform s.triples s.live 3)
    (ha : Bounded (active s) 1 dA) (htd : Bounded s.triples 1 dT)
    {U : Finset ℕ} (hU : U ⊆ s.live) {F : Faces} (hF : F ⊆ quads U)
    (hind : ∀ q ∈ F, s.leaf.graph.IsIndepSet (q : Set ℕ)) :
    4 * F.card ≤ U.card * (dA + 4 * dT) := by
  classical
  set A := (active s).filter (· ⊆ U) with hAdef
  set T := s.triples.filter (· ⊆ U) with hTdef
  have cover : F ⊆ A ∪ T.biUnion (incident (quads U)) := by
    intro q hq
    have hqU : q ⊆ U := ((quads_uniform U) q (hF hq)).1
    by_cases h : ∃ t ∈ s.triples, t ⊆ q
    · obtain ⟨t, ht, htq⟩ := h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨t, mem_filter.mpr ⟨ht, htq.trans hqU⟩, mem_filter.mpr ⟨hF hq, htq⟩⟩)
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨quads_mono hU (hF hq), ?_⟩, hqU⟩)
      intro u hu huq
      rcases mem_union.mp hu with hue | hut
      · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (he u hue).2
        exact hind q hq (huq (mem_insert_self _ _)) (huq (mem_insert_of_mem (mem_singleton_self _)))
          hxy ⟨hxy, hue⟩
      · exact h ⟨u, hut, huq⟩
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hd : (T.biUnion (incident (quads U))).card ≤ T.card * 3 := calc
    _ ≤ ∑ p ∈ T, (incident (quads U) p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ T, 3 := sum_le_sum fun t h => quads_triple_degree U t (ht t (mem_filter.mp h).1).2
    _ = _ := by simp
  have hAu : Uniform A U 4 := fun t ht =>
    ⟨(mem_filter.mp ht).2, ((quads_uniform s.live) t (active_sub s (mem_filter.mp ht).1)).2⟩
  have hTu : Uniform T U 3 := fun t h => ⟨(mem_filter.mp h).2, (ht t (mem_filter.mp h).1).2⟩
  have hA := card_mul_width_le hAu (ha.subfamily (filter_subset _ _))
  have hT := card_mul_width_le hTu (htd.subfamily (filter_subset _ _))
  nlinarith only [hc, hd, hA, hT]

/-- The ordinary terminal refinement specializes the two degree bounds to `l³` and `2l²`. -/
theorem subset_quadruple_bound {s : State} {l : ℕ} (hs : Invariant s l)
    (stop : query s l = none) {U : Finset ℕ} (hU : U ⊆ s.live) {F : Faces} (hF : F ⊆ quads U)
    (hind : ∀ q ∈ F, s.leaf.graph.IsIndepSet (q : Set ℕ)) :
    4 * F.card ≤ U.card * (l ^ 3 + 8 * l ^ 2) := by
  have sel : Selection s l none := stop ▸ selection hs
  have ha : Bounded (active s) 1 (l ^ 3) := by cases sel with | stop h => exact h
  simpa only [← Nat.mul_assoc] using
    subset_quadruple_bound_of_degrees hs.edges hs.triples ha hs.tripleDeg hU hF hind

/-- The census of `Gap103.leaf_census` on a subset `U` of the terminal live set: degrees
inside `U` are at most `l`, and `4 Q₄(U) ≤ |U| (l³ + 8 l²)`. -/
theorem subset_census (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) {U : Finset ℕ}
    (hU : U ⊆ (follow C l I).1.live) :
    let s := (follow C l I).1
    (∀ v ∈ U, (U.filter (s.leaf.graph.Adj v)).card ≤ l) ∧
      4 * (edgeFreeQuadruples s.leaf.graph U).card ≤ U.card * (l ^ 3 + 8 * l ^ 2) := by
  classical
  let s := (follow C l I).1
  obtain ⟨hs, _, stop, _⟩ := follow_terminal_bounds C I l hl
  have he : Bounded s.edges 1 l := edge_degree_of_query_eq_none hs stop
  refine ⟨fun x _ => ?_, ?_⟩
  · apply le_trans _ (he {x} (card_singleton x))
    apply card_le_card_of_injOn (fun y => {y, x})
    · intro y hy
      have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨by simpa only [pair_comm y x] using hxy.2, by simp⟩
    · intro y hy z _ heq
      have hxy : s.leaf.graph.Adj x y := (mem_filter.mp hy).2
      exact (insert_inj (notMem_singleton.mpr hxy.1.symm)).mp heq
  · rw [card_edgeFreeQuadruples_eq_filter_quads]
    exact subset_quadruple_bound hs stop hU (filter_subset _ _) fun _ h => (mem_filter.mp h).2

/-- A Sidon set repeats no positive difference, so its seed excess is zero. -/
theorem excess_eq_zero_of_sidon (M : ℕ) {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) :
    excess M S = 0 := by
  unfold excess
  refine sum_eq_zero fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have h1 : Erdos530Gap96.diffCount S d ≤ 1 := by
    unfold Erdos530Gap96.diffCount
    rw [card_le_one]
    intro p hp r hr
    simp only [mem_filter, mem_product] at hp hr
    rcases hs p.1 (mem_coe.2 hp.1.1) r.1 (mem_coe.2 hr.1.1) r.2 (mem_coe.2 hr.1.2)
      p.2 (mem_coe.2 hp.1.2) (by omega) with h | h
    · exact Prod.ext h.1 h.2.symm
    · omega
  rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero]

/-- Gap94's progression count with a cap (`Census.lean`), for any `U` with these counts. -/
private theorem prog_sq_le_cap {M L : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ} {cap : ℝ}
    (hU : U ⊆ host M) (hn : (U.card : ℝ) ≤ cap) (hL : 1 ≤ (L : ℝ))
    (hscale : 16 * (L : ℝ) ^ 2 ≤ cap)
    (he : ((adjacentPairs G U).card : ℝ) ≤ cap * L)
    (hq : ((edgeFreeQuadruples G U).card : ℝ) ≤ cap * (L : ℝ) ^ 3) :
    (progCount U : ℝ) ^ 2 ≤ 39 * cap ^ 3 * L := by
  have hcap : 0 ≤ cap := (Nat.cast_nonneg _).trans hn
  have hall : ((additiveQuadruples U).card : ℝ) ≤
      cap * (L : ℝ) ^ 3 + 3 * (cap * L * cap) := calc
    _ ≤ (edgeFreeQuadruples G U).card + 3 * ((adjacentPairs G U).card * (U.card : ℝ)) := by
      exact_mod_cast Erdos530Gap78.card_additiveQuadruples_le_edgeFree_add G U
    _ ≤ _ := by gcongr
  have hbudget : 2 * cap + 4 + 12 * (L : ℝ) ^ 3 ≤ 3 * (cap * L) := by
    nlinarith only [one_le_pow₀ hL (n := 3), le_mul_of_one_le_right hcap hL,
      mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg L)]
  calc
    (progCount U : ℝ) ^ 2 ≤ (U.card : ℝ) *
        (2 * (U.card : ℝ) ^ 2 + 4 * U.card + 12 * (additiveQuadruples U).card) := by
      exact_mod_cast progCount_sq_le hU
    _ ≤ cap * (2 * cap ^ 2 + 4 * cap + 12 * (cap * (L : ℝ) ^ 3 + 3 * (cap * L * cap))) := by
      gcongr
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hbudget (sq_nonneg cap)]

/-- C1. The first refinement leaves fewer than `A m` points for a large Sidon target. -/
theorem first_leaf_size (_hp : IncidencePacking) (_hg : GroupWindow)
    (_hx : type_of% @group_exclusion) (_he : type_of% @first_error) : FirstLeafSize := by
  intro M hm C I hC hCcard hIC hsid hI P
  obtain ⟨-, -, hκf⟩ := _he
  have h3 : 3 ≤ firstLevel := by norm_num [firstLevel]
  have hL : (firstLevel : ℝ) = 27 * 2 ^ 43 := by norm_num [firstLevel]
  -- The scale: `m = √M ≥ 2^166` and `t = √m ≥ 2^83`.
  have hm0 : (2 : ℝ) ^ 166 ≤ m M := hm
  have hmpos : 0 < m M := lt_of_lt_of_le (by positivity) hm0
  have hm1 : (1000 : ℝ) ≤ m M := le_trans (by norm_num) hm0
  have hM : (M : ℝ) = m M ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg M)).symm
  obtain ⟨t, htt, ht0⟩ : ∃ t : ℝ, t ^ 2 = m M ∧ (2 : ℝ) ^ 83 ≤ t :=
    ⟨Real.sqrt (m M), Real.sq_sqrt hmpos.le,
      Real.le_sqrt_of_sq_le ((by norm_num : ((2 : ℝ) ^ 83) ^ 2 = 2 ^ 166).trans_le hm0)⟩
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  -- The record, the path and the census of the first leaf.
  obtain ⟨-, -, hfol, hsub, -, -⟩ := refinement_path C I firstLevel h3 hIC hsid
  replace hfol : P.follows I := hfol
  replace hsub : P.fixed ∪ P.live ⊆ C := hsub
  have hF : (P.fixed.card : ℝ) ≤ firstFrac * m M := by
    have h18 : (18 : ℝ) ≤ 18 / firstLevel * firstLevel := by rw [hL]; norm_num
    refine le_trans (Erdos530Gap103.fixed_card_le_of_level h3 h18 hIC hsid) ?_
    calc 18 / (firstLevel : ℝ) * C.card ≤ 18 / firstLevel * (193 * m M) := by gcongr
      _ = firstFrac * m M := by rw [firstFrac]; ring
  have hcen : ∀ U ⊆ P.live, (∀ v ∈ U, (U.filter (P.graph.Adj v)).card ≤ firstLevel) ∧
      4 * (edgeFreeQuadruples P.graph U).card ≤
        U.card * (firstLevel ^ 3 + 8 * firstLevel ^ 2) :=
    fun U hU => subset_census C I firstLevel h3 hU
  clear_value P
  have hf : firstFrac ≤ 1 / 1000 := by rw [firstFrac, hL]; norm_num
  have hfm : firstFrac * m M ≤ m M / 1000 := by nlinarith only [hf, hmpos]
  -- At least `43 m / 50` target points stay live.
  have hIlo : kappa * m M ≤ I.card := by
    have h1 : kappa * m M ≤ target M := calc
      kappa * m M = (1 - (1 - kappa)) * Real.sqrt M := by ring
      _ ≤ target M := Nat.le_ceil _
    exact h1.trans (by exact_mod_cast hI)
  set Y := I ∩ P.live with hY
  have hYind : P.graph.IsIndepSet (Y : Set ℕ) := hfol.2
  have hIY : (I.card : ℝ) ≤ P.fixed.card + Y.card := by
    have hsubIY : I ⊆ P.fixed ∪ Y := by
      intro a ha
      rcases mem_union.mp (hfol.1 ha) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, h⟩)
    exact_mod_cast (card_le_card hsubIY).trans (card_union_le _ _)
  have hYlo : 43 / 50 * m M ≤ Y.card := by
    nlinarith only [hIY, hIlo, hF, mul_le_mul_of_nonneg_right hκf hmpos.le]
  obtain ⟨S, hSY, hScard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hYlo)
  have hSlo : 43 / 50 * m M ≤ S.card := by rw [hScard]; exact Nat.le_ceil _
  have hShi : (S.card : ℝ) < 43 / 50 * m M + 1 := by
    rw [hScard]; exact Nat.ceil_lt_add_one (by positivity)
  have hSU : S ⊆ P.live := hSY.trans inter_subset_right
  have hSind : P.graph.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSY) hYind
  have hSsid : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsid (coe_subset.mpr (hSY.trans inter_subset_left))
  -- Suppose the leaf output has at least `A m` points; take `⌈m⌉` outsiders.
  by_contra hbig
  replace hbig := not_lt.mp hbig
  have hout : m M ≤ (P.live \ S).card := by
    have h1 : ((P.fixed ∪ P.live).card : ℝ) ≤ P.fixed.card + P.live.card := by
      exact_mod_cast card_union_le _ _
    have h2 : (P.live.card : ℝ) ≤ (P.live \ S).card + S.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    norm_num [capA] at hbig
    linarith
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hout)
  have hBlo : m M ≤ B.card := by rw [hBcard]; exact Nat.le_ceil _
  have hBhi : (B.card : ℝ) < m M + 1 := by
    rw [hBcard]; exact Nat.ceil_lt_add_one hmpos.le
  set U := S ∪ B with hU
  have hUlive : U ⊆ P.live := union_subset hSU (hBU.trans sdiff_subset)
  have hBS : Disjoint B S := disjoint_of_subset_left hBU sdiff_disjoint
  have hBUS : B ⊆ U \ S := fun b hb =>
    mem_sdiff.mpr ⟨mem_union_right _ hb, (mem_sdiff.mp (hBU hb)).2⟩
  have hUcard : (U.card : ℝ) ≤ 2 * m M := by
    have : (U.card : ℝ) ≤ S.card + B.card := by exact_mod_cast card_union_le _ _
    linarith
  obtain ⟨hdeg, hQ4⟩ := hcen U hUlive
  -- Incidence packing with `K = J = 2` and `H = 3 √m`.
  have hH : (1 : ℝ) ≤ 3 * t := by linarith [(by norm_num : (1 : ℝ) ≤ 2 ^ 83)]
  have hsep : 2 * (B.card : ℝ) * 2 / (2 - 1) ≤ (3 * t) ^ 2 := by
    rw [mul_pow, htt]; linarith
  obtain ⟨A, g, hmat, hloss⟩ := _hp (U := U) (G := P.graph) (L := firstLevel) (K := 2) (J := 2)
    (H := 3 * t) subset_union_left hSind hBUS (Erdos530Gap94.repBound_two_of_sidon hSsid)
    hdeg (by norm_num) hH hsep
  -- The census bounds on `U`.
  have hLC : P.live ⊆ host M := subset_union_right.trans (hsub.trans hC)
  have hQ : ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
      m M / 2 * ((firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2) := by
    have h4 : 4 * ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
        U.card * ((firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2) := by exact_mod_cast hQ4
    have := mul_le_mul_of_nonneg_right hUcard
      (show (0 : ℝ) ≤ (firstLevel : ℝ) ^ 3 + 8 * (firstLevel : ℝ) ^ 2 by positivity)
    linarith
  have hadj : ((adjacentPairs P.graph U).card : ℝ) ≤ 2 * m M * firstLevel := by
    have h1 : (adjacentPairs P.graph U).card ≤ U.card * firstLevel := calc
      _ = ∑ v ∈ U, (U.filter (P.graph.Adj v)).card := by
        simp only [adjacentPairs, card_eq_sum_ones, sum_filter, sum_product]
      _ ≤ ∑ _ ∈ U, firstLevel := sum_le_sum hdeg
      _ = _ := by simp
    calc ((adjacentPairs P.graph U).card : ℝ) ≤ U.card * firstLevel := by exact_mod_cast h1
      _ ≤ _ := by gcongr
  have hprog : (progCount U : ℝ) ≤ 18 * 2 ^ 24 * t ^ 3 := by
    have hP2 := prog_sq_le_cap (hUlive.trans hLC) hUcard (by rw [hL]; norm_num)
      (by rw [hL]; nlinarith only [hm0]) hadj
      (hQ.trans (by rw [hL]; nlinarith only [hmpos]))
    have h2 : 39 * (2 * m M) ^ 3 * (firstLevel : ℝ) ≤ (18 * 2 ^ 24 * t ^ 3) ^ 2 := by
      rw [← htt, hL]
      have : (0 : ℝ) ≤ (t ^ 2) ^ 3 := by positivity
      nlinarith only [this]
    exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by norm_num)).mp
      (hP2.trans h2)
  -- The error `e₀ M = |S| + 2V + 2D` is at most `ξ² M`.
  have hex := excess_eq_zero_of_sidon M hSsid
  set D : ℝ := (((B ×ˢ S) \ A).card : ℝ) with hD
  have hE : (S.card : ℝ) + 2 * excess M S + 2 * D ≤ xi ^ 2 * M := by
    rw [hex, hM, ← htt]
    have hn0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hn : (B.card : ℝ) ≤ 33 / 32 * t ^ 2 := by rw [htt]; linarith
    have hS1 : (S.card : ℝ) ≤ t ^ 2 := by rw [htt]; linarith
    have hT1 : 2 * 2 ^ 2 * (B.card : ℝ) ^ 2 * 2 / (3 * t) ≤ 6 * t ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ hn0 hn 2
      nlinarith only [this]
    have hT2 : (B.card : ℝ) * firstLevel * (1 + 300 * 2 + 2 * (3 * t)) ≤ 2 ^ 52 * t ^ 3 := by
      rw [hL]
      have h601 : (601 : ℝ) ≤ t := le_trans (by norm_num) ht0
      have h1 := mul_le_mul hn (show 1 + 300 * 2 + 2 * (3 * t) ≤ 7 * t by linarith)
        (by positivity) (by positivity)
      have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
      linarith only [h1, ht3]
    have hT4 : 100 * ((edgeFreeQuadruples P.graph U).card : ℝ) ≤
        50 * ((27 * 2 ^ 43 : ℝ) ^ 3 + 8 * (27 * 2 ^ 43) ^ 2) * t ^ 2 := by
      rw [← hL, htt]; linarith
    have hloss' : D ≤ 6 * t ^ 3 + 2 ^ 52 * t ^ 3 + 48 * (18 * 2 ^ 24 * t ^ 3) +
        50 * ((27 * 2 ^ 43 : ℝ) ^ 3 + 8 * (27 * 2 ^ 43) ^ 2) * t ^ 2 := by
      refine hloss.trans ?_
      unfold loss4
      linarith
    have h3' : 2 ^ 83 * t ^ 3 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right ht0 (show (0 : ℝ) ≤ t ^ 3 by positivity)
      linarith [show t * t ^ 3 = t ^ 4 by ring]
    have h2' : 2 ^ 166 * t ^ 2 ≤ t ^ 4 := by
      have := mul_le_mul_of_nonneg_right (htt ▸ hm0) (show (0 : ℝ) ≤ t ^ 2 by positivity)
      linarith [show t ^ 2 * t ^ 2 = t ^ 4 by ring]
    have ht3 : (0 : ℝ) ≤ t ^ 3 := by positivity
    have ht2 : (0 : ℝ) ≤ t ^ 2 := by positivity
    rw [show ((t ^ 2) ^ 2 : ℝ) = t ^ 4 by ring]
    norm_num [xi] at hloss' ⊢
    linarith
  -- G2 at `θ = ξ` bounds every group by `(5/2) ((1 + ξ) m - |S|)`.
  have hMpos : 0 < M := by
    have : (0 : ℝ) < M := by rw [hM]; positivity
    exact_mod_cast this
  obtain ⟨hg1, hg2⟩ := _hg hMpos (hSU.trans hLC) ((hBU.trans sdiff_subset).trans hLC) hBS hmat
  have hxi : (0 : ℝ) < xi := by norm_num [xi]
  have hMr : (0 : ℝ) < M := by rw [hM]; positivity
  have hgrp : ∀ τ : Bool × ℤ, ((group S B g τ).card : ℝ) ≤ 5 / 2 * ((1 + xi) * m M - S.card) := by
    intro τ
    have h1 := hg1 τ xi hxi
    have hfrac : (S.card + 2 * excess M S + 2 * D) / (xi * M) ≤ xi := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hE]
    have h2 : ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g τ).card) ^ 2 ≤
        ((1 + xi) * m M) ^ 2 := by
      calc _ ≤ (1 + xi) * M * (1 + (S.card + 2 * excess M S + 2 * D) / (xi * M)) := h1
        _ ≤ (1 + xi) * M * (1 + xi) := by gcongr
        _ = _ := by rw [hM]; ring
    have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hg0 : (0 : ℝ) ≤ (group S B g τ).card := Nat.cast_nonneg _
    have h3 := (pow_le_pow_iff_left₀ (by nlinarith only [hs2, hg0, Nat.cast_nonneg (α := ℝ) S.card])
      (by positivity) (by norm_num)).mp h2
    nlinarith only [h3, hs2, hg0]
  have h4 := hg2 _ hgrp
  -- The exclusion (2) at `x ≥ 43/50`, `b' ≥ 1`.
  rw [hex] at h4 hE
  have hX : (4.5 * 43 / 50 - 5 / 2 * (1 + xi)) * m M ≤ 4.5 * S.card - 5 / 2 * (1 + xi) * m M := by
    nlinarith only [hSlo]
  have hX0 : (0 : ℝ) ≤ 4.5 * S.card - 5 / 2 * (1 + xi) * m M := by
    refine le_trans ?_ hX
    norm_num [xi]
  have hb := mul_le_mul_of_nonneg_right hBlo hX0
  have hs := mul_le_mul hSlo hSlo (by positivity) (Nat.cast_nonneg _)
  have hXm := mul_le_mul_of_nonneg_left hX hmpos.le
  have hm2 : 0 < m M * m M := mul_pos hmpos hmpos
  rw [hM] at h4 hE
  simp only [xi] at h4 hE hXm hb
  linarith only [h4, hE, hXm, hb, hs, hm2]
end

end ErdosSwarm.Erdos530Gap93
