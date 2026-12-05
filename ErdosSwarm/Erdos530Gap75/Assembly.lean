import ErdosSwarm.Erdos530Gap75.Data
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# The assembly of the 74/75 bound at `N ≥ 2^720` (brief B5′)

`Erdos530Gap75/PLAN.md`, "How the lemmas imply the target", stage 2: the assembly of
`Erdos530Gap78/Assembly.lean` (l. 212–450) with the cover width `1 + Kτ`, `K = 2999/500`,
`δ = 0.03596`, the host `M = ⌊N/(1 − δ − η)⌋` and `(31/32)² < (1 − δ − η)(74/75)²`.

The cover (`Cover75`) and the pair tail (`PairTail75`) enter
`visible_gap_75_720_of_parts` as hypotheses, with the statements of `Data.lean`; the other
four hypotheses are the statements of `Erdos530Gap78/Assembly.lean`, which are proved there
and in `Main78.lean`. The graph facts and the level arithmetic of that file
(`card_le_indepNum_induce`, `level532_bounds`, `indepNum_le_of_quads`) are used unchanged.

Two steps are stated more generally than in the 77/78 file, so that the assembly at
`N ≥ 2^512` (brief C8, `visible_gap_75_of_parts`, also proved here) uses them as they are:

* `host75_bounds` and `short_probability_75` hold for `N ≥ 2^512`;
* `large_sidon_probability_of_cover` takes any family `𝒞` of containers of width `1 + Kτ`
  with `|𝒞| ≤ exp(logCount)` and a pair tail for that `logCount`, at `√M ≥ 2^256`.

Lean-checked, conditional on the six hypotheses of `visible_gap_75_720_of_parts`
(respectively of `visible_gap_75_of_parts`); the cover and pair-tail hypotheses are not
proved here.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (tau recordLog leaves adjacentPairs edgeFreeQuadruples
  leaf_census)
open ErdosSwarm.Erdos530Gap78 (IndepTail RefinedCount RefinedLeaf GraphSize96 tilt refinedLog
  level532 level532_bounds indepNum_le_of_quads card_le_indepNum_induce)

noncomputable section

set_option exponentiation.threshold 1024

/- ## The host `M = ⌊N/(1 − δ − η)⌋` and the short event -/

/-- `M = ⌊N/(1 − δ − η)⌋`, with `δ = 0.03596` and `η = 10⁻⁹`. -/
def host75 (N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (delta : ℝ) - eta)⌋₊

/-- The floor uses `1 − δ − η`, and `(31/32)² < (1 − δ − η)(74/75)²`. The last bound supplies
the deviation for the accepted upper Hoeffding tail on the full host. -/
theorem host75_bounds (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    let M := host75 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 256 ≤ Real.sqrt M ∧
      (1 - tau) * Real.sqrt M < (74 / 75 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  let M := host75 N
  let keep : ℝ := 1 - (delta : ℝ) - eta
  have hu : 0 < keep := by norm_num [keep, delta, eta]
  have hN' : (2 : ℝ) ^ 512 ≤ N := by exact_mod_cast hN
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
  have hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - tau) ^ 2 < (74 / 75 : ℝ) ^ 2 * keep := by
      norm_num [tau, keep, delta, eta]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [tau]) (Real.sqrt_nonneg _))
      (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((74 / 75 : ℝ) ^ 2 * keep) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (74 / 75 : ℝ) ^ 2 * (M * keep) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta : ℝ) * M + eta / 2 * N ≤ (M : ℝ) - N
    norm_num [keep, delta, eta] at hr ⊢
    linarith only [hr, hNM', hN']

/-- For `N ≥ 2^720` the host has `√M ≥ 2^360`, the range of `PairTail75`. -/
theorem host75_sqrt_ge (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (2 : ℝ) ^ 360 ≤ Real.sqrt (host75 N) := by
  obtain ⟨hNM, _⟩ := host75_bounds N (le_trans (by norm_num) hN)
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hNM' : (N : ℝ) ≤ (host75 N : ℕ) := by exact_mod_cast hNM
  apply Real.le_sqrt_of_sq_le
  rw [← pow_mul]
  exact hN'.trans hNM'

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- The full-host upper tail works with excess `ηN/2` (accepted Hoeffding tail); a copy of
`Erdos530Gap78.short_probability_78` with `host75`. -/
theorem short_probability_75 (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    let M := host75 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host75 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host75_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 512 ≤ N := by exact_mod_cast hN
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

/-- Steps 2–6 of the plan, for any cover by containers of width `1 + Kτ`: a union over the
family `𝒞` and the refined leaves of the tails of `indep_tail`, summed by a pair tail for
the count `exp(logCount)` of `𝒞`. `Erdos530Gap78.large_sidon_probability_78` with `K`, `δ`
of this row; the cover and its log count are parameters, and `√M ≥ 2^256` suffices. -/
theorem large_sidon_probability_of_cover (htail : IndepTail) (hcount : RefinedCount)
    (hleaf : RefinedLeaf) (hsize : GraphSize96) {M : ℕ}
    (hm256 : (2 : ℝ) ^ 256 ≤ Real.sqrt M) {𝒞 : Finset (Finset ℕ)} {logCount : ℝ}
    (hcountC : (𝒞.card : ℝ) ≤ Real.exp logCount)
    (hsizeC : ∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (hseed : ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C)
    (hest : ∀ {α n : ℕ}
      (_hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
      (_hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
      (_hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
        (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M),
      let q := 1 - (delta : ℝ)
      let A := 1 - q + q * tilt
      let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
      Real.exp (logCount + refinedLog (Real.sqrt M)) *
        (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
          (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M tau)} < 1 / 4 := by
  classical
  set m := Real.sqrt M with hmdef
  set l := level532 m with hldef
  set k := seedSize M tau with hkdef
  set t : ℝ := (k : ℝ) - 64 * m ^ (27 / 32 : ℝ) with htdef
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm32 : (2 : ℝ) ^ 32 ≤ m := le_trans (by norm_num) hm256
  obtain ⟨hl3, _⟩ := level532_bounds hm32
  let Ω := host M
  let μ := deletionLaw Ω delta
  let bad (L : Leaf) : Set (Mask Ω) :=
    {ω | t ≤ ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  have hC2 (C : Finset ℕ) (hC : C ∈ 𝒞) : (C.card : ℝ) ≤ 2 * m :=
    (hsizeC C hC).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num [K, tau]) hm0)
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
  set E := Real.exp (logCount + refinedLog m) with hEdef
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
    have hn : (s.live.card : ℝ) ≤ (1 + K * tau) * m := hUC'.trans (hsizeC C hC).2
    have hsz : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
        (1 - lam) * m ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) →
        (s.live.card : ℝ) < (1 + 96 * lam) * m := fun lam h0 h1 h2 =>
      hsize hm256 hUhost hU2 hedges hquads h0 h1 h2
    have hpt := hest hα hn hsz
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
        _ ≤ Real.exp logCount * (Real.exp (refinedLog m) * c) :=
          mul_le_mul_of_nonneg_right hcountC (by positivity)
        _ = 1 / 4 := by
          have : E = Real.exp logCount * Real.exp (refinedLog m) := by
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

/-- Step 7 of the plan: if a surviving host contains a Sidon set of `seedSize M τ` elements
with probability below `1/4`, then `ℓ(N) < (74/75)·√N`. Holds for `N ≥ 2^512`. -/
theorem visible_gap_75_of_large (N : ℕ) (hN : 2 ^ 512 ≤ N)
    (hlarge : (deletionLaw (host (host75 N)) delta).real
      {ω | containsSidon (host (host75 N) \ deleted (host (host75 N)) ω)
        (seedSize (host75 N) tau)} < 1 / 4) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  let Ω := host (host75 N)
  let μ := deletionLaw Ω delta
  let k := seedSize (host75 N) tau
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge' : μ.real large < 1 / 4 := hlarge
  have hshort : μ.real short < 1 / 4 := short_probability_75 N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge', hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host75_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h

/-- **Brief B5′.** The assembly of the milestone: from the `K = 5.998` cover and the five
stage-2 statements, `ℓ(N) < (74/75)·√N` for every `N ≥ 2^720`. -/
theorem visible_gap_75_720_of_parts (hcover : Cover75) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96) (hest : PairTail75)
    (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  have hm := host75_sqrt_ge N hN
  obtain ⟨𝒞, hcountC, hsizeC, hseed⟩ :=
    hcover (M := host75 N) (le_trans (by norm_num) hm)
  exact visible_gap_75_of_large N (le_trans (by norm_num) hN)
    (large_sidon_probability_of_cover htail hcount hleaf hsize (le_trans (by norm_num) hm)
      hcountC hsizeC hseed fun hα hn hsz => hest hm hα hn hsz)

/-- **Brief C8.** The same assembly at `N ≥ 2^512`, from the three-pass cover
(`Cover75At512`, count `exp(outerRate·m)`) and its pair tail. -/
theorem visible_gap_75_of_parts (hcover : Cover75At512) (htail : IndepTail)
    (hcount : RefinedCount) (hleaf : RefinedLeaf) (hsize : GraphSize96)
    (hest : PairTail75At512) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (74 / 75) * Real.sqrt N := by
  obtain ⟨_, _, hm, _, _⟩ := host75_bounds N hN
  obtain ⟨𝒞, hcountC, hsizeC, hseed⟩ := hcover (M := host75 N) hm
  exact visible_gap_75_of_large N hN
    (large_sidon_probability_of_cover htail hcount hleaf hsize hm hcountC hsizeC hseed
      fun hα hn hsz => hest hm hα hn hsz)

end

end ErdosSwarm.Erdos530Gap75
