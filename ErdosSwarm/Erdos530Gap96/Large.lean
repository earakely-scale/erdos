import ErdosSwarm.Erdos530Gap96.Refined
import ErdosSwarm.Erdos530Gap96.LeafDegree
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# The large event of the 24/25 plan (brief T4), from the terminal width W7

`Erdos530Gap96/PLAN.md`, "How the lemmas imply the target", T4: a union over the containers
of `cover96` and their leaves at the fixed level `2^46`. The model is
`Erdos530Gap75.large_sidon_probability_of_cover`; the changes are:

* the leaf (B1, `leaf96`) records at most `recFrac · √M` vertices, so the threshold of the
  tail event is `t = seedSize − recFrac · √M`;
* a leaf with `α(G[U]) < t` contributes nothing: an induced subgraph on a subset of `U` has
  no larger independence number (`indepNum_induce_le_of_subset`);
* for the other leaves, B4 (`indepNum_le_96`) bounds `α`, the width W7 (with B3's degree bound
  `leaf_degree96` and the census `leaf_census`) gives `|U| < α + (25/2)λ√M`, `IndepTail`
  bounds the leaf, and `PairTail96` bounds the product with the number of containers (A4's
  `exp (coverLog M σ)`) and of leaves (B2's `exp (refineRate · √M)`).

W7 enters as the hypothesis `GraphWidth96`, which is the statement of `graph_width_96` in
`Plan.lean` with its binders made explicit. Lean-checked; conditional on `GraphWidth96`
(and on the cover, the tail and the pair tail, which are hypotheses of the plan's T4).
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset MeasureTheory ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement
open ErdosSwarm.Erdos530Gap103 (leaves adjacentPairs edgeFreeQuadruples leaf_census)
open ErdosSwarm.Erdos530Gap78 (IndepTail card_le_indepNum_induce exists_indep_card_eq)

noncomputable section

set_option exponentiation.threshold 1024

open scoped Classical in
/-- The statement of W7 (`graph_width_96` in `Plan.lean`), as a hypothesis. -/
def GraphWidth96 : Prop :=
  ∀ {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (_hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) (_hU : U ⊆ host M)
    (_hn : (U.card : ℝ) ≤ width * Real.sqrt M)
    (_hdeg : ∀ v ∈ U, (U.filter (G.Adj v)).card ≤ level96)
    (_hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      width * Real.sqrt M * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2))
    {lam : ℝ} (_hlam0 : 1 / 1000 ≤ lam) (_hlam1 : lam ≤ sigma)
    (_hα : (1 - lam - recFrac) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum),
    (U.card : ℝ) < (G.induce (U : Set ℕ)).indepNum + 25 / 2 * lam * Real.sqrt M

/-- An induced subgraph on a subset has no larger independence number. -/
theorem indepNum_induce_le_of_subset (G : SimpleGraph ℕ) {V W : Finset ℕ} (h : V ⊆ W) :
    (G.induce (V : Set ℕ)).indepNum ≤ (G.induce (W : Set ℕ)).indepNum := by
  obtain ⟨J, hJV, hind, hcard⟩ := exists_indep_card_eq G V
  rw [← hcard]
  exact card_le_indepNum_induce (hJV.trans h) hind

/-- **T4**, conditional on W7: the probability that the surviving host contains a Sidon set
of `seedSize M σ` elements is below `1/4`. -/
theorem large_sidon_probability_96_of_width (hwidth : GraphWidth96) (hcover : Cover96)
    (htail : IndepTail) (hpair : PairTail96) {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M sigma)} < 1 / 4 := by
  classical
  obtain ⟨𝒞, hcountC, hsizeC, hseed⟩ := hcover hm
  set m := Real.sqrt M with hmdef
  set k := seedSize M sigma with hkdef
  set t : ℝ := (k : ℝ) - recFrac * m with htdef
  have hl3 : 3 ≤ level96 := by norm_num [level96]
  let Ω := host M
  let μ := deletionLaw Ω delta
  let bad (L : Leaf) : Set (Mask Ω) :=
    {ω | t ≤ ((L.graph.induce ((L.live \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)}
  -- A surviving Sidon set of size `k` lies in some leaf's tail event.
  have hcov : {ω | containsSidon (Ω \ deleted Ω ω) k} ⊆
      ⋃ C ∈ 𝒞, ⋃ L ∈ leaves C level96, bad L := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨C, hC, hSC⟩ := hseed S (hS.trans sdiff_subset) hsid hk.ge
    obtain ⟨hL, hfol, _, _, hfix⟩ := leaf96 (hsizeC C hC).2 hSC hsid
    simp only [Set.mem_iUnion]
    refine ⟨C, hC, _, hL, ?_⟩
    set L := (follow C level96 S).1.leaf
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
  -- Each leaf's tail, times the total count, is below `1/4`.
  set E := Real.exp (coverLog M sigma + refineRate * m) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hbad (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C level96) :
      E * μ.real (bad L) < 1 / 4 := by
    have hL' := hL
    simp only [leaves, mem_image, mem_filter, mem_powerset] at hL'
    obtain ⟨I, ⟨hIC, hIsid⟩, rfl⟩ := hL'
    obtain ⟨_, hquadsN⟩ := leaf_census C I level96 hl3 hIC hIsid
    obtain ⟨_, _, hsub, _, _⟩ := leaf96 (hsizeC C hC).2 hIC hIsid
    set s := (follow C level96 I).1
    have hUC : s.live ⊆ C := fun x hx => hsub (mem_union_right _ hx)
    have hUhost : s.live ⊆ host M := hUC.trans (hsizeC C hC).1
    have hUC' : (s.live.card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hUC
    have hn : (s.live.card : ℝ) ≤ width * m := hUC'.trans (hsizeC C hC).2
    have hquads : 4 * ((edgeFreeQuadruples s.leaf.graph s.live).card : ℝ) ≤
        width * m * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2) := by
      have h : 4 * ((edgeFreeQuadruples s.leaf.graph s.live).card : ℝ) ≤
          C.card * ((level96 : ℝ) ^ 3 + 8 * (level96 : ℝ) ^ 2) := by
        exact_mod_cast hquadsN
      exact h.trans (mul_le_mul_of_nonneg_right (hsizeC C hC).2 (by positivity))
    by_cases hαt : t ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ)
    · have hdeg : ∀ v ∈ s.live, (s.live.filter (s.leaf.graph.Adj v)).card ≤ level96 :=
        leaf_degree96 C I
      have hα := indepNum_le_96 hm hUhost hn hquads
      have hsz : ∀ lam : ℝ, 1 / 1000 ≤ lam → lam ≤ sigma →
          (1 - lam - recFrac) * m ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) →
          (s.live.card : ℝ) <
            ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) + 25 / 2 * lam * m :=
        fun lam h0 h1 h2 => hwidth hm hUhost hn hdeg hquads h0 h1 h2
      have hpt := hpair hm hαt hα hsz
      have htl := htail hUhost s.leaf.graph delta (by norm_num [delta]) (by norm_num [delta])
        (by norm_num [tilt] : (1 : ℝ) < tilt) t
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htl hE.le) hpt
    · have hempty : bad s.leaf = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, bad]
        have hmono := indepNum_induce_le_of_subset s.leaf.graph
          (sdiff_subset : s.live \ deleted Ω ω ⊆ s.live)
        have hmono' : ((s.leaf.graph.induce ((s.live \ deleted Ω ω : Finset ℕ) :
            Set ℕ)).indepNum : ℝ) ≤ ((s.leaf.graph.induce (s.live : Set ℕ)).indepNum : ℝ) := by
          exact_mod_cast hmono
        exact lt_of_le_of_lt hmono' (not_le.mp hαt)
      rw [hempty, measureReal_empty, mul_zero]
      norm_num
  -- The union bound.
  let c : ℝ := 1 / 4 / E
  have hc0 : 0 ≤ c := by positivity
  have hbc (C : Finset ℕ) (hC : C ∈ 𝒞) (L : Leaf) (hL : L ∈ leaves C level96) :
      μ.real (bad L) < c := by
    rw [lt_div_iff₀ hE, mul_comm]
    exact hbad C hC L hL
  have hsum : ∑ C ∈ 𝒞, ∑ L ∈ leaves C level96, μ.real (bad L) < 1 / 4 := by
    by_cases hne : ∃ C ∈ 𝒞, (leaves C level96).Nonempty
    · calc
        _ < ∑ C ∈ 𝒞, ∑ _L ∈ leaves C level96, c := by
          obtain ⟨C₀, hC₀, hL₀⟩ := hne
          exact sum_lt_sum (fun C hC => sum_le_sum fun L hL => (hbc C hC L hL).le)
            ⟨C₀, hC₀, sum_lt_sum_of_nonempty hL₀ fun L hL => hbc C₀ hC₀ L hL⟩
        _ = ∑ C ∈ 𝒞, ((leaves C level96).card : ℝ) * c := by simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ _C ∈ 𝒞, Real.exp (refineRate * m) * c :=
          sum_le_sum fun C hC =>
            mul_le_mul_of_nonneg_right (leaf_count96 (hsizeC C hC).2) hc0
        _ = (𝒞.card : ℝ) * (Real.exp (refineRate * m) * c) := by
          simp [sum_const, nsmul_eq_mul]
        _ ≤ Real.exp (coverLog M sigma) * (Real.exp (refineRate * m) * c) :=
          mul_le_mul_of_nonneg_right hcountC (by positivity)
        _ = 1 / 4 := by
          have : E = Real.exp (coverLog M sigma) * Real.exp (refineRate * m) := by
            rw [hEdef, ← Real.exp_add]
          simp only [c]
          rw [this]
          field_simp
    · simp only [not_exists, not_and, not_nonempty_iff_eq_empty] at hne
      have h0 : ∑ C ∈ 𝒞, ∑ L ∈ leaves C level96, μ.real (bad L) = 0 :=
        sum_eq_zero fun C hC => by rw [hne C hC]; simp
      rw [h0]
      norm_num
  calc
    _ ≤ μ.real (⋃ C ∈ 𝒞, ⋃ L ∈ leaves C level96, bad L) :=
      measureReal_mono hcov (measure_ne_top _ _)
    _ ≤ ∑ C ∈ 𝒞, μ.real (⋃ L ∈ leaves C level96, bad L) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ C ∈ 𝒞, ∑ L ∈ leaves C level96, μ.real (bad L) :=
      sum_le_sum fun C _ => measureReal_biUnion_finset_le _ _
    _ < 1 / 4 := hsum

end

end ErdosSwarm.Erdos530Gap96
