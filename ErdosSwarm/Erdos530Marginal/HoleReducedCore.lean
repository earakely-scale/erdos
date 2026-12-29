import ErdosSwarm.Erdos530Marginal.LocalReedCore
import ErdosSwarm.Erdos530Marginal.ReducedCore

/-!
# Erdős #530 P9fp: reduced cores with odd holes and sites of local excess

`ReducedCore.lean` combines the clique rule, clique separators and small weak diameter for weighted
deletions. Here the odd-hole rule of `HoleCore.lean` and the local Reed condition of
`LocalReedCore.lean` are added, with the same constants.

* `exists_reduced_of_restorable`: the reduction to a core without tight ends works for every rule
  that restores single vertices and passes to subsets.
* `exists_holeReduced`: the case of the clique rule together with the odd-hole rule. The core is
  `HoleDense`.
* `NoTightEnd.exists_mem_localExcess`: if a clique separates a set without tight ends, each side
  with a vertex outside the clique contains a vertex that fails the local Reed condition.
* `NoTightEnd.exists_dist_le_localExcess`: so in a set without tight ends and of weak diameter at
  most `D`, every vertex is at distance at most `D` from such a vertex.
* `limsup_le_of_deletion_holeReduced`: the weighted deletion hypothesis is needed only for
  hole-dense sets without tight ends and of small weak diameter, and only for weightings that put
  more than an `η_K`-fraction of the weight on the vertices that fail the local Reed condition.

The hypothesis for these sets is open. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- **Reduced cores for a general rule.** Let `R Z v` pass to subsets of `Z` containing `v`, and
suppose that a vertex `v` with `R Z v` can always be restored in `G[Z]`. Then every `Y` contains a
set `W` without tight ends and without vertices satisfying `R W`, such that each deletion that makes
`G[W]` `(δ, a)`-clique-tight also makes `G[Y]` `(δ, a)`-clique-tight. -/
theorem exists_reduced_of_restorable {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    {R : Finset V → V → Prop} (hmono : ∀ Z W : Finset V, Z ⊆ W → ∀ v ∈ Z, R W v → R Z v)
    (hR : ∀ Z : Finset V, ∀ v ∈ Z, R Z v →
      ApproxCliqueTight δ a (G.induce ((Z.erase v : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce (Z : Set V))) (Y : Finset V) :
    ∃ W ⊆ Y, (∀ v ∈ W, ¬ R W v) ∧ NoTightEnd δ a G W ∧ ∀ X : Finset V,
      ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce ((Y \ X : Finset V) : Set V)) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  by_cases hD : ∀ v ∈ Y, ¬ R Y v
  · by_cases hE : NoTightEnd δ a G Y
    · exact ⟨Y, subset_rfl, hD, hE, fun _ => id⟩
    -- drop the part of a tight end outside the separating clique
    unfold NoTightEnd at hE
    push Not at hE
    obtain ⟨A, B, hAB, hK, hsep, hA, hn⟩ := hE
    have hBY : B ⊂ Y := by
      refine (hAB ▸ subset_union_right : B ⊆ Y).ssubset_of_ne ?_
      rintro rfl
      exact hn (hAB ▸ subset_union_left)
    obtain ⟨W, hW, hWD, hWE, hX⟩ := ih B hBY
    refine ⟨W, hW.trans hBY.1, hWD, hWE, fun X ht => ?_⟩
    rw [← hAB, union_sdiff_distrib]
    refine .of_clique_cover hδ (hK.subset ?_) (fun u hu w hw => hsep u ?_ w ?_)
      (hA.of_embedding (induceHomOfLE G (coe_subset.2 sdiff_subset)) hδ) (hX X ht)
    · exact coe_subset.2 (inter_subset_inter sdiff_subset sdiff_subset)
    · simp only [mem_sdiff] at hu ⊢
      tauto
    · simp only [mem_sdiff] at hw ⊢
      tauto
  · -- drop a restorable vertex
    push Not at hD
    obtain ⟨v, hv, hr⟩ := hD
    obtain ⟨W, hW, hWD, hWE, hX⟩ := ih _ (erase_ssubset hv)
    refine ⟨W, hW.trans (erase_subset v Y), hWD, hWE, fun X ht => ?_⟩
    have h1 := hX X ht
    by_cases hvX : v ∈ X
    · rwa [erase_sdiff_comm, erase_eq_of_notMem fun h => (mem_sdiff.1 h).2 hvX] at h1
    · have hv' : v ∈ Y \ X := mem_sdiff.2 ⟨hv, hvX⟩
      rw [erase_sdiff_comm] at h1
      exact hR _ v hv' (hmono _ _ sdiff_subset v hv' hr) h1

/-- **Hole-dense reduced cores.** Every `Y` contains a hole-dense set `W` without tight ends such
that each deletion that makes `G[W]` `(δ, a)`-clique-tight also makes `G[Y]`
`(δ, a)`-clique-tight. -/
theorem exists_holeReduced {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a) (Y : Finset V) :
    ∃ W ⊆ Y, HoleDense δ a G W ∧ NoTightEnd δ a G W ∧ ∀ X : Finset V,
      ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce ((Y \ X : Finset V) : Set V)) := by
  let R : Finset V → V → Prop := fun Z v => CliqueRestorable δ a G Z v ∨
    (CliqueRestorable δ (2 * a - 1) G Z v ∧ ¬ OnOddHole G (Z : Set V) v)
  have hmono : ∀ Z W : Finset V, Z ⊆ W → ∀ v ∈ Z, R W v → R Z v := by
    rintro Z W hZW v hv (hr | ⟨hr, hh⟩)
    · exact .inl (hr.mono hδ hZW hv)
    · refine .inr ⟨hr.mono hδ hZW hv, fun ⟨c, h1, h2, h3, h4, h5⟩ => hh ⟨c, h1, h2, h3, h4, ?_⟩⟩
      exact fun u hu => coe_subset.2 hZW (h5 u hu)
  have hR : ∀ Z : Finset V, ∀ v ∈ Z, R Z v →
      ApproxCliqueTight δ a (G.induce ((Z.erase v : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce (Z : Set V)) := by
    rintro Z v hv (⟨Q, hQZ, hQ, hvQ, hd⟩ | ⟨hr, hh⟩) ht
    · exact .of_erase_of_clique ha hv hQZ hQ hvQ hd ht
    · exact .of_erase_of_no_oddHole ha hv hh hr ht
  obtain ⟨W, hWY, hW, hE, hX⟩ := exists_reduced_of_restorable hδ hmono hR Y
  refine ⟨W, hWY, ⟨fun v hv hr => hW v hv (.inl hr), fun v hv hr => ?_⟩, hE, hX⟩
  by_contra hh
  exact hW v hv (.inr ⟨hr, hh⟩)

/-- **Every end has a vertex of local excess.** Let `W = A ∪ B` have no tight end, and let the
clique `A ∩ B` (possibly empty) separate `A` from `B`. If `A` has a vertex outside `B`, then some
vertex of `A` fails the local Reed condition in `G[W]`. -/
theorem NoTightEnd.exists_mem_localExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {W A B : Finset V} (h : NoTightEnd δ a G W) (hAB : A ∪ B = W)
    (hK : G.IsClique ((A ∩ B : Finset V) : Set V)) (hsep : ∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w)
    (hA : ¬ A ⊆ B) : ∃ v ∈ A, v ∈ localExcess δ a G W := by
  by_contra hc
  push Not at hc
  have hAW : A ⊆ W := hAB ▸ subset_union_left
  refine hA (h A B hAB hK hsep (.of_reedRestorable ha fun v hv => ?_))
  by_contra hr
  exact hc v hv (mem_filter.2 ⟨hAW hv, fun h' => hr (h'.mono hδ hAW hv)⟩)

/-- **Every vertex is near one of local excess.** Let `W` have no tight end and weak diameter at
most `D` in `G`. Then every vertex of `W` is at distance at most `D` in `G` from a vertex of `W`
that fails the local Reed condition. -/
theorem NoTightEnd.exists_dist_le_localExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) {W : Finset V} {D : ℕ} (h : NoTightEnd δ a G W) (hD : WeakDiam G W D) {u : V}
    (hu : u ∈ W) : ∃ v ∈ localExcess δ a G W, G.dist u v ≤ D := by
  -- the component of `u` in `G[W]`
  let Z : Finset V := W.filter fun z => ∃ hz : z ∈ (W : Set V),
    (G.induce (W : Set V)).Reachable ⟨u, hu⟩ ⟨z, hz⟩
  have huZ : u ∈ Z := mem_filter.2 ⟨hu, hu, .rfl⟩
  have hsep : ∀ p ∈ Z \ (W \ Z), ∀ q ∈ (W \ Z) \ Z, ¬ G.Adj p q := by
    intro p hp q hq hadj
    obtain ⟨-, hpW, hr⟩ := mem_filter.1 (mem_sdiff.1 hp).1
    have hqW := (mem_sdiff.1 (mem_sdiff.1 hq).1).1
    have hpq : (G.induce (W : Set V)).Adj ⟨p, hpW⟩ ⟨q, hqW⟩ := hadj
    exact (mem_sdiff.1 hq).2 (mem_filter.2 ⟨hqW, hqW, hr.trans hpq.reachable⟩)
  obtain ⟨v, hvZ, hv⟩ := h.exists_mem_localExcess hδ ha
    (union_sdiff_of_subset (filter_subset _ _)) (by simp) hsep
    fun hs => (mem_sdiff.1 (hs huZ)).2 huZ
  obtain ⟨-, hvW, hr⟩ := mem_filter.1 hvZ
  exact ⟨v, hv, hD _ _ hr⟩

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only hole-dense reduced cores with much weight on local excess matter.** Let `η_K → 0`,
`a_K → 1` and `ε_K / (η_K √K) → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many
`K`, every final leaf has the following property. Let `W` be a hole-dense set of live sites without
tight ends, such that live sites in the same component of the graph on `W` are at distance at most
`D = 2 ⌈3 log m / η_K⌉` in the leaf. Let `0 ≤ w ≤ 1` be a weighting of total at least `ε_K m` on `W`
that puts more than an `η_K`-fraction of it on the sites that fail the local Reed condition in `W`.
Then some `X ⊆ W` carries at most `η_K` of the weight, and the graph on `W \ X` is
`(b (2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. By
`NoTightEnd.exists_dist_le_localExcess`, every site of `W` is at distance at most `D` from one that
fails the condition. The hypothesis is open. -/
theorem limsup_le_of_deletion_holeReduced {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / (η K * Real.sqrt K)) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live, WeakDiam P.graph W (2 * ⌈3 * Real.log (m M) / η K⌉₊) →
        HoleDense ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        NoTightEnd ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ W, w v →
        η K * ∑ v ∈ W, w v <
          ∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W, w v →
        ∃ X ⊆ W, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ W, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  have hη0 : ∀ K, (0 : ℝ) < η K := fun K => by exact_mod_cast hη K
  refine limsup_le_of_deletion_lowRadius (ε := fun K => ε K / η K) (a := a) (η := η)
    (fun K => div_pos (hε K) (hη0 K)) ha hη (by simpa only [div_div] using hlim) halim hηlim
    (h.mono fun K hK A hA => ?_)
  have hδ : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    · have h1 : (1 : ℚ) / K ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hK)]
        exact_mod_cast hK
      exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP Y hY hlow w hw0 hw1 hwB
  obtain ⟨W, hWY, hWD, hWE, hWX⟩ := exists_holeReduced (G := P.graph) hδ (ha K) Y
  have hle : ∑ v ∈ W, w v ≤ ∑ v ∈ Y, w v := sum_le_sum_of_subset_of_nonneg hWY fun v _ _ => hw0 v
  have hle' := mul_le_mul_of_nonneg_left hle (hη0 K).le
  rcases le_or_gt (ε K * m M) (∑ v ∈ W, w v) with hW | hW
  · rcases lt_or_ge (η K * ∑ v ∈ W, w v)
      (∑ v ∈ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W, w v) with hL | hL
    · obtain ⟨X, hXW, hX, ht⟩ := hM C hC hcard P hP W (hWY.trans hY) (hlow.weakDiam.subset hWY)
        hWD hWE w hw0 hw1 hW hL
      exact ⟨X, hXW.trans hWY, hX.trans hle', hWX X ht⟩
    · -- little weight on local excess: delete those sites
      exact ⟨_, (filter_subset _ _).trans hWY, hL.trans hle',
        hWX _ (approxCliqueTight_sdiff_localExcess hδ (ha K) W)⟩
  · -- a light core is deleted as a whole
    refine ⟨W, hWY, hW.le.trans ?_, hWX W (by rw [Finset.sdiff_self]; exact .induce_empty)⟩
    have h1 := mul_le_mul_of_nonneg_left hwB (hη0 K).le
    rwa [← mul_assoc, mul_div_cancel₀ _ (hη0 K).ne'] at h1

end ErdosSwarm.Erdos530Marginal
