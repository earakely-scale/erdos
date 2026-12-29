import ErdosSwarm.Erdos530Marginal.LowRadius
import ErdosSwarm.Erdos530Marginal.MinimalCore

/-!
# Erdős #530 P9fo: reduced cores of small weak diameter

The reductions of `CliqueCore.lean`, `MinimalCore.lean` and `LowRadius.lean` hold together, for
weighted deletions. The radius of components can grow when vertices are removed, but distances
measured in the whole graph do not change. So the bound is stated for those.

* `WeakDiam G W D`: vertices in the same component of `G[W]` are at distance at most `D` in `G`.
  Subsets inherit this.
* `NoTightEnd δ a G W`: no clique of `G[W]`, the empty one included, cuts off a part that is
  `(δ, a)`-clique-tight together with the clique.
* `exists_reduced`: every `Y` contains a set `W` with `CliqueDense` and `NoTightEnd` such that each
  deletion that makes `G[W]` clique-tight also makes `G[Y]` clique-tight.
* `limsup_le_of_deletion_reduced`: the weighted deletion hypothesis is needed only for sets with all
  three properties, where `D` is about `6 log m / η_K`.

The hypothesis for these sets is open. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- Vertices in the same component of `G[W]` are at distance at most `D` in `G`. -/
def WeakDiam (G : SimpleGraph V) (W : Finset V) (D : ℕ) : Prop :=
  ∀ u w : ↥(W : Set V), (G.induce (W : Set V)).Reachable u w → G.dist u w ≤ D

omit [DecidableEq V] in
/-- Subsets inherit a bound on the weak diameter. -/
lemma WeakDiam.subset {G : SimpleGraph V} {W Y : Finset V} {D : ℕ} (h : WeakDiam G Y D)
    (hWY : W ⊆ Y) : WeakDiam G W D := fun u w huw =>
  h ⟨u, hWY u.2⟩ ⟨w, hWY w.2⟩ (huw.map (induceHomOfLE G (coe_subset.2 hWY)).toHom)

omit [DecidableEq V] in
/-- Components of radius at most `R` have weak diameter at most `2 R`. -/
lemma LowRadius.weakDiam {G : SimpleGraph V} {Y : Finset V} {R : ℕ} (h : LowRadius G Y R) :
    WeakDiam G Y (2 * R) := by
  intro u w huw
  obtain ⟨v, hvu, hR⟩ := h u
  obtain ⟨p, hp⟩ := hvu.exists_walk_length_eq_dist
  obtain ⟨q, hq⟩ := (hvu.trans huw).exists_walk_length_eq_dist
  have h1 := hR u hvu
  have h2 := hR w (hvu.trans huw)
  have h3 := dist_le ((p.reverse.append q).map (Embedding.induce (Y : Set V)).toHom)
  rw [Walk.length_map, Walk.length_append, Walk.length_reverse] at h3
  exact h3.trans (by omega)

/-- Whenever a clique `A ∩ B` separates `W = A ∪ B` and `G[A]` is `(δ, a)`-clique-tight, the side
`A` has no vertex outside `B`. -/
def NoTightEnd (δ a : ℚ) (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ A B : Finset V, A ∪ B = W → G.IsClique ((A ∩ B : Finset V) : Set V) →
    (∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w) →
    ApproxCliqueTight δ a (G.induce (A : Set V)) → A ⊆ B

/-- With the empty clique: no nonempty union of components of `G[W]` is clique-tight. -/
lemma NoTightEnd.not_tight {δ a : ℚ} {G : SimpleGraph V} {W Z : Finset V}
    (h : NoTightEnd δ a G W) (hZW : Z ⊆ W) (hZ : Z.Nonempty)
    (hsep : ∀ u ∈ Z, ∀ w ∈ W \ Z, ¬ G.Adj u w) :
    ¬ ApproxCliqueTight δ a (G.induce (Z : Set V)) := fun ht => by
  obtain ⟨v, hv⟩ := hZ
  exact (mem_sdiff.1 (h Z (W \ Z) (union_sdiff_of_subset hZW) (by simp)
    (fun u hu w hw => hsep u (mem_sdiff.1 hu).1 w (mem_sdiff.1 hw).1) ht hv)).2 hv

/-- **Reduced cores.** Every `Y` contains a clique-dense set `W` without tight ends such that each
deletion that makes `G[W]` `(δ, a)`-clique-tight also makes `G[Y]` `(δ, a)`-clique-tight. -/
theorem exists_reduced {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a) (Y : Finset V) :
    ∃ W ⊆ Y, CliqueDense δ a G W ∧ NoTightEnd δ a G W ∧ ∀ X : Finset V,
      ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V)) →
      ApproxCliqueTight δ a (G.induce ((Y \ X : Finset V) : Set V)) := by
  induction Y using Finset.strongInduction with
  | H Y ih =>
  by_cases hD : CliqueDense δ a G Y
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
    unfold CliqueDense at hD
    push Not at hD
    obtain ⟨v, hv, hr⟩ := hD
    obtain ⟨W, hW, hWD, hWE, hX⟩ := ih _ (erase_ssubset hv)
    refine ⟨W, hW.trans (erase_subset v Y), hWD, hWE, fun X ht => ?_⟩
    have h1 := hX X ht
    by_cases hvX : v ∈ X
    · rwa [erase_sdiff_comm, erase_eq_of_notMem fun h => (mem_sdiff.1 h).2 hvX] at h1
    · have hv' : v ∈ Y \ X := mem_sdiff.2 ⟨hv, hvX⟩
      obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := hr.mono hδ sdiff_subset hv'
      rw [erase_sdiff_comm] at h1
      exact .of_erase_of_clique ha hv' hQY hQ hvQ hd h1

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only reduced cores of logarithmic weak diameter matter.** Let `η_K → 0`, `a_K → 1` and
`ε_K / (η_K √K) → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely many `K`, every
final leaf has the following property. Let `W` be a clique-dense set of live sites without tight
ends, such that live sites in the same component of the graph on `W` are at distance at most
`2 ⌈3 log m / η_K⌉` in the leaf. Then for every weighting `0 ≤ w ≤ 1` of total at least `ε_K m` on
`W`, some `X ⊆ W` carries at most `η_K` of the weight, and the graph on `W \ X` is
`(b (2 - b), a_K)`-tight, `b = 1/K`. Then `limsup ℓ(N)/√N ≤ 1/√2`. The hypothesis is open. -/
theorem limsup_le_of_deletion_reduced {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
    (ha : ∀ K, 0 < a K) (hη : ∀ K, 0 < η K)
    (hlim : Tendsto (fun K : ℕ => ε K / (η K * Real.sqrt K)) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (hηlim : Tendsto (fun K => (η K : ℝ)) atTop (𝓝 0))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live, WeakDiam P.graph W (2 * ⌈3 * Real.log (m M) / η K⌉₊) →
        CliqueDense ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        NoTightEnd ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) → ε K * m M ≤ ∑ v ∈ W, w v →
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
  obtain ⟨W, hWY, hWD, hWE, hWX⟩ := exists_reduced (G := P.graph) hδ (ha K) Y
  have hle : ∑ v ∈ W, w v ≤ ∑ v ∈ Y, w v := sum_le_sum_of_subset_of_nonneg hWY fun v _ _ => hw0 v
  rcases le_or_gt (ε K * m M) (∑ v ∈ W, w v) with hW | hW
  · obtain ⟨X, hXW, hX, ht⟩ := hM C hC hcard P hP W (hWY.trans hY) (hlow.weakDiam.subset hWY)
      hWD hWE w hw0 hw1 hW
    exact ⟨X, hXW.trans hWY, hX.trans (mul_le_mul_of_nonneg_left hle (hη0 K).le), hWX X ht⟩
  · -- a light core is deleted as a whole
    refine ⟨W, hWY, hW.le.trans ?_, hWX W (by rw [Finset.sdiff_self]; exact .induce_empty)⟩
    have h1 := mul_le_mul_of_nonneg_left hwB (hη0 K).le
    rwa [← mul_assoc, mul_div_cancel₀ _ (hη0 K).ne'] at h1

end ErdosSwarm.Erdos530Marginal
