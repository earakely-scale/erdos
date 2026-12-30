import ErdosSwarm.Erdos530Marginal.HoleReducedCore
import ErdosSwarm.Erdos530Marginal.OccMixedCore

/-!
# Erdős #530 P9fu: reduced cores with the mixed Reed and occupancy condition

`HoleReducedCore.lean` restricts the weighted deletion hypothesis to hole-dense sets without tight
ends and of small weak diameter, and to weightings with much weight on the sites failing the local
Reed condition. Here these sites are replaced by the sets `occMixedExcess R` of
`OccMixedCore.lean`, for every set `R` of sites that satisfy the local Reed condition.

* `NoTightEnd.exists_mem_of_tight`: let `E` be a set of vertices such that every part of `W` that
  avoids `E` is clique-tight. If a clique separates a set `W` without tight ends, each side with a
  vertex outside the clique meets `E`.
* `NoTightEnd.exists_dist_le_of_tight`: so if `W` has weak diameter at most `D`, every vertex of `W`
  is at distance at most `D` from a vertex of `E`.
* `NoTightEnd.exists_mem_occMixedExcess`, `NoTightEnd.exists_dist_le_occMixedExcess`: this holds for
  `E = occMixedExcess R`.
* `limsup_le_of_deletion_occMixedReduced`: the weighted deletion hypothesis is needed only for
  hole-dense sets `W` without tight ends and of small weak diameter, and only for weightings that,
  for every set `R ⊆ W` of sites satisfying the local Reed condition in `W`, put more than an
  `η_K`-fraction of the weight on `occMixedExcess R`.

The hypothesis for these sets is open. The unconditional upper bound on the limsup stays `√(2/3)`
(`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

/-- **Every end meets `E`.** Suppose that `G[Z]` is `(δ, a)`-clique-tight for every `Z ⊆ W` that
avoids `E`. Let `W = A ∪ B` have no tight end, and let the clique `A ∩ B` (possibly empty) separate
`A` from `B`. If `A` has a vertex outside `B`, then some vertex of `A` lies in `E`. -/
theorem NoTightEnd.exists_mem_of_tight {G : SimpleGraph V} {δ a : ℚ} {W A B E : Finset V}
    (hE : ∀ Z ⊆ W, (∀ v ∈ Z, v ∉ E) → ApproxCliqueTight δ a (G.induce (Z : Set V)))
    (h : NoTightEnd δ a G W) (hAB : A ∪ B = W) (hK : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hsep : ∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w) (hA : ¬ A ⊆ B) : ∃ v ∈ A, v ∈ E := by
  by_contra hc
  push Not at hc
  exact hA (h A B hAB hK hsep (hE A (hAB ▸ subset_union_left) hc))

/-- **Every vertex is near `E`.** Suppose that `G[Z]` is `(δ, a)`-clique-tight for every `Z ⊆ W`
that avoids `E`. Let `W` have no tight end and weak diameter at most `D` in `G`. Then every vertex
of `W` is at distance at most `D` in `G` from a vertex of `W` in `E`. -/
theorem NoTightEnd.exists_dist_le_of_tight {G : SimpleGraph V} {δ a : ℚ} {W E : Finset V} {D : ℕ}
    (hE : ∀ Z ⊆ W, (∀ v ∈ Z, v ∉ E) → ApproxCliqueTight δ a (G.induce (Z : Set V)))
    (h : NoTightEnd δ a G W) (hD : WeakDiam G W D) {u : V} (hu : u ∈ W) :
    ∃ v ∈ W, v ∈ E ∧ G.dist u v ≤ D := by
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
  obtain ⟨v, hvZ, hv⟩ := h.exists_mem_of_tight hE
    (union_sdiff_of_subset (filter_subset _ _)) (by simp) hsep
    fun hs => (mem_sdiff.1 (hs huZ)).2 huZ
  obtain ⟨hvW, hvW', hr⟩ := mem_filter.1 hvZ
  exact ⟨v, hvW, hv, hD _ _ hr⟩

/-- If all vertices of `R` satisfy the local Reed condition in `G[W]`, then every `Z ⊆ W` that
avoids `occMixedExcess R` is clique-tight up to the factor `a`. -/
theorem approxCliqueTight_of_disjoint_occMixedExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) {R W Z : Finset V} (hR : R ⊆ W \ localExcess δ a G W) (hZ : Z ⊆ W)
    (h : ∀ v ∈ Z, v ∉ occMixedExcess δ a G R W) :
    ApproxCliqueTight δ a (G.induce (Z : Set V)) :=
  .of_occMixedRestorable (R := R) ha
    (fun v hv hvR => by
      obtain ⟨hvW, hv'⟩ := mem_sdiff.1 (hR hvR)
      exact ReedRestorable.mono hδ hZ hv (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvW, hc⟩)))
    fun v hv hvR => OccMixedRestorable.mono hδ hZ
      (not_not.1 fun hc => h v hv (mem_filter.2 ⟨mem_sdiff.2 ⟨hZ hv, hvR⟩, hc⟩))

/-- **Every end has a vertex failing the mixed condition**, for every set `R` of vertices that
satisfy the local Reed condition in `G[W]`. -/
theorem NoTightEnd.exists_mem_occMixedExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {R W A B : Finset V} (hR : R ⊆ W \ localExcess δ a G W) (h : NoTightEnd δ a G W)
    (hAB : A ∪ B = W) (hK : G.IsClique ((A ∩ B : Finset V) : Set V))
    (hsep : ∀ u ∈ A \ B, ∀ w ∈ B \ A, ¬ G.Adj u w) (hA : ¬ A ⊆ B) :
    ∃ v ∈ A, v ∈ occMixedExcess δ a G R W :=
  h.exists_mem_of_tight (fun _ => approxCliqueTight_of_disjoint_occMixedExcess hδ ha hR)
    hAB hK hsep hA

/-- **Every vertex is near one failing the mixed condition**, for every set `R` of vertices that
satisfy the local Reed condition in `G[W]`. -/
theorem NoTightEnd.exists_dist_le_occMixedExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ)
    (ha : 0 < a) {R W : Finset V} {D : ℕ} (hR : R ⊆ W \ localExcess δ a G W)
    (h : NoTightEnd δ a G W) (hD : WeakDiam G W D) {u : V} (hu : u ∈ W) :
    ∃ v ∈ occMixedExcess δ a G R W, G.dist u v ≤ D := by
  obtain ⟨v, -, hv, hd⟩ := h.exists_dist_le_of_tight
    (fun _ => approxCliqueTight_of_disjoint_occMixedExcess hδ ha hR) hD hu
  exact ⟨v, hv, hd⟩

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only hole-dense reduced cores with much weight on the mixed failing sites matter.** Let `η_K →
0`, `a_K → 1` and `ε_K / (η_K √K) → 0`, with `ε_K` and `η_K` positive. Suppose that, for infinitely
many `K`, every final leaf has the following property. Let `W` be a hole-dense set of live sites
without tight ends, such that live sites in the same component of the graph on `W` are at distance
at most `D = 2 ⌈3 log m / η_K⌉` in the leaf. Let `0 ≤ w ≤ 1` be a weighting of total at least `ε_K
m` on `W` such that, for every set `R ⊆ W` of sites satisfying the local Reed condition in `W`, more
than an `η_K`-fraction of it lies on the sites of `W \ R` that fail the occupancy condition with `T`
outside `R`. Then some `X ⊆ W` carries at most `η_K` of the weight, and the graph on `W \ X` is `(b
(2 - b), a_K)`-tight, `b = 1/K`. Under these assumptions `limsup ℓ(N)/√N ≤ 1/√2`. By
`NoTightEnd.exists_dist_le_occMixedExcess`, for each such `R` every site of `W` is at distance at
most `D` from one of these failing sites. The hypothesis is open. -/
theorem limsup_le_of_deletion_occMixedReduced {ε : ℕ → ℝ} {a η : ℕ → ℚ} (hε : ∀ K, 0 < ε K)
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
        (∀ R ⊆ W \ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W,
          η K * ∑ v ∈ W, w v <
            ∑ v ∈ occMixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R W, w v) →
        ∃ X ⊆ W, ∑ v ∈ X, w v ≤ η K * ∑ v ∈ W, w v ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_holeReduced hε ha hη hlim halim hηlim (h.mono fun K hK A hA => ?_)
  have hδ : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    rcases K.eq_zero_or_pos with rfl | hK
    · simp
    · have h1 : (1 : ℚ) / K ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hK)]
        exact_mod_cast hK
      exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP W hW hD hH hE w hw0 hw1 hwB _
  by_cases hR : ∀ R ⊆ W \ localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W,
      η K * ∑ v ∈ W, w v <
        ∑ v ∈ occMixedExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph R W, w v
  · exact hM C hC hcard P hP W hW hD hH hE w hw0 hw1 hwB hR
  · push Not at hR
    obtain ⟨R, hR, hle⟩ := hR
    exact ⟨_, (filter_subset _ _).trans sdiff_subset, hle,
      approxCliqueTight_sdiff_occMixedExcess hδ (ha K) hR⟩

end ErdosSwarm.Erdos530Marginal
