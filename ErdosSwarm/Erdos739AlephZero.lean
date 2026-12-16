import Mathlib
import FormalConjectures.ErdosProblems.«739»

/-!
# Erdős #739 `variants.aleph_zero`: a subgraph with chromatic cardinal `ℵ₀`

FC `Erdos739.erdos_739.variants.aleph_zero` states that every graph `G` with chromatic cardinal
`> ℵ₀` has a subgraph `H` with chromatic cardinal exactly `ℵ₀`.

Proof, via the de Bruijn–Erdős compactness theorem (Mathlib's
`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom`):

* `G` is not `k`-colourable for any `k : ℕ`, since its chromatic cardinal exceeds `ℵ₀`.
* So, by compactness, for every `k` some finite subgraph `S k` of `G` is not `k`-colourable
  (`exists_finite_not_colorable`).
* `H = ⨆ k, S k` has countably many vertices, so injecting them into `ℕ` colours `H` with `ℵ₀`
  colours. A colouring of `H` with `n` colours would restrict to `S n`, so `H` needs infinitely
  many colours.
-/

namespace ErdosSwarm.Erdos739AlephZero

open Cardinal SimpleGraph

universe u

/-- A graph whose chromatic cardinal is below `ℵ₀` is `n`-colourable for some `n : ℕ`. -/
theorem exists_colorable_of_chromaticCardinal_lt_aleph0 {W : Type u} (G : SimpleGraph W)
    (h : G.chromaticCardinal < ℵ₀) : ∃ n : ℕ, G.Colorable n := by
  set s : Set Cardinal := {κ | ∃ (C : Type u) (_ : #C = κ), Nonempty (G.Coloring C)} with hs
  have hne : s.Nonempty := ⟨#W, W, rfl, ⟨Coloring.mk id fun hvw => G.ne_of_adj hvw⟩⟩
  obtain ⟨C, hC, ⟨c⟩⟩ := (show G.chromaticCardinal ∈ s from csInf_mem hne)
  have hfin : Finite C := Cardinal.lt_aleph0_iff_finite.1 (hC ▸ h)
  have := Fintype.ofFinite C
  exact ⟨_, c.colorable⟩

/-- An `n`-colourable graph has chromatic cardinal at most `n`. -/
theorem chromaticCardinal_le_of_colorable {W : Type u} {G : SimpleGraph W} {n : ℕ}
    (h : G.Colorable n) : G.chromaticCardinal ≤ n := by
  obtain ⟨c⟩ := h
  refine csInf_le' ⟨ULift.{u} (Fin n), by simp, ⟨Coloring.mk (fun v => ULift.up (c v)) ?_⟩⟩
  intro v w hvw he
  exact c.valid hvw (congrArg ULift.down he)

/-- A graph with countably many vertices has chromatic cardinal at most `ℵ₀`. -/
theorem chromaticCardinal_le_aleph0 {W : Type u} [Countable W] (G : SimpleGraph W) :
    G.chromaticCardinal ≤ ℵ₀ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  refine csInf_le' ⟨ULift.{u} ℕ, by simp, ⟨Coloring.mk (fun v => ULift.up (f v)) ?_⟩⟩
  intro v w hvw he
  exact G.ne_of_adj hvw (hf (congrArg ULift.down he))

/-- de Bruijn–Erdős: a graph that is not `k`-colourable has a finite subgraph that is not
`k`-colourable. -/
theorem exists_finite_not_colorable {V : Type u} {G : SimpleGraph V} {k : ℕ}
    (h : ¬ G.Colorable k) : ∃ S : G.Subgraph, S.verts.Finite ∧ ¬ S.coe.Colorable k := by
  by_contra hne
  push Not at hne
  exact h (nonempty_hom_of_forall_finite_subgraph_hom fun S hS => (hne S hS).some)

/-- **Erdős #739, `variants.aleph_zero`.** Every graph with chromatic cardinal `> ℵ₀` has a
subgraph with chromatic cardinal exactly `ℵ₀`. -/
theorem aleph_zero : type_of% @_root_.Erdos739.erdos_739.variants.aleph_zero.{u} := by
  intro V G hG
  have hnc : ∀ k : ℕ, ¬ G.Colorable k := fun k hk =>
    (chromaticCardinal_le_of_colorable hk).not_gt ((natCast_lt_aleph0 (n := k)).trans hG)
  choose S hSfin hSnc using fun k => exists_finite_not_colorable (hnc k)
  refine ⟨⨆ k, S k, le_antisymm ?_ ?_⟩
  · have : Countable (⨆ k, S k).verts := by
      rw [Subgraph.verts_iSup]
      exact (Set.countable_iUnion fun k => (hSfin k).countable).to_subtype
    exact chromaticCardinal_le_aleph0 _
  · by_contra hlt
    obtain ⟨n, hn⟩ := exists_colorable_of_chromaticCardinal_lt_aleph0 _ (not_le.1 hlt)
    exact hSnc n (hn.of_hom (Subgraph.inclusion (le_iSup S n)))

end ErdosSwarm.Erdos739AlephZero
