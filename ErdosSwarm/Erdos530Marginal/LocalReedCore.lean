import ErdosSwarm.Erdos530Marginal.ReedCore

/-!
# Erdős #530 P9fl. A degree bound for sites in small cliques

The global criterion in `ApproxCliqueTight.of_cliqueRestorable` uses the clique weight bound
`1` at every vertex. At a vertex in cliques of size at most `s`, the coordinate bound `δ` gives
the additional bound `s δ`. We apply `div_mem_stab_of_local_sum_le` with this local information.

* `ReedRestorable δ a G Z v` uses a common upper bound `t` on `min 1 (#K δ)` for cliques
  `K ∋ v` of `G[Z]` and a clique `Q ∋ v` satisfying `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ 2 a - t`.
  Taking `t = 1` recovers the global criterion (`CliqueRestorable.reedRestorable`).
* `ApproxCliqueTight.of_reedRestorable` proves `(δ, a)`-clique-tightness when every vertex
  satisfies the local criterion.
* `lt_of_mem_localExcess` shows that a vertex failing the criterion in cliques of size at most
  `s` must have `(#N(v) + 1 + s) δ > 2 a`. For `a → 1`, `δ ∼ 2/K` and bounded `s`, the
  resulting degree threshold is asymptotic to `K`. The global criterion gives about `K/2`.
* `exists_deletion_of_localExcess` and `limsup_le_of_deletion_localExcess` reduce the deletion
  hypothesis to sets with more failing vertices than the deletion budget allows.

The deletion hypothesis for these sets is open. The unconditional upper bound on the limsup stays
`√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [DecidableEq V]

/-- Some `t` bounds `min 1 (#K δ)` for every clique `K ∋ v` of `G[Z]`, and some clique `Q ∋ v`
in the same graph satisfies `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ 2 a - t`. -/
def ReedRestorable (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) (v : V) : Prop :=
  ∃ t : ℚ, (∀ K ⊆ Z, G.IsClique (K : Set V) → v ∈ K → min 1 (K.card * δ) ≤ t) ∧
    CliqueRestorable δ (2 * a - t) G Z v

lemma CliqueRestorable.reedRestorable {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} {v : V}
    (h : CliqueRestorable δ (2 * a - 1) G Z v) : ReedRestorable δ a G Z v :=
  ⟨1, fun _ _ _ _ => min_le_left _ _, h⟩

lemma ReedRestorable.mono {δ a : ℚ} {G : SimpleGraph V} {Z W : Finset V} {v : V} (hδ : 0 ≤ δ)
    (hZW : Z ⊆ W) (hv : v ∈ Z) (h : ReedRestorable δ a G W v) : ReedRestorable δ a G Z v := by
  obtain ⟨t, ht, hr⟩ := h
  exact ⟨t, fun K hK => ht K (hK.trans hZW), hr.mono hδ hZW hv⟩

/-- **All vertices satisfy the local Reed condition.** Then `G[Y]` is `(δ, a)`-clique-tight. -/
theorem ApproxCliqueTight.of_reedRestorable {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} (h : ∀ v ∈ Y, ReedRestorable δ a G Y v) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  intro x h0 h1 h2
  choose t ht hr using h
  refine div_mem_stab_of_local_sum_le (b := fun v : ↥(Y : Set V) => t v.1 (mem_coe.1 v.2)) ha h0
    (fun ⟨v, hv⟩ K hvK hK => ?_) fun ⟨v, hv⟩ => ?_
  · refine le_trans (le_min (h2 K hK) ?_) (ht v hv (K.map (Function.Embedding.subtype _)) ?_ ?_ ?_)
    · rw [card_map, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun u _ => h1 u
    · intro u hu
      obtain ⟨u, -, rfl⟩ := mem_map.1 hu
      exact mem_coe.1 u.2
    · intro p hp q hq hne
      obtain ⟨u, hu, rfl⟩ := mem_map.1 (mem_coe.1 hp)
      obtain ⟨w, hw, rfl⟩ := mem_map.1 (mem_coe.1 hq)
      exact hK (mem_coe.2 hu) (mem_coe.2 hw) fun e => hne (e ▸ rfl)
    · exact mem_map.2 ⟨⟨v, hv⟩, hvK, rfl⟩
  · obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := hr v hv
    exact (sum_neighbor_le_of_clique hv hQY hQ hvQ h0 h1 h2).trans hd

/-- The vertices of `G[Z]` that fail the local Reed condition. -/
noncomputable def localExcess (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Finset V :=
  Z.filter fun v => ¬ ReedRestorable δ a G Z v

/-- Each of these vertices also has large excess in the sense of `ReedCore.lean`. -/
lemma localExcess_subset_largeExcess {δ a : ℚ} {G : SimpleGraph V} {Z : Finset V} :
    localExcess δ a G Z ⊆ largeExcess δ a G Z := fun _ hv =>
  mem_filter.2 ⟨(mem_filter.1 hv).1, fun h => (mem_filter.1 hv).2 h.reedRestorable⟩

/-- A bound on the size of cliques through `v` lets us use `Q = {v}` and `t = s δ`. -/
lemma ReedRestorable.of_degree_le {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) {Z : Finset V}
    {v : V} (hv : v ∈ Z) {s : ℕ}
    (hs : ∀ K ⊆ Z, G.IsClique (K : Set V) → v ∈ K → K.card ≤ s)
    (hd : ((Z.filter (G.Adj v)).card + 1 + s) * δ ≤ 2 * a) :
    ReedRestorable δ a G Z v := by
  refine ⟨s * δ, fun K hK hKc hvK => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs K hK hKc hvK) hδ),
    {v}, singleton_subset_iff.2 hv, by simp, mem_singleton_self v, ?_⟩
  have h1 : (((Z.filter (G.Adj v)) \ {v}).card : ℚ) * δ ≤ (Z.filter (G.Adj v)).card * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) hδ
  have h2 := min_le_right (1 : ℚ) ((({v} : Finset V).card : ℚ) * δ)
  rw [card_singleton, Nat.cast_one, one_mul] at h2 ⊢
  linarith

/-- **Small cliques force large degree.** If `v` fails the local Reed condition and every clique of
`G[Z]` containing `v` has at most `s` vertices, then `(#N(v) + 1 + s) δ > 2 a`. -/
lemma lt_of_mem_localExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) {Z : Finset V} {v : V}
    (h : v ∈ localExcess δ a G Z) {s : ℕ}
    (hs : ∀ K ⊆ Z, G.IsClique (K : Set V) → v ∈ K → K.card ≤ s) :
    2 * a < ((Z.filter (G.Adj v)).card + 1 + s) * δ := by
  obtain ⟨hv, h⟩ := mem_filter.1 h
  exact lt_of_not_ge fun hd => h (.of_degree_le hδ hv hs hd)

/-- Deleting the vertices that fail the condition makes `G[Z]` clique-tight up to the factor `a`. -/
theorem approxCliqueTight_sdiff_localExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (Z : Finset V) :
    ApproxCliqueTight δ a (G.induce ((Z \ localExcess δ a G Z : Finset V) : Set V)) :=
  .of_reedRestorable ha fun v hv => by
    obtain ⟨hvZ, hv'⟩ := mem_sdiff.1 hv
    exact ReedRestorable.mono hδ sdiff_subset hv
      (not_not.1 fun hc => hv' (mem_filter.2 ⟨hvZ, hc⟩))

/-- **Deletions are needed only for many vertices failing the local condition.** Suppose every
hole-dense `W ⊆ U` with more than `B` such vertices becomes `(δ, a)`-clique-tight after deleting at
most `B` vertices. Then so does `U`. -/
theorem exists_deletion_of_localExcess {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {B : ℝ} (U : Finset V)
    (h : ∀ W ⊆ U, B < (localExcess δ a G W).card → HoleDense δ a G W →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  refine exists_deletion_of_largeExcess hδ ha U fun W hW _ hD => ?_
  rcases lt_or_ge B ((localExcess δ a G W).card : ℝ) with hB | hB
  · exact h W hW hB hD
  · exact ⟨_, filter_subset _ _, hB, approxCliqueTight_sdiff_localExcess hδ ha W⟩

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only many live sites failing the local Reed condition matter.** Let `ε_K / √K → 0` and
`a_K → 1`. Suppose that, for infinitely many `K`, every hole-dense set `W` of live sites of a final
leaf becomes `(b (2 - b), a_K)`-tight, `b = 1/K`, after deleting at most `ε_K m` vertices, provided
that more than `ε_K m` sites of `W` fail the condition. Then `limsup ℓ(N)/√N ≤ 1/√2`.

By `lt_of_mem_localExcess`, a failing site in cliques of size at most `s` has more than
`2 a_K / (b (2 - b)) - s - 1` neighbours in `W`. This threshold is asymptotic to `K` for bounded
`s`. The deletion hypothesis is open. -/
theorem limsup_le_of_deletion_localExcess {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live,
        ε K * m M < (localExcess ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W).card →
        HoleDense ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K) P.graph W →
        ∃ X ⊆ W, (X.card : ℝ) ≤ ε K * m M ∧
          ApproxCliqueTight ((1 / (K : ℚ)) * (2 - 1 / (K : ℚ))) (a K)
            (P.graph.induce ((W \ X : Finset ℕ) : Set ℕ))) :
    limsup (fun N : ℕ => (Erdos530FC.ell N : ℝ) / Real.sqrt N) atTop ≤ 1 / Real.sqrt 2 := by
  refine limsup_le_of_deletion_approx hε ha hlim halim
    ((h.and_eventually (eventually_ge_atTop 1)).mono fun K ⟨hK, hK1⟩ A hA => ?_)
  have hb : (0 : ℚ) ≤ (1 / (K : ℚ)) * (2 - 1 / (K : ℚ)) := by
    have : 1 / (K : ℚ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hK1)]
      exact_mod_cast hK1
    exact mul_nonneg (by positivity) (by linarith)
  filter_upwards [hK A hA] with M hM C hC hcard P hP
  exact exists_deletion_of_localExcess hb (ha K) P.live (hM C hC hcard P hP)

end ErdosSwarm.Erdos530Marginal
