import FormalConjectures.ErdosProblems.«151»

/-!
# Erdős Problem 151: clique transversals, the two solved variants

`τ(G)` (`cliqueTransversalNumber`) is the least size of a vertex set meeting every maximal clique
of `G` with at least two vertices. We prove the two `research solved` variants of FC 151.lean.

* `cliqueTransversalNumber_le_of_avoid`: if no maximal clique with at least two vertices lies
  inside `S`, then the complement of `S` is a clique transversal, so `τ(G) ≤ |V| - |S|`.
* An independent set contains no clique with two vertices (`not_subset_of_isIndepSet`), and a
  neighbourhood `N(v)` contains no maximal clique, since `v` extends it
  (`not_subset_neighborFinset`).
* `cliqueFree_three` (`erdos_151.variants.cliqueFree_three`): a triangle-free graph on `Fin n` has
  an independent set with `H(n)` vertices, because `H(n)` is the supremum of a nonempty set of
  naturals bounded by `n`, hence attained.
* `sqrt_bound_card`, `sqrt_bound` (`erdos_151.variants.sqrt_bound`): let `I` be a maximum
  independent set and `s = ⌊√n⌋`. If `|I| ≥ s`, use `I`. Otherwise every vertex lies in `I` or
  next to it, so `n ≤ ∑_{v ∈ I} (deg v + 1)`. If all these degrees were below `s` this would give
  `n ≤ |I| · s < s² ≤ n`. So some `v` has `deg v ≥ s`; use `N(v)`.
-/

open SimpleGraph Finset

namespace ErdosSwarm.Erdos151

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- If no maximal clique with at least two vertices lies inside `S`, then `τ(G) ≤ |V| - |S|`. -/
theorem cliqueTransversalNumber_le_of_avoid (S : Finset V)
    (hS : ∀ s, G.IsBigMaximalClique s → ¬ s ⊆ S) :
    cliqueTransversalNumber G ≤ Fintype.card V - S.card := by
  classical
  have hT : G.IsCliqueTransversal Sᶜ := by
    intro s hs
    obtain ⟨v, hv, hvS⟩ := not_subset.mp (hS s hs)
    exact ⟨v, hv, mem_compl.mpr hvS⟩
  calc cliqueTransversalNumber G ≤ Sᶜ.card := Nat.sInf_le ⟨_, hT, rfl⟩
    _ = Fintype.card V - S.card := card_compl S

omit [Fintype V] in
/-- An independent set contains no maximal clique with at least two vertices. -/
theorem not_subset_of_isIndepSet {S : Finset V} (hS : G.IsIndepSet (S : Set V)) {s : Finset V}
    (hs : G.IsBigMaximalClique s) : ¬ s ⊆ S := by
  intro hsub
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hs.2
  exact hS (hsub ha) (hsub hb) hab (hs.1.prop ha hb hab)

/-- A neighbourhood `N(v)` contains no maximal clique: `v` would extend it. -/
theorem not_subset_neighborFinset [DecidableRel G.Adj] (v : V) {s : Finset V}
    (hs : Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s) :
    ¬ s ⊆ G.neighborFinset v := by
  classical
  intro hsub
  have hclique : G.IsClique ((insert v s : Finset V) : Set V) := by
    rw [coe_insert]
    exact hs.prop.insert fun b hb _ => (mem_neighborFinset _ _ _).mp (hsub hb)
  have hle := hs.2 hclique (subset_insert v s)
  exact G.irrefl ((mem_neighborFinset _ _ _).mp (hsub (hle (mem_insert_self v s))))

/-- A triangle-free graph on `Fin n` has an independent set with `H(n)` vertices. -/
theorem exists_isNIndepSet_H (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    ∃ s, G.IsNIndepSet (Erdos151.H n) s := by
  have hbdd : BddAbove
      {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} := by
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨s, hs⟩ := hk ⊥ (cliqueFree_bot (by norm_num))
    rw [← hs.card_eq]
    simpa using s.card_le_univ
  have hne : ({k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :
      Set ℕ).Nonempty :=
    ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  exact Nat.sSup_mem hne hbdd G hG

/-- `erdos_151.variants.cliqueFree_three`: for triangle-free `G`, `τ(G) ≤ n - H(n)`. -/
theorem cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    cliqueTransversalNumber G ≤ n - Erdos151.H n := by
  obtain ⟨s, hs⟩ := exists_isNIndepSet_H n G hG
  have h := cliqueTransversalNumber_le_of_avoid (G := G) s
    fun t ht => not_subset_of_isIndepSet hs.isIndepSet ht
  simpa [hs.card_eq] using h

/-- `τ(G) ≤ |V| - ⌊√|V|⌋` for every finite graph. -/
theorem sqrt_bound_card (G : SimpleGraph V) :
    cliqueTransversalNumber G ≤ Fintype.card V - Nat.sqrt (Fintype.card V) := by
  classical
  set n := Fintype.card V with hn
  set s := Nat.sqrt n with hs_def
  obtain ⟨I, hI, hmax⟩ :=
    (univ.powerset.filter fun t : Finset V => G.IsIndepSet (t : Set V)).exists_max_image card
      ⟨∅, by simp⟩
  have hIind : G.IsIndepSet (I : Set V) := (mem_filter.mp hI).2
  by_cases hs : s ≤ I.card
  · exact (cliqueTransversalNumber_le_of_avoid I
      fun t ht => not_subset_of_isIndepSet hIind ht).trans (by omega)
  · push Not at hs
    have hdom : ∀ u, ∃ v ∈ I, u ∈ insert v (G.neighborFinset v) := by
      intro u
      by_contra h
      push Not at h
      have huI : u ∉ I := fun hu => h u hu (mem_insert_self u _)
      have hind : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
        rw [coe_insert]
        refine Set.pairwise_insert.mpr ⟨hIind, fun b hb _ => ⟨fun hub => ?_, fun hbu => ?_⟩⟩
        · exact h b hb (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hub.symm))
        · exact h b hb (mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr hbu))
      have hcard := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hind⟩)
      rw [card_insert_of_notMem huI] at hcard
      omega
    have hdeg : ∃ v ∈ I, s ≤ G.degree v := by
      by_contra h
      push Not at h
      have hcover : (univ : Finset V) ⊆ I.biUnion fun v => insert v (G.neighborFinset v) := by
        intro u _
        obtain ⟨v, hv, hu⟩ := hdom u
        exact mem_biUnion.mpr ⟨v, hv, hu⟩
      have h1 : n ≤ I.card * s := by
        calc n = (univ : Finset V).card := card_univ.symm
          _ ≤ (I.biUnion fun v => insert v (G.neighborFinset v)).card := card_le_card hcover
          _ ≤ ∑ v ∈ I, (insert v (G.neighborFinset v)).card := card_biUnion_le
          _ ≤ ∑ _v ∈ I, s := by
            refine sum_le_sum fun v hv => (card_insert_le _ _).trans ?_
            rw [card_neighborFinset_eq_degree]
            have := h v hv
            omega
          _ = I.card * s := by rw [sum_const, smul_eq_mul]
      have h2 : s * s ≤ n := Nat.sqrt_le n
      have h3 : I.card * s < s * s := Nat.mul_lt_mul_of_pos_right hs (by omega)
      omega
    obtain ⟨v, -, hv⟩ := hdeg
    refine (cliqueTransversalNumber_le_of_avoid (G.neighborFinset v)
      fun t ht => not_subset_neighborFinset v ht.1).trans ?_
    rw [card_neighborFinset_eq_degree]
    omega

/-- `erdos_151.variants.sqrt_bound`: `τ(G) ≤ n - ⌊√n⌋` for every graph on `Fin n`. -/
theorem sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  simpa using sqrt_bound_card G

end ErdosSwarm.Erdos151
