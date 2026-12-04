import Mathlib.Data.Fintype.BigOperators

/-!
# A lower bound for the sunflower threshold in Erdős problem 20

The graphs of all functions from `Fin n` to `Fin k` form the classical family of
`k ^ n` transversals of `n` disjoint blocks of size `k`.
-/

namespace ErdosSwarm.Erdos20

/-- For positive `k`, there are `k ^ n` distinct sets of size `n` with no sunflower of
`k + 1` petals. -/
theorem exists_uniform_family_card_pow_no_sunflower (k n : ℕ) (hk : 1 ≤ k) :
    ∃ F : Finset (Finset (Fin n × Fin k)), (∀ A ∈ F, A.card = n) ∧ F.card = k ^ n ∧
      ¬ ∃ G ⊆ F, G.card = k + 1 ∧ ∃ K : Finset (Fin n × Fin k),
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  classical
  let graph (f : Fin n → Fin k) : Finset (Fin n × Fin k) :=
    Finset.univ.image fun i => (i, f i)
  have mem_graph (f : Fin n → Fin k) (i : Fin n) (v : Fin k) :
      (i, v) ∈ graph f ↔ f i = v := by simp [graph]
  have graph_inj : Function.Injective graph := by
    intro f g h
    funext i
    apply (mem_graph f i (g i)).mp
    rw [h, mem_graph]
  refine ⟨Finset.univ.image graph, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hA
    dsimp only [graph]
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  · rw [Finset.card_image_of_injective _ graph_inj]
    simp
  rintro ⟨G, hGF, hG, K, hK⟩
  obtain ⟨T, rfl⟩ := Finset.subset_univ_image_iff.mp hGF
  rw [Finset.card_image_of_injective _ graph_inj] at hG
  have hpair {f g : Fin n → Fin k} (hf : f ∈ T) (hg : g ∈ T) (hfg : f ≠ g) :
      graph f ∩ graph g = K :=
    hK _ (Finset.mem_image_of_mem _ hf) _ (Finset.mem_image_of_mem _ hg)
      (fun h => hfg (graph_inj h))
  obtain ⟨f, hf, g, hg, hfg⟩ := Finset.one_lt_card.mp (show 1 < T.card by omega)
  apply hfg
  funext i
  -- At coordinate i two petals agree. Their shared point lies in the kernel,
  -- so it belongs to both of the chosen graphs as well.
  have hlarge : (Finset.univ : Finset (Fin k)).card < T.card := by simp [hG]
  obtain ⟨a, ha, b, hb, hab, hi⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun u : Fin n → Fin k => u i) hlarge (fun _ _ => Finset.mem_univ _)
  have hmem : (i, a i) ∈ graph f ∩ graph g := by
    rw [hpair hf hg hfg, ← hpair ha hb hab]
    exact Finset.mem_inter.mpr ⟨(mem_graph ..).mpr rfl, (mem_graph ..).mpr hi.symm⟩
  simp only [Finset.mem_inter, mem_graph] at hmem
  exact hmem.1.trans hmem.2.symm

end ErdosSwarm.Erdos20
