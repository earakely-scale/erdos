import ErdosSwarm.Erdos30

/-!
# Sidon subsets of a progression in an abelian group (Erdős Problem 530)

A Sidon set `A` in an abelian group meets the progression `a, a + d, …, a + (L - 1) • d` in `k`
points with `k.choose 2 ≤ L - 1`. The step `d` may have finite order, so terms may repeat.
Choosing one index for each point gives a Sidon set of `k` integers in `[1, L]`, to which
`Erdos30.sidon_card_choose_two_le` applies.
-/

namespace ErdosSwarm

/-- A Sidon set meets a progression with `L` terms in `k` points with `k.choose 2 ≤ L - 1`. -/
theorem choose_two_card_inter_progression_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsSidon (A : Set G)) (a d : G) (L : ℕ) :
    (A ∩ (Finset.range L).image fun i => a + i • d).card.choose 2 ≤ L - 1 := by
  set S := A ∩ (Finset.range L).image fun i => a + i • d with hS
  have hex : ∀ x ∈ S, ∃ i < L, a + i • d = x := fun x hx => by
    simpa using (Finset.mem_inter.mp hx).2
  choose! f hlt hf using hex
  have hinj : Set.InjOn (fun x => f x + 1) (S : Set G) := fun x hx y hy hxy => by
    rw [← hf x hx, ← hf y hy, Nat.succ_injective hxy]
  rw [← Finset.card_image_of_injOn hinj]
  refine Erdos30.sidon_card_choose_two_le ?_ ?_
  · intro i hi j hj k hk l hl h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi hj hk hl
    obtain ⟨x, hx, rfl⟩ := hi
    obtain ⟨y, hy, rfl⟩ := hj
    obtain ⟨z, hz, rfl⟩ := hk
    obtain ⟨w, hw, rfl⟩ := hl
    have hsum : x + z = y + w := by
      rw [← hf x hx, ← hf y hy, ← hf z hz, ← hf w hw, add_add_add_comm, ← add_nsmul,
        add_add_add_comm, ← add_nsmul, show f x + f z = f y + f w by omega]
    have hmem : ∀ {u}, u ∈ S → u ∈ (A : Set G) := fun hu => (Finset.mem_inter.mp hu).1
    rcases hA x (hmem hx) y (hmem hy) z (hmem hz) w (hmem hw) hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 (f x), hlt x hx⟩

end ErdosSwarm
