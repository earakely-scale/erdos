import FormalConjectures.ErdosProblems.«21»

/-!
# An Erdős–Lovász family of order `n ≥ 2` has at least `n + 1` members

Let `F` be an Erdős–Lovász family of order `n` (`Erdos21.IsErdosLovaszFamily n F`). Applying the
miss property to `S = ∅` gives a member `A`. Suppose `|F| ≤ n`. Choose a point of `A ∩ B` for
each `B ∈ F.erase A`. These at most `n - 1` points meet every member of `F.erase A`, and they also
meet `A` whenever `F.erase A` is nonempty. That contradicts the miss property. If `F = {A}`, the
one-point set `{a}` with `a ∈ A` meets every member, and it has `1 ≤ n - 1` elements because
`n ≥ 2`.
-/

namespace ErdosSwarm.Erdos21

/-- An Erdős–Lovász family of order `n ≥ 2` has at least `n + 1` members. -/
theorem succ_le_card (n : ℕ) (hn : 2 ≤ n) (F : Finset (Finset ℕ))
    (hF : Erdos21.IsErdosLovaszFamily n F) : n + 1 ≤ F.card := by
  classical
  obtain ⟨hsize, hmeet, hmiss⟩ := hF
  by_contra! hlt
  obtain ⟨A, hA, -⟩ := hmiss ∅ (by simp)
  -- A point of `A ∩ B` for every member `B`.
  let g : Finset ℕ → ℕ := fun B => if h : (A ∩ B).Nonempty then h.choose else 0
  have hg : ∀ B ∈ F, g B ∈ A ∩ B := fun B hB => by
    simp only [g, dif_pos (hmeet A hA B hB)]
    exact (hmeet A hA B hB).choose_spec
  rcases (F.erase A).eq_empty_or_nonempty with hE | ⟨B₀, hB₀⟩
  · -- `F = {A}`: a single point of `A` meets every member.
    obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by rw [hsize A hA]; omega)
    obtain ⟨C, hC, hdisj⟩ := hmiss {a} (by simp; omega)
    have hCA : C = A := by
      by_contra hne
      have : C ∈ F.erase A := Finset.mem_erase.mpr ⟨hne, hC⟩
      simp [hE] at this
    subst hCA
    exact Finset.disjoint_singleton_left.mp hdisj ha
  · -- The chosen points of `A ∩ B`, `B ≠ A`, form a set of size at most `n - 1`.
    set S := (F.erase A).image g with hS
    have hcard : S.card ≤ n - 1 := by
      calc S.card ≤ (F.erase A).card := Finset.card_image_le
        _ = F.card - 1 := Finset.card_erase_of_mem hA
        _ ≤ n - 1 := by omega
    obtain ⟨C, hC, hdisj⟩ := hmiss S hcard
    by_cases hCA : C = A
    · subst hCA
      have hB₀F : B₀ ∈ F := Finset.mem_of_mem_erase hB₀
      have h1 : g B₀ ∈ S := Finset.mem_image_of_mem g hB₀
      have h2 : g B₀ ∈ C := (Finset.mem_inter.mp (hg B₀ hB₀F)).1
      exact Finset.disjoint_left.mp hdisj h1 h2
    · have hCE : C ∈ F.erase A := Finset.mem_erase.mpr ⟨hCA, hC⟩
      have h1 : g C ∈ S := Finset.mem_image_of_mem g hCE
      have h2 : g C ∈ C := (Finset.mem_inter.mp (hg C hC)).2
      exact Finset.disjoint_left.mp hdisj h1 h2

end ErdosSwarm.Erdos21
