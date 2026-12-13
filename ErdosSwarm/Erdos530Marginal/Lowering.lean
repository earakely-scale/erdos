import ErdosSwarm.Erdos530Marginal.Defs

/-!
# L1a: weighted lowering (Erdős #530, squared-marginal plan)

Brief L1a of `Erdos530Marginal/Plan.lean`: deleting the vertices of `T` one at a time lowers
the weighted cover number `τ_w = coverW G w T` by at most `2τ_w` in total.

The proof is a weighted Erdős–Gallai witness, done directly on `Finset ℕ` rather than on a
blow-up graph (compare `Erdos530Gap.exists_vertexCover_kernel`).
* `coverW` is the least `k`-weight of a cover `C ⊆ T` of `G[T]` (`coverW_le_of_isCov`,
  `exists_isCov_eq_coverW`), by taking complements of independent sets.
* Choose `k ≤ w` on `T` with the least total `∑_T k` such that `τ_w ≤ τ_k`. Lowering any
  positive `k_v` by one lowers `τ_k`, so every such `v` lies in a minimum `k`-cover.
* The union/intersection argument of `Kernel.lean`, with weights, gives `∑_T k ≤ 2τ_k`
  (`sum_le_two_mul_of_mem_min_cover`).
* Finally `τ_w(T) ≤ τ_k(T) ≤ τ_k(T − v) + k_v ≤ τ_w(T − v) + k_v`; sum over `v`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset
open scoped Classical

/-- `C ⊆ T` covers every edge of `G[T]`. -/
def IsCov (G : SimpleGraph ℕ) (T C : Finset ℕ) : Prop :=
  C ⊆ T ∧ ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → x ∈ C ∨ y ∈ C

theorem alphaW_le_wsum (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    alphaW G w T ≤ ∑ v ∈ T, w v :=
  Finset.sup_le fun _ hS =>
    sum_le_sum_of_subset (mem_powerset.1 (mem_filter.1 hS).1)

theorem coverW_add_alphaW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    coverW G w T + alphaW G w T = ∑ v ∈ T, w v :=
  Nat.sub_add_cancel (alphaW_le_wsum G w T)

/-- Every cover has weight at least `coverW`. -/
theorem coverW_le_of_isCov {G : SimpleGraph ℕ} {w : ℕ → ℕ} {T C : Finset ℕ}
    (hC : IsCov G T C) : coverW G w T ≤ ∑ v ∈ C, w v := by
  have hind : G.IsIndepSet ((T \ C : Finset ℕ) : Set ℕ) := by
    intro x hx y hy _ hxy
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hx hy
    rcases hC.2 x hx.1 y hy.1 hxy with h | h
    · exact hx.2 h
    · exact hy.2 h
  have hle : ∑ v ∈ T \ C, w v ≤ alphaW G w T :=
    Finset.le_sup (f := fun S : Finset ℕ => ∑ v ∈ S, w v)
      (mem_filter.2 ⟨mem_powerset.2 sdiff_subset, hind⟩)
  have hsplit := sum_sdiff (f := w) hC.1
  have := coverW_add_alphaW G w T
  omega

/-- Some cover has weight exactly `coverW`. -/
theorem exists_isCov_eq_coverW (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    ∃ C, IsCov G T C ∧ ∑ v ∈ C, w v = coverW G w T := by
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup
    (T.powerset.filter fun S : Finset ℕ => G.IsIndepSet (S : Set ℕ))
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset T, by simp⟩⟩ fun S : Finset ℕ => ∑ v ∈ S, w v
  obtain ⟨hST, hind⟩ := mem_filter.1 hS
  have hST := mem_powerset.1 hST
  refine ⟨T \ S, ⟨sdiff_subset, fun x hx y hy hxy => ?_⟩, ?_⟩
  · by_contra h
    simp only [mem_sdiff, hx, hy, true_and, not_not, not_or] at h
    exact hind h.1 h.2 (G.ne_of_adj hxy) hxy
  · have hsplit := sum_sdiff (f := w) hST
    have := coverW_add_alphaW G w T
    change alphaW G w T = _ at hmax
    omega

theorem coverW_mono_weight (G : SimpleGraph ℕ) {k w : ℕ → ℕ} {T : Finset ℕ}
    (hkw : ∀ v ∈ T, k v ≤ w v) : coverW G k T ≤ coverW G w T := by
  obtain ⟨C, hC, hw⟩ := exists_isCov_eq_coverW G w T
  exact (coverW_le_of_isCov hC).trans
    (hw ▸ sum_le_sum fun v hv => hkw v (hC.1 hv))

theorem sum_insert_le_add (k : ℕ → ℕ) (C : Finset ℕ) (v : ℕ) :
    ∑ x ∈ insert v C, k x ≤ k v + ∑ x ∈ C, k x := by
  by_cases hv : v ∈ C
  · rw [insert_eq_of_mem hv]; omega
  · rw [sum_insert hv]

theorem coverW_le_erase_add (G : SimpleGraph ℕ) (k : ℕ → ℕ) (T : Finset ℕ) (v : ℕ) :
    coverW G k T ≤ coverW G k (T.erase v) + k v := by
  by_cases hv : v ∈ T
  swap
  · rw [erase_eq_of_notMem hv]; omega
  obtain ⟨C, hC, hk⟩ := exists_isCov_eq_coverW G k (T.erase v)
  have hcov : IsCov G T (insert v C) := by
    refine ⟨insert_subset_iff.2 ⟨hv, hC.1.trans (erase_subset v T)⟩, fun x hx y hy hxy => ?_⟩
    by_cases hxv : x = v
    · exact Or.inl (hxv ▸ mem_insert_self _ _)
    by_cases hyv : y = v
    · exact Or.inr (hyv ▸ mem_insert_self _ _)
    exact (hC.2 x (mem_erase.2 ⟨hxv, hx⟩) y (mem_erase.2 ⟨hyv, hy⟩) hxy).imp
      (mem_insert_of_mem ·) (mem_insert_of_mem ·)
  calc coverW G k T ≤ ∑ x ∈ insert v C, k x := coverW_le_of_isCov hcov
    _ ≤ k v + ∑ x ∈ C, k x := sum_insert_le_add k C v
    _ = _ := by rw [hk, add_comm]

/-- Weighted `card_le_twice_of_mem_minimum_cover` (`Kernel.lean`): if every vertex of positive
weight lies in a minimum cover, the total weight is at most twice the minimum. -/
theorem sum_le_two_mul_of_mem_min_cover {G : SimpleGraph ℕ} {k : ℕ → ℕ} {T : Finset ℕ}
    (h : ∀ v ∈ T, 0 < k v → ∃ C, v ∈ C ∧ IsCov G T C ∧ ∑ x ∈ C, k x = coverW G k T) :
    ∑ v ∈ T, k v ≤ 2 * coverW G k T := by
  set t := coverW G k T
  -- For a family of minimum covers with union `U` and intersection `I`, every neighbour of a
  -- vertex outside `U` lies in `I`.
  let P : Finset ℕ → Prop := fun U => ∃ I ⊆ U, (∑ x ∈ U, k x) + (∑ x ∈ I, k x) ≤ 2 * t ∧
    ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → x ∈ U ∨ y ∈ I
  obtain ⟨C₀, hC₀, hk₀⟩ := exists_isCov_eq_coverW G k T
  have hne : (T.powerset.filter P).Nonempty :=
    ⟨C₀, mem_filter.2 ⟨mem_powerset.2 hC₀.1, C₀, Subset.rfl, by omega, hC₀.2⟩⟩
  obtain ⟨U, hU, hmax⟩ := exists_max_image _ card hne
  obtain ⟨hUT, I, hIU, hsize, hedge⟩ := mem_filter.1 hU
  have hUT := mem_powerset.1 hUT
  have hfull : ∀ v ∈ T, 0 < k v → v ∈ U := by
    intro v hv hpos
    by_contra hvU
    obtain ⟨C, hvC, hC, hCk⟩ := h v hv hpos
    have hcover : IsCov G T (I ∪ (U ∩ C)) := by
      refine ⟨union_subset (hIU.trans hUT) (inter_subset_left.trans hUT),
        fun x hx y hy hxy => ?_⟩
      have h₁ := hedge x hx y hy hxy
      have h₂ := hedge y hy x hx hxy.symm
      have h₃ := hC.2 x hx y hy hxy
      simp only [mem_union, mem_inter]
      tauto
    have hmin := coverW_le_of_isCov (w := k) hcover
    have hnext : P (U ∪ C) := by
      refine ⟨I ∩ C, inter_subset_right.trans subset_union_right, ?_, ?_⟩
      · have h₁ := sum_union_inter (s₁ := I) (s₂ := U ∩ C) (f := k)
        rw [← inter_assoc, inter_eq_left.mpr hIU] at h₁
        have h₂ := sum_union_inter (s₁ := U) (s₂ := C) (f := k)
        omega
      · intro x hx y hy hxy
        have h₁ := hedge x hx y hy hxy
        have h₂ := hC.2 x hx y hy hxy
        simp only [mem_union, mem_inter]
        tauto
    have hlt : U.card < (U ∪ C).card :=
      card_lt_card ⟨subset_union_left, fun hsub => hvU (hsub (mem_union_right U hvC))⟩
    exact absurd (hmax _ (mem_filter.2 ⟨mem_powerset.2 (union_subset hUT hC.1), hnext⟩))
      (not_le.2 hlt)
  have hsum : ∑ v ∈ U, k v = ∑ v ∈ T, k v := sum_subset hUT fun v hv hvU => by
    by_contra hk
    exact hvU (hfull v hv (Nat.pos_of_ne_zero hk))
  omega

/-- A weighted Erdős–Gallai witness: weights `k ≤ w` on `T` of total at most `2τ_w(T)` whose
cover number is still `τ_w(T)`. -/
theorem exists_weight_kernel (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    ∃ k : ℕ → ℕ, (∀ v ∈ T, k v ≤ w v) ∧ ∑ v ∈ T, k v ≤ 2 * coverW G w T ∧
      coverW G w T ≤ coverW G k T := by
  have hex : ∃ n, ∃ k : ℕ → ℕ, (∀ v ∈ T, k v ≤ w v) ∧ coverW G w T ≤ coverW G k T ∧
      ∑ v ∈ T, k v = n := ⟨_, w, fun _ _ => le_rfl, le_rfl, rfl⟩
  obtain ⟨k, hkw, hkt, hks⟩ := Nat.find_spec hex
  have heq : coverW G k T = coverW G w T := le_antisymm (coverW_mono_weight G hkw) hkt
  refine ⟨k, hkw, ?_, hkt⟩
  rw [← heq]
  refine sum_le_two_mul_of_mem_min_cover fun v hv hpos => ?_
  -- Lowering `k v` by one lowers the cover number, by minimality of `∑_T k`.
  set k' := Function.update k v (k v - 1) with hk'
  have hk'w : ∀ x ∈ T, k' x ≤ w x := by
    intro x hx
    by_cases hxv : x = v
    · subst hxv
      simpa [k'] using (Nat.sub_le _ _).trans (hkw x hx)
    · simpa [k', hxv] using hkw x hx
  have hsumT : ∑ x ∈ T, k' x + 1 = ∑ x ∈ T, k x := by
    rw [sum_update_of_mem hv, sdiff_singleton_eq_erase, ← add_sum_erase T k hv]
    omega
  have hlt : coverW G k' T < coverW G w T := by
    by_contra hge
    have hmin := Nat.find_min' hex ⟨k', hk'w, not_lt.1 hge, rfl⟩
    omega
  obtain ⟨C, hC, hC'⟩ := exists_isCov_eq_coverW G k' T
  have hCk := coverW_le_of_isCov (w := k) hC
  by_cases hvC : v ∈ C
  · refine ⟨C, hvC, hC, le_antisymm ?_ hCk⟩
    have : ∑ x ∈ C, k' x + 1 = ∑ x ∈ C, k x := by
      rw [sum_update_of_mem hvC, sdiff_singleton_eq_erase, ← add_sum_erase C k hvC]
      omega
    omega
  · exfalso
    have : ∑ x ∈ C, k' x = ∑ x ∈ C, k x := sum_congr rfl fun x hx => by
      simp [k', ne_of_mem_of_not_mem hx hvC]
    omega

/-- L1a. Weighted lowering: deleting the vertices of `T` one at a time lowers `τ_w` by at most
`2τ_w` in total. -/
theorem weighted_lowering (G : SimpleGraph ℕ) (w : ℕ → ℕ) (T : Finset ℕ) :
    ∑ v ∈ T, (coverW G w T - coverW G w (T.erase v)) ≤ 2 * coverW G w T := by
  obtain ⟨k, hkw, hsum, hkt⟩ := exists_weight_kernel G w T
  refine (sum_le_sum fun v _ => ?_).trans hsum
  have h₁ := coverW_le_erase_add G k T v
  have h₂ := coverW_mono_weight G (T := T.erase v) fun x hx => hkw x (mem_of_mem_erase hx)
  omega

end ErdosSwarm.Erdos530Marginal
