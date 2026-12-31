import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Minimal bases suffice for Erdős Problem 28

Fix a cutoff `H`. Every set whose sumset contains all `n ≥ H` contains an inclusion-minimal
set with the same property, by Zorn's lemma: each target has only finitely many pairs, so the
property passes to intersections of chains. Passing to a subset can only lower the
representation counts, so Erdős Problem 28 is equivalent to its restriction to minimal sets.
In such a set each element `a` is needed for some target `n ≥ H`, which then has at most two
ordered representations, `(a, n - a)` and `(n - a, a)`.

This is only a reformulation. It does not decide Erdős Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- A set representing every `n ≥ H` contains a minimal one: removing any element loses
some target `n ≥ H`. -/
theorem exists_minimal_basis_subset {A : Set ℕ} {H : ℕ} (hA : ∀ n ≥ H, n ∈ A + A) :
    ∃ C ⊆ A, (∀ n ≥ H, n ∈ C + C) ∧ ∀ a ∈ C, ∃ n ≥ H, n ∉ C \ {a} + C \ {a} := by
  obtain ⟨C, hCA, hC⟩ := zorn_superset_nonempty {C : Set ℕ | ∀ n ≥ H, n ∈ C + C} (by
    intro c hcS hc hne
    refine ⟨⋂₀ c, fun n hn => ?_, fun s hs => Set.sInter_subset_of_mem hs⟩
    by_contra hnot
    -- Each pair with sum `n` is excluded by some member of the chain.
    have hex (x : ℕ) : ∃ s ∈ c, x ∈ s → x ≤ n → n - x ∉ s := by
      by_contra! hall
      obtain ⟨s, hs⟩ := hne
      have hxn := (hall s hs).2.1
      exact hnot (Set.mem_add.mpr ⟨x, fun t ht => (hall t ht).1, n - x,
        fun t ht => (hall t ht).2.2, by omega⟩)
    choose f hfc hf using hex
    -- Finitely many members of a chain have a common lower bound in it.
    have hlow (T : Finset ℕ) : ∃ m ∈ c, ∀ x ∈ T, m ⊆ f x := by
      induction T using Finset.induction_on with
      | empty => exact ⟨hne.some, hne.some_mem, by simp⟩
      | insert a T _ ih =>
        obtain ⟨m, hm, hmT⟩ := ih
        rcases hc.total hm (hfc a) with h | h
        · exact ⟨m, hm, (forall_mem_insert _ _ _).mpr ⟨h, hmT⟩⟩
        · exact ⟨f a, hfc a, (forall_mem_insert _ _ _).mpr
            ⟨subset_rfl, fun x hx => h.trans (hmT x hx)⟩⟩
    obtain ⟨m, hm, hmf⟩ := hlow (range (n + 1))
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (hcS hm n hn)
    have hsub := hmf x (mem_range.mpr (by omega))
    refine hf x (hsub hx) (by omega) ?_
    rw [show n - x = y by omega]
    exact hsub hy) A hA
  refine ⟨C, hCA, hC.prop, fun a ha => ?_⟩
  by_contra! hall
  exact (hC.le_of_le (y := C \ {a}) hall Set.sdiff_subset ha).2 rfl

/-- In a minimal set every element `a` belongs to all representations of some target
`n ≥ H`, which therefore has one or two ordered representations. -/
theorem exists_sumRep_le_two_of_minimal {A : Set ℕ} {H : ℕ} (hA : ∀ n ≥ H, n ∈ A + A)
    (hmin : ∀ a ∈ A, ∃ n ≥ H, n ∉ A \ {a} + A \ {a}) {a : ℕ} (ha : a ∈ A) :
    ∃ n ≥ H, a ≤ n ∧ n - a ∈ A ∧ 1 ≤ sumRep A n ∧ sumRep A n ≤ 2 := by
  classical
  obtain ⟨n, hn, hnot⟩ := hmin a ha
  have huse {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x + y = n) : x = a ∨ y = a := by
    by_contra! hne
    exact hnot (Set.mem_add.mpr ⟨x, ⟨hx, hne.1⟩, y, ⟨hy, hne.2⟩, hxy⟩)
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.mp (hA n hn)
  have hpair : a ≤ n ∧ n - a ∈ A := by
    rcases huse hx hy hxy with rfl | rfl
    · exact ⟨by omega, by rwa [show n - x = y by omega]⟩
    · exact ⟨by omega, by rwa [show n - y = x by omega]⟩
  refine ⟨n, hn, hpair.1, hpair.2, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.mpr fun hz =>
      (sumRep_eq_zero_iff_not_mem_add A n).mp hz (hA n hn)
  · rw [sumRep_def]
    refine (card_le_card (t := {(a, n - a), (n - a, a)}) ?_).trans card_le_two
    rintro ⟨u, v⟩ huv
    obtain ⟨hsum, hu, hv⟩ := mem_filter.mp huv
    have hsum : u + v = n := mem_antidiagonal.mp hsum
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases huse hu hv hsum with h | h <;> omega

/-- The exact Formal Conjectures statement of Erdős #28 is equivalent to its restriction to
sets that are minimal for representing every `n ≥ H`. -/
theorem erdos_28_iff_minimal_bases :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ (A : Set ℕ) (H : ℕ), (∀ n ≥ H, n ∈ A + A) →
        (∀ a ∈ A, ∃ n ≥ H, n ∉ A \ {a} + A \ {a}) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  classical
  constructor
  · intro h A H hA _
    refine h A ((Set.finite_Iio H).subset fun n hn => ?_)
    by_contra hlt
    exact hn (hA n (not_lt.mp hlt))
  · intro h A hA
    obtain ⟨H, hH⟩ := eventually_atTop.mp
      (Nat.cofinite_eq_atTop ▸ hA.compl_mem_cofinite : ∀ᶠ n in atTop, n ∈ (A + A)ᶜᶜ)
    obtain ⟨C, hCA, hC, hmin⟩ :=
      exists_minimal_basis_subset fun n hn => not_not.mp (hH n hn)
    refine top_le_iff.mp ((h C H hC hmin).ge.trans
      (limsup_le_limsup (Eventually.of_forall fun n => ?_)))
    have hmono : sumRep C n ≤ sumRep A n := by
      rw [sumRep_def, sumRep_def]
      exact card_le_card (monotone_filter_right _ fun _ _ hp => ⟨hCA hp.1, hCA hp.2⟩)
    exact Nat.cast_le.mpr hmono

end ErdosSwarm.Erdos28
