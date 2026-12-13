import FormalConjectures.ErdosProblems.«611»

/-!
# Erdős Problem 611: the Bollobás–Erdős theorem `τ(G) = 1`

We prove `Erdos611.erdos_611.variants.bollobas_erdos`: if every maximal clique of a graph `G` on
`n` vertices has at least `n + 3 - 2√n` vertices, then `τ(G) = 1`.

The core is `four_mul_card_le_of_minimal`. Suppose no vertex of `G` is adjacent to all others.
Let `I` be a maximal clique of least size, `Y = Iᶜ` and `M = |Y|`. For `y ∈ Y` let `P y` be the
set of non-neighbours of `y` in `I`. Each `x ∈ I` has a non-neighbour, and it lies in `Y`, so the
sets `P y` cover `I`. Pick `y₀ ∈ Y` with `t = |P y₀|` largest. The clique
`{y₀} ∪ (I \ P y₀)` extends to a maximal clique `J`, and `|J| ≥ |I|` by minimality. Since `J`
misses `P y₀`, the set `Z = (J ∩ Y) \ {y₀}` has at least `t - 1` elements, and every `z ∈ Z`
satisfies `P z ⊆ P y₀`. So `I ⊆ P y₀ ∪ ⋃_{w ∈ W} P w` with `W = Y \ ({y₀} ∪ Z)`, which gives
`|I| ≤ t (|W| + 1)` with `t + (|W| + 1) ≤ M + 1`, hence `4|I| ≤ (M + 1)²`.

Then `4n = 4|I| + 4M ≤ (M + 3)² - 8`, so `M + 3 > 2√n` and `|I| = n - M < n + 3 - 2√n`
(`exists_universal`). So some vertex `v` is adjacent to all others. It lies in every maximal
clique (`mem_of_universal`), and the hypothesis gives every maximal clique at least
`(√n - 1)² + 2 ≥ 2` vertices, so `{v}` is a smallest clique transversal
(`cliqueTransversalNumber_eq_one_of_universal`).
-/

namespace ErdosSwarm.Erdos611

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every finite graph has a maximal clique. -/
theorem exists_maximalClique (G : SimpleGraph V) :
    ∃ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S := by
  classical
  obtain ⟨S, -, hS⟩ := Finset.exists_le_maximal
    ((univ : Finset (Finset V)).filter fun T : Finset V => G.IsClique (T : Set V))
    (a := ∅) (by simp)
  refine ⟨S, (mem_filter.1 hS.1).2, fun T hT hST => hS.2 ?_ hST⟩
  simpa using hT

/-- The core bound: if `I` is a smallest maximal clique and no vertex is adjacent to all the
others, then `4 |I| ≤ (|Iᶜ| + 1)²`. -/
theorem four_mul_card_le_of_minimal {I : Finset V}
    (hI : Maximal (fun T : Finset V => G.IsClique (T : Set V)) I)
    (hmin : ∀ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S →
      I.card ≤ S.card)
    (hnu : ∀ v : V, ∃ w, w ≠ v ∧ ¬ G.Adj v w) :
    4 * I.card ≤ (Iᶜ.card + 1) ^ 2 := by
  classical
  -- `P y`: the non-neighbours of `y` in `I`
  set P : V → Finset V := fun y => I.filter (fun x => ¬ G.Adj x y) with hP
  have hcov : ∀ x ∈ I, ∃ w ∈ Iᶜ, x ∈ P w := by
    intro x hx
    obtain ⟨w, hwx, hadj⟩ := hnu x
    refine ⟨w, ?_, ?_⟩
    · rw [mem_compl]
      intro hw
      exact hadj (hI.1 (mem_coe.2 hx) (mem_coe.2 hw) (Ne.symm hwx))
    · simp [P, hx, hadj]
  rcases (Iᶜ).eq_empty_or_nonempty with hY | hY
  · have hI0 : I = ∅ := by
      ext x
      simp only [notMem_empty, iff_false]
      intro hx
      obtain ⟨w, hw, -⟩ := hcov x hx
      simp [hY] at hw
    simp [hI0]
  obtain ⟨y₀, hy₀, hmax⟩ := Iᶜ.exists_max_image (fun y => (P y).card) hY
  have hy₀I : y₀ ∉ I := mem_compl.1 hy₀
  -- the clique `{y₀} ∪ (I \ P y₀)` and a maximal clique `J` containing it
  have hJ₀ : G.IsClique ((insert y₀ (I.filter fun x => G.Adj x y₀) : Finset V) : Set V) := by
    rw [coe_insert, isClique_insert]
    refine ⟨hI.1.subset (by intro x hx; exact (mem_filter.1 (mem_coe.1 hx)).1), ?_⟩
    intro b hb _
    exact (mem_filter.1 (mem_coe.1 hb)).2.symm
  obtain ⟨J, hJ₀J, hJm⟩ := Finset.exists_le_maximal
    ((univ : Finset (Finset V)).filter fun T : Finset V => G.IsClique (T : Set V))
    (a := insert y₀ (I.filter fun x => G.Adj x y₀)) (by simpa using hJ₀)
  have hJ : Maximal (fun T : Finset V => G.IsClique (T : Set V)) J :=
    ⟨(mem_filter.1 hJm.1).2, fun T hT hST => hJm.2 (by simpa using hT) hST⟩
  have hy₀J : y₀ ∈ J := hJ₀J (mem_insert_self _ _)
  have hIJ := hmin J hJ
  -- `J` misses `P y₀`
  have hJI : J ∩ I ⊆ I \ P y₀ := by
    intro x hx
    rw [mem_inter] at hx
    rw [mem_sdiff]
    refine ⟨hx.2, ?_⟩
    simp only [P, mem_filter, not_and, not_not]
    intro _
    have hne : x ≠ y₀ := by
      rintro rfl
      exact hy₀I hx.2
    exact hJ.1 (mem_coe.2 hx.1) (mem_coe.2 hy₀J) hne
  set Z := (J ∩ Iᶜ).erase y₀ with hZ
  have hcardJ : J.card = (J ∩ I).card + (J ∩ Iᶜ).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      by_cases hx : x ∈ I <;> simp [hx]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      exact (mem_compl.1 (mem_inter.1 hx').2) (mem_inter.1 hx).2
  have hy₀JY : y₀ ∈ J ∩ Iᶜ := mem_inter.2 ⟨hy₀J, hy₀⟩
  have hZcard : (J ∩ Iᶜ).card = Z.card + 1 := by
    rw [hZ, card_erase_of_mem hy₀JY]
    have := card_pos.2 ⟨y₀, hy₀JY⟩
    omega
  have hPI : P y₀ ⊆ I := filter_subset _ _
  have ht_le : (P y₀).card ≤ I.card := card_le_card hPI
  have h1 : (J ∩ I).card ≤ I.card - (P y₀).card := by
    calc (J ∩ I).card ≤ (I \ P y₀).card := card_le_card hJI
      _ = I.card - (P y₀).card := card_sdiff_of_subset hPI
  have hZt : (P y₀).card ≤ Z.card + 1 := by omega
  -- every `z ∈ Z` has `P z ⊆ P y₀`
  have hZP : ∀ z ∈ Z, P z ⊆ P y₀ := by
    intro z hz x hx
    simp only [P, mem_filter] at hx ⊢
    refine ⟨hx.1, fun hadj => hx.2 ?_⟩
    have hxJ : x ∈ J := hJ₀J (mem_insert_of_mem (mem_filter.2 ⟨hx.1, hadj⟩))
    have hz' := mem_erase.1 hz
    have hzJ := (mem_inter.1 hz'.2).1
    have hzI := mem_compl.1 (mem_inter.1 hz'.2).2
    have hne : x ≠ z := by
      rintro rfl
      exact hzI hx.1
    exact hJ.1 (mem_coe.2 hxJ) (mem_coe.2 hzJ) hne
  -- the remaining covering vertices `W`
  set W := Iᶜ \ insert y₀ Z with hW
  have hy₀Z : y₀ ∉ Z := by simp [hZ]
  have hsub : insert y₀ Z ⊆ Iᶜ := by
    intro z hz
    rw [mem_insert] at hz
    rcases hz with rfl | hz
    · exact hy₀
    · exact (mem_inter.1 (mem_of_mem_erase hz)).2
  have hWcard : W.card + (Z.card + 1) = Iᶜ.card := by
    have h := card_sdiff_of_subset hsub
    rw [card_insert_of_notMem hy₀Z] at h
    have h' := card_le_card hsub
    rw [card_insert_of_notMem hy₀Z] at h'
    rw [hW, h]
    omega
  have hIcov : I ⊆ P y₀ ∪ W.biUnion P := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hcov x hx
    by_cases hwz : w ∈ insert y₀ Z
    · rw [mem_insert] at hwz
      rcases hwz with rfl | hwz
      · exact mem_union_left _ hxw
      · exact mem_union_left _ (hZP w hwz hxw)
    · exact mem_union_right _ (mem_biUnion.2 ⟨w, mem_sdiff.2 ⟨hw, hwz⟩, hxw⟩)
  have hIle : I.card ≤ (P y₀).card + W.card * (P y₀).card := by
    calc I.card ≤ (P y₀ ∪ W.biUnion P).card := card_le_card hIcov
      _ ≤ (P y₀).card + (W.biUnion P).card := card_union_le _ _
      _ ≤ (P y₀).card + ∑ w ∈ W, (P w).card := by
          gcongr
          exact card_biUnion_le
      _ ≤ (P y₀).card + W.card * (P y₀).card := by
          gcongr
          have := sum_le_card_nsmul W (fun w => (P w).card) (P y₀).card
            (fun w hw => hmax w (mem_sdiff.1 hw).1)
          simpa using this
  -- arithmetic: `4 t b ≤ (t + b)² ≤ (M + 1)²`
  set t := (P y₀).card
  set b := W.card + 1
  have hIb : I.card ≤ t * b := by
    simp only [b]
    nlinarith
  have hsum : t + b ≤ Iᶜ.card + 1 := by omega
  have hsq : (t + b) ^ 2 ≤ (Iᶜ.card + 1) ^ 2 := Nat.pow_le_pow_left hsum 2
  have ham : 4 * (t * b) ≤ (t + b) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((t : ℤ) - b)]
  omega

/-- If no vertex is adjacent to all the others, then some maximal clique has fewer than
`n + 3 - 2√n` vertices, where `n = |V|`. -/
theorem exists_universal
    (hsize : ∀ S : Finset V, Maximal (fun T : Finset V => G.IsClique (T : Set V)) S →
      (Fintype.card V : ℝ) + 3 - 2 * Real.sqrt (Fintype.card V) ≤ S.card) :
    ∃ v : V, ∀ w, w ≠ v → G.Adj v w := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨S₀, hS₀⟩ := exists_maximalClique G
  obtain ⟨I, hIS, hImin⟩ :=
    ((univ : Finset (Finset V)).filter
      fun T => Maximal (fun T : Finset V => G.IsClique (T : Set V)) T).exists_min_image card
      ⟨S₀, by simpa using hS₀⟩
  have hI : Maximal (fun T : Finset V => G.IsClique (T : Set V)) I := (mem_filter.1 hIS).2
  have key := four_mul_card_le_of_minimal hI (fun T hT => hImin T (by simpa using hT))
    (fun v => by obtain ⟨w, hw, h⟩ := hno v; exact ⟨w, hw, h⟩)
  have hcard := card_add_card_compl I
  have h1 := hsize I hI
  have hkey : (4 * I.card : ℝ) ≤ ((Iᶜ.card : ℝ) + 1) ^ 2 := by exact_mod_cast key
  have hc : (I.card : ℝ) + Iᶜ.card = Fintype.card V := by exact_mod_cast hcard
  have hs := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
  have h2 : (Iᶜ.card : ℝ) + 3 ≤ 2 * Real.sqrt (Fintype.card V) := by linarith
  have h3 : ((Iᶜ.card : ℝ) + 3) ^ 2 ≤ (2 * Real.sqrt (Fintype.card V)) ^ 2 := by
    gcongr
  nlinarith

omit [Fintype V] in
/-- A vertex adjacent to all others lies in every maximal clique. -/
theorem mem_of_universal {v : V} (hv : ∀ w, w ≠ v → G.Adj v w) {s : Finset V}
    (hs : Maximal (fun T : Finset V => G.IsClique (T : Set V)) s) : v ∈ s := by
  have h : G.IsClique ((insert v s : Finset V) : Set V) := by
    rw [coe_insert, isClique_insert]
    exact ⟨hs.1, fun b _ hb => hv b (Ne.symm hb)⟩
  exact hs.2 h (subset_insert _ _) (mem_insert_self _ _)

omit [Fintype V] in
/-- With a vertex adjacent to all others and some maximal clique of size at least `2`,
the clique transversal number is `1`. -/
theorem cliqueTransversalNumber_eq_one_of_universal {v : V} (hv : ∀ w, w ≠ v → G.Adj v w)
    (hbig : ∃ s, G.IsBigMaximalClique s) : G.cliqueTransversalNumber = 1 := by
  have hT : G.IsCliqueTransversal {v} := fun s hs =>
    ⟨v, mem_of_universal hv hs.1, mem_singleton_self v⟩
  apply le_antisymm
  · exact Nat.sInf_le ⟨{v}, hT, card_singleton v⟩
  · obtain ⟨s, hs⟩ := hbig
    unfold cliqueTransversalNumber
    refine le_csInf ⟨1, {v}, hT, card_singleton v⟩ ?_
    rintro k ⟨T, hT', rfl⟩
    obtain ⟨u, -, hu⟩ := hT' s hs
    exact card_pos.2 ⟨u, hu⟩

/-- **Erdős #611, `variants.bollobas_erdos`** (Bollobás–Erdős): if every maximal clique of a
graph on `n` vertices has at least `n + 3 - 2√n` vertices, then `τ(G) = 1`. -/
theorem bollobas_erdos : type_of% @Erdos611.erdos_611.variants.bollobas_erdos := by
  intro n G h
  classical
  have hsize : ∀ S : Finset (Fin n),
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S →
      (Fintype.card (Fin n) : ℝ) + 3 - 2 * Real.sqrt (Fintype.card (Fin n)) ≤ S.card := by
    intro S hS
    rw [Fintype.card_fin]
    exact h _ ⟨S, hS, rfl⟩
  obtain ⟨v, hv⟩ := exists_universal hsize
  obtain ⟨s, hs⟩ := exists_maximalClique G
  have hsn := h _ ⟨s, hs, rfl⟩
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h2 : (2 : ℝ) ≤ s.card := by nlinarith [sq_nonneg (Real.sqrt n - 1)]
  have hbig : G.IsBigMaximalClique s := And.intro hs (by exact_mod_cast h2)
  exact cliqueTransversalNumber_eq_one_of_universal (G := G) hv ⟨s, hbig⟩

end ErdosSwarm.Erdos611
