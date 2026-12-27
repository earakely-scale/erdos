import ErdosSwarm.Erdos530SignatureFold

/-!
# Erdős #530 in Lean P9ec: a local multiplicity replaces the number of signatures

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD2.md` §2. `HPerfect`, `IsObstruction`,
`signature` and `exists_hPerfect_deletion_of_signatures` are those of `Erdos530HPerfect` and
`Erdos530SignatureFold`. An obstruction is a minimal vertex set whose induced graph is not h-perfect.

**Lean-checked here:**

* `exists_packing_of_local_multiplicity`: take packings `P i`, `i ∈ N`, of sets with at most `a`
  vertices, with no set in two of them, such that each vertex is met by at most `μ` of them. Some
  pairwise disjoint `Q ⊆ ⋃ P i` has `∑ |P i| ≤ min(|N|, 1 + a(μ - 1)) |Q|`.
* `exists_hPerfect_deletion_of_local_multiplicity`: in the setting of
  `exists_hPerfect_deletion_of_signatures` with every `q σ ≤ q₀`, there are pairwise disjoint
  obstructions `Q` and at most `4 q₀ min(|N|, 1 + a(μ - 1)) |Q|` vertices whose deletion leaves an
  h-perfect graph. Here `a` bounds the size of an obstruction, and `μ` the number of signatures that
  have an obstruction through any one vertex.
* `ncard_connected_sets_le`: in a graph of maximum degree at most `Δ`, at most `∑ j < a, Δ ^ (2j)`
  connected vertex sets with at most `a` vertices contain a given vertex.

**Proofs.** The first result is greedy: keep a set and discard the at most `a(μ - 1)` others that
meet it. The second applies it to the packings of `exists_hPerfect_deletion_of_signatures`. For the
third, a connected set with `j + 1` vertices is the vertex set of a closed walk of length `2j` from
`x`, built by adding a detour `t, y, t` for each new vertex `y`, and the walks of length `n` from `x`
have at most `Δ ^ n` vertex sets.

**Not Lean-checked:** the exact window counts `w_σ` of the paper (`4 q₀` stands in for the largest
one) and its sharper count `(eΔ)^j`. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- Greedy choice: if each member of `F` meets at most `k` other members, a pairwise disjoint
subfamily contains at least one in `1 + k` members. -/
lemma exists_disjoint_subfamily [DecidableEq V] {k : ℕ} (F : Finset (Finset V))
    (hF : ∀ A ∈ F, (F.filter fun B => B ≠ A ∧ ¬ Disjoint A B).card ≤ k) :
    ∃ Q ⊆ F, (Q : Set (Finset V)).PairwiseDisjoint id ∧ F.card ≤ (1 + k) * Q.card := by
  induction F using Finset.strongInduction with
  | _ F ih =>
  rcases F.eq_empty_or_nonempty with rfl | ⟨A, hA⟩
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  let F' := (F.erase A).filter fun B => Disjoint A B
  have hF' : F' ⊆ F := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
  have hA' : A ∉ F' := by simp [F']
  obtain ⟨Q, hQ, hd, hc⟩ := ih F' (Finset.ssubset_iff_subset_ne.2 ⟨hF', fun e => hA' (e ▸ hA)⟩)
    fun B hB => (Finset.card_le_card (Finset.filter_subset_filter _ hF')).trans (hF B (hF' hB))
  have hAQ : A ∉ Q := fun h => hA' (hQ h)
  refine ⟨insert A Q, Finset.insert_subset hA (hQ.trans hF'), ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hd.insert fun B hB _ => (Finset.mem_filter.1 (hQ hB)).2
  · have h1 := Finset.card_filter_add_card_filter_not (s := F.erase A) (fun B => Disjoint A B)
    have h2 := Finset.card_erase_add_one hA
    have h3 : (F.erase A).filter (fun B => ¬ Disjoint A B) =
        F.filter fun B => B ≠ A ∧ ¬ Disjoint A B := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    have h4 := hF A hA
    rw [h3] at h1
    change F'.card + _ = _ at h1
    rw [Finset.card_insert_of_notMem hAQ, mul_add, mul_one]
    omega

/-- **Result 1** (SIGFOLD2 §2, Lemma). Packings `P i` of several classes, where each vertex is met by
at most `μ` classes and each set has at most `a` vertices, contain one packing `Q` with
`∑ |P i| ≤ min(|N|, 1 + a(μ - 1)) |Q|`. -/
theorem exists_packing_of_local_multiplicity [DecidableEq V] {ι : Type*} [DecidableEq ι]
    (N : Finset ι) (P : ι → Finset (Finset V)) (cls : Finset V → ι) {a μ : ℕ}
    (hd : ∀ i ∈ N, (P i : Set (Finset V)).PairwiseDisjoint id)
    (hcls : ∀ i ∈ N, ∀ U ∈ P i, cls U = i) (ha : ∀ i ∈ N, ∀ U ∈ P i, U.card ≤ a)
    (hμ : ∀ x, (N.filter fun i => ∃ U ∈ P i, x ∈ U).card ≤ μ) :
    ∃ Q ⊆ N.biUnion P, (Q : Set (Finset V)).PairwiseDisjoint id ∧
      ∑ i ∈ N, (P i).card ≤ min N.card (1 + a * (μ - 1)) * Q.card := by
  rcases le_total N.card (1 + a * (μ - 1)) with h | h
  · rw [min_eq_left h]
    rcases N.eq_empty_or_nonempty with rfl | hN
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨i, hi, hm⟩ := N.exists_max_image (fun i => (P i).card) hN
    exact ⟨P i, Finset.subset_biUnion_of_mem P hi, hd i hi, by
      simpa using Finset.sum_le_card_nsmul N _ _ hm⟩
  rw [min_eq_right h]
  have hcard : (N.biUnion P).card = ∑ i ∈ N, (P i).card :=
    Finset.card_biUnion fun i hi j hj hij => Finset.disjoint_left.2 fun U hU hU' =>
      hij ((hcls i hi U hU).symm.trans (hcls j hj U hU'))
  rw [← hcard]
  refine exists_disjoint_subfamily _ fun A hA => ?_
  obtain ⟨i, hi, hAi⟩ := Finset.mem_biUnion.1 hA
  -- the classes other than `i` at the vertex `x`
  let M (x : V) : Finset ι := (N.filter fun j => ∃ U ∈ P j, x ∈ U).erase i
  have hM : ∀ x ∈ A, (M x).card ≤ μ - 1 := fun x hx => by
    have := Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hi, A, hAi, hx⟩ :
      i ∈ N.filter fun j => ∃ U ∈ P j, x ∈ U)
    have := hμ x
    simp only [M]
    omega
  have hsub : (N.biUnion P).filter (fun B => B ≠ A ∧ ¬ Disjoint A B) ⊆
      A.biUnion fun x => (M x).biUnion fun j => (P j).filter (x ∈ ·) := by
    intro B hB
    obtain ⟨hB, hne, hAB⟩ := Finset.mem_filter.1 hB
    obtain ⟨j, hj, hBj⟩ := Finset.mem_biUnion.1 hB
    obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.1 hAB
    have hji : j ≠ i := by
      rintro rfl
      exact hAB (hd j hj hAi hBj hne.symm)
    exact Finset.mem_biUnion.2 ⟨x, hxA, Finset.mem_biUnion.2 ⟨j,
      Finset.mem_erase.2 ⟨hji, Finset.mem_filter.2 ⟨hj, B, hBj, hxB⟩⟩,
      Finset.mem_filter.2 ⟨hBj, hxB⟩⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le_card_mul _ _ (μ - 1)
    fun x hx => ?_).trans (Nat.mul_le_mul_right _ (ha i hi A hAi)))
  refine (Finset.card_biUnion_le_card_mul _ _ 1 fun j hj => ?_).trans (by simpa using hM x hx)
  have hjN := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).1
  refine Finset.card_le_one.2 fun B hB B' hB' => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hB
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hB'
  by_contra hne
  exact Finset.disjoint_left.1 (hd j hjN h1 h3 hne) h2 h4

/-- **Result 2** (SIGFOLD2 §2, Theorem, with `4 * q₀` for the largest window count). In the setting
of `exists_hPerfect_deletion_of_signatures`, let each `q σ` be at most `q₀`, each obstruction have at
most `a` vertices, and at most `μ` signatures have an obstruction through any one vertex. Then the
number of signatures enters the bound only through `min(|N|, 1 + a(μ - 1))`. -/
theorem exists_hPerfect_deletion_of_local_multiplicity [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → ℤ} (hp : Function.Injective p) (l : V → V → ℤ ⊕ ℤ)
    (hl : ∀ u v, G.Adj u v → l u v = .inl (p u + p v) ∨ l u v = .inr |p u - p v|)
    (hsymm : ∀ u v, l u v = l v u)
    (N : Finset (Set (ℤ ⊕ ℤ))) (hN : ∀ U, IsObstruction G U → signature G l U ∈ N)
    {s₁ : Set (ℤ ⊕ ℤ) → ℤ} {B g q : Set (ℤ ⊕ ℤ) → ℕ}
    (hB : ∀ σ ∈ N, 0 < B σ ∧ 0 < g σ ∧ B σ ≤ g σ * q σ)
    (hS : ∀ σ ∈ N, ∀ s, .inl s ∈ σ → |s - s₁ σ| ≤ B σ ∧ (g σ : ℤ) ∣ s - s₁ σ)
    (hD : ∀ σ ∈ N, ∀ d : ℤ, .inr d ∈ σ → d ≤ B σ ∧ (g σ : ℤ) ∣ d)
    {q₀ a μ : ℕ} (hq₀ : ∀ σ ∈ N, q σ ≤ q₀) (ha : ∀ U, IsObstruction G U → U.card ≤ a)
    (hμ : ∀ x, {σ | ∃ U, IsObstruction G U ∧ x ∈ U ∧ signature G l U = σ}.ncard ≤ μ) :
    ∃ Q : Finset (Finset V), (Q : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ Q, IsObstruction G U) ∧
      ∃ C : Finset V, C.card ≤ 4 * q₀ * min N.card (1 + a * (μ - 1)) * Q.card ∧
        HPerfect (G.induce {v | v ∉ C}) := by
  classical
  obtain ⟨P, hd, hP, C, hC, hG⟩ :=
    exists_hPerfect_deletion_of_signatures hp l hl hsymm N hN hB hS hD
  obtain ⟨Q, hQ, hQd, hQc⟩ := exists_packing_of_local_multiplicity N P
    (fun U => signature G l U) hd (fun σ hσ U hU => (hP σ hσ U hU).1)
    (fun σ hσ U hU => ha U (hP σ hσ U hU).2) (μ := μ) fun x => by
      refine le_trans ?_ (hμ x)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun σ hσ => ?_)
        ((Set.finite_range fun U : Finset V => signature G l U).subset ?_)
      · obtain ⟨hσ, U, hU, hx⟩ := Finset.mem_filter.1 hσ
        exact ⟨U, (hP σ hσ U hU).2, hx, (hP σ hσ U hU).1⟩
      · rintro σ ⟨U, -, -, rfl⟩
        exact ⟨U, rfl⟩
  refine ⟨Q, hQd, fun U hU => ?_, C, hC.trans ?_, hG⟩
  · obtain ⟨σ, hσ, hU⟩ := Finset.mem_biUnion.1 (hQ hU)
    exact (hP σ hσ U hU).2
  · calc ∑ σ ∈ N, 4 * q σ * (P σ).card ≤ ∑ σ ∈ N, 4 * q₀ * (P σ).card :=
          Finset.sum_le_sum fun σ hσ => by gcongr; exact hq₀ σ hσ
      _ = 4 * q₀ * ∑ σ ∈ N, (P σ).card := by rw [Finset.mul_sum]
      _ ≤ 4 * q₀ * (min N.card (1 + a * (μ - 1)) * Q.card) := by gcongr
      _ = _ := by ring

/-- The vertex sets of walks of length `n` from `x` number at most `Δ ^ n`. -/
lemma exists_walk_supports [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) (n : ℕ) (x : V) :
    ∃ T : Finset (Finset V), T.card ≤ Δ ^ n ∧
      ∀ y, ∀ w : G.Walk x y, w.length = n → w.support.toFinset ∈ T := by
  classical
  induction n generalizing x with
  | zero =>
    refine ⟨{{x}}, by simp, fun y w hw => ?_⟩
    cases w with
    | nil => simp
    | cons _ _ => simp at hw
  | succ n ih =>
    choose T hT hw using ih
    refine ⟨(G.neighborFinset x).biUnion fun v => (T v).image (insert x), ?_, fun y w h => ?_⟩
    · refine (Finset.card_biUnion_le_card_mul _ _ (Δ ^ n)
        fun v _ => Finset.card_image_le.trans (hT v)).trans ?_
      rw [pow_succ']
      refine Nat.mul_le_mul_right _ (le_trans (le_of_eq ?_) (hΔ x))
      rw [← Set.ncard_coe_finset, coe_neighborFinset]
    · cases w with
      | nil => simp at h
      | @cons _ v _ hv w =>
        rw [Walk.length_cons, Nat.add_right_cancel_iff] at h
        rw [Walk.support_cons, List.toFinset_cons]
        exact Finset.mem_biUnion.2 ⟨v, (G.mem_neighborFinset x v).2 hv,
          Finset.mem_image_of_mem _ (hw v y w h)⟩

/-- A closed walk of length `2 * i` from `x` visits exactly `i + 1` vertices of a connected set with
more than `i` vertices. -/
lemma exists_closed_walk [DecidableEq V] {G : SimpleGraph V} {U : Finset V} {x : V} (hx : x ∈ U)
    (hU : (G.induce (U : Set V)).Connected) (i : ℕ) (hi : i < U.card) :
    ∃ w : G.Walk x x, w.length = 2 * i ∧ w.support.toFinset ⊆ U ∧
      w.support.toFinset.card = i + 1 := by
  induction i with
  | zero => exact ⟨.nil, rfl, by simpa using hx, by simp⟩
  | succ i ih =>
    obtain ⟨w, hl, hs, hc⟩ := ih (by omega)
    obtain ⟨z, hz, hzw⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt hi)
    -- an edge from the visited vertices to a new vertex of `U`
    obtain ⟨p⟩ := hU.preconnected ⟨x, hx⟩ ⟨z, hz⟩
    obtain ⟨⟨⟨⟨t, ht⟩, ⟨y, hy⟩⟩, hty⟩, -, h1, h2⟩ := p.exists_boundary_dart
      {v | v.1 ∈ w.support} w.start_mem_support (by simpa using hzw)
    have hty : G.Adj t y := hty
    have h1 : t ∈ w.support := h1
    have h2 : y ∉ w.support := h2
    -- the detour `t, y, t`
    let w' := (w.takeUntil t h1).append (.cons hty (.cons hty.symm (w.dropUntil t h1)))
    have hw' : w'.support.toFinset = insert y w.support.toFinset := by
      ext v
      have h3 : v ∈ w.support ↔ v ∈ (w.takeUntil t h1).support ∨ v ∈ (w.dropUntil t h1).support := by
        rw [← Walk.mem_support_append_iff, Walk.take_spec]
      have h4 := (w.dropUntil t h1).start_mem_support
      simp only [w', List.mem_toFinset, Walk.mem_support_append_iff, Walk.support_cons,
        List.mem_cons, Finset.mem_insert, h3]
      constructor
      · rintro (h | rfl | rfl | h)
        exacts [.inr (.inl h), .inr (.inr h4), .inl rfl, .inr (.inr h)]
      · rintro (h | h | h)
        exacts [.inr (.inr (.inl h)), .inl h, .inr (.inr (.inr h))]
    refine ⟨w', ?_, ?_, ?_⟩
    · have := congrArg Walk.length (w.take_spec h1)
      rw [Walk.length_append] at this
      simp only [w', Walk.length_append, Walk.length_cons]
      omega
    · rw [hw']
      exact Finset.insert_subset hy hs
    · rw [hw', Finset.card_insert_of_notMem (by simpa using h2), hc]

/-- **Result 3.** In a graph of maximum degree at most `Δ`, at most `∑ j < a, Δ ^ (2 * j)` connected
vertex sets with at most `a` vertices contain a given vertex. -/
theorem ncard_connected_sets_le [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) (x : V) (a : ℕ) :
    {U : Finset V | x ∈ U ∧ U.card ≤ a ∧ (G.induce (U : Set V)).Connected}.ncard ≤
      ∑ j ∈ Finset.range a, Δ ^ (2 * j) := by
  classical
  choose T hT hw using fun n => exists_walk_supports hΔ n x
  have hsub : {U : Finset V | x ∈ U ∧ U.card ≤ a ∧ (G.induce (U : Set V)).Connected} ⊆
      ((Finset.range a).biUnion fun j => T (2 * j) : Finset (Finset V)) := by
    rintro U ⟨hx, hc, hU⟩
    have hpos := Finset.card_pos.2 ⟨x, hx⟩
    obtain ⟨w, hl, hs, hcw⟩ := exists_closed_walk hx hU (U.card - 1) (by omega)
    have e := Finset.eq_of_subset_of_card_le hs (by omega)
    have hm := hw _ x w hl
    rw [e] at hm
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨U.card - 1, Finset.mem_range.2 (by omega), hm⟩)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hT _)

end ErdosSwarm.Erdos530HPerfect
