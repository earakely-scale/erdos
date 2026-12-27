import ErdosSwarm.Erdos530HPerfectPieces

/-!
# Erdős #530 BOUND P9ee: connected sets through a vertex, and blown-up odd antiholes

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD6.md` §2 and `SIGFOLD7.md` §1.

**Lean-checked here:**

* `mul_ncard_connected_le`: in a finite graph of maximum degree at most `Δ`, the number `c` of
  connected vertex sets of size `j ≥ 1` through a given vertex satisfies
  `j * c ≤ (Δ * j).choose (j - 1)`.
* `not_hPerfect_compl_cycleGraph`: the complement of the cycle on `2 * k + 1` vertices is not
  h-perfect for `k ≥ 3`.
* `pow_le_ncard_antiholes`: blow that complement up along `f`, with `v₀` over `0` and at least
  `t` vertices over every other index. Then at least `t ^ (2 * k)` vertex sets of size `2 * k + 1`
  through `v₀` induce graphs that are not h-perfect.

**The count.** Grow the set from `x` and decide the vertices next to it one at a time. Rejecting a
vertex uses up one of `m` open places; accepting it uses up one and opens at most `Δ` new ones. So
`n` more vertices can be added in at most `exploreCount Δ n m` ways, and this number satisfies
`(m + Δ * n) * exploreCount Δ n m = m * (m + Δ * n).choose n`.

**Not Lean-checked:** the terminal outputs of the two notes and the values of `μ` on them, and that
the odd antiholes are minimal, that is, that their proper induced subgraphs are h-perfect. No bound
for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- The number of ways to accept `n` vertices when `m` places are open and each accepted vertex
opens `Δ` new ones. -/
def exploreCount (Δ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, m + 1 => exploreCount Δ (n + 1) m + exploreCount Δ n (m + Δ)

/-- The closed form of `exploreCount`. -/
lemma exploreCount_mul (Δ n m : ℕ) :
    (m + Δ * n) * exploreCount Δ n m = m * (m + Δ * n).choose n := by
  induction n generalizing m with
  | zero => simp [exploreCount]
  | succ n ihn =>
    induction m with
    | zero => simp [exploreCount]
    | succ m ihm =>
      have h1 := ihn (m + Δ)
      rw [show m + Δ + Δ * n = m + Δ * (n + 1) by ring] at h1
      obtain ⟨M, hM⟩ : ∃ M, M = m + Δ * (n + 1) := ⟨_, rfl⟩
      rw [show m + 1 + Δ * (n + 1) = M + 1 by omega, exploreCount, Nat.choose_succ_succ]
      rw [← hM] at h1 ihm
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · have hm : m = 0 := by omega
        have hd : Δ = 0 := by
          rcases Nat.mul_eq_zero.1 (by omega : Δ * (n + 1) = 0) with h | h
          exacts [h, by omega]
        subst hm hd h0
        cases n <;> simp [exploreCount]
      · have h2 : ((M.choose (n + 1) : ℕ) : ℤ) * (n + 1) = M.choose n * (M - n) := by
          rcases le_or_gt n M with h | h
          · have := Nat.choose_succ_right_eq M n
            zify [h] at this
            exact this
          · simp [Nat.choose_eq_zero_of_lt h,
              Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self n))]
        have hM0 : (M : ℤ) ≠ 0 := by exact_mod_cast h0.ne'
        zify at h1 ihm hM ⊢
        refine mul_left_cancel₀ hM0 ?_
        linear_combination ((M : ℤ) + 1) * ihm + ((M : ℤ) + 1) * h1 - (Δ : ℤ) * h2 +
          (M.choose n + M.choose (n + 1) : ℤ) * (-hM)

/-- The sets that can be grown from `x` along edges of `G`. -/
def Grows (G : SimpleGraph V) (x : V) (U : Finset V) : Prop :=
  ∀ A : Finset V, x ∈ A → A ⊂ U → ∃ a ∈ A, ∃ u ∈ U, u ∉ A ∧ G.Adj a u

lemma grows_of_connected {G : SimpleGraph V} {x : V} {U : Finset V} (hx : x ∈ U)
    (hU : (G.induce (U : Set V)).Connected) : Grows G x U := by
  intro A hA hAU
  obtain ⟨z, hz, hzA⟩ := Finset.exists_of_ssubset hAU
  obtain ⟨p⟩ := hU.preconnected ⟨x, hx⟩ ⟨z, hz⟩
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨u, hu⟩⟩, hau⟩, -, h1, h2⟩ := p.exists_boundary_dart
    {v | v.1 ∈ A} hA hzA
  exact ⟨a, h1, u, hu, h2, hau⟩

/-- If `A` is accepted, `B` is rejected and at most `m` undecided vertices are next to `A`, then at
most `exploreCount Δ n m` sets add `n` vertices to `A`. -/
lemma card_grows_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) {x : V} (n m : ℕ) (A B : Finset V) (hx : x ∈ A)
    (hm : {v | v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, G.Adj a v}.ncard ≤ m) :
    {U : Finset V | Grows G x U ∧ A ⊆ U ∧ Disjoint U B ∧ U.card = A.card + n}.ncard ≤
      exploreCount Δ n m := by
  induction n generalizing m A B with
  | zero =>
    rw [exploreCount, ← Set.ncard_singleton A]
    refine Set.ncard_le_ncard ?_
    rintro U ⟨-, hAU, -, hc⟩
    exact (Finset.eq_of_subset_of_card_le hAU (by omega)).symm
  | succ n ihn =>
    -- with no undecided vertex next to `A`, nothing can be added
    have hne : ∀ B : Finset V, ∀ U ∈ {U : Finset V | Grows G x U ∧ A ⊆ U ∧ Disjoint U B ∧
        U.card = A.card + (n + 1)}, {v | v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, G.Adj a v}.Nonempty := by
      rintro B U ⟨hU, hAU, hB, hc⟩
      obtain ⟨a, ha, u, hu, huA, hau⟩ := hU A hx
        (hAU.ssubset_of_ne (by rintro rfl; omega))
      exact ⟨u, huA, Finset.disjoint_left.1 hB hu, a, ha, hau⟩
    induction m generalizing B with
    | zero =>
      rw [exploreCount, Nat.le_zero, Set.ncard_eq_zero]
      refine Set.eq_empty_of_forall_notMem fun U hU => ?_
      have := (Set.ncard_pos).2 (hne B U hU)
      omega
    | succ m ihm =>
      rcases Set.eq_empty_or_nonempty {v | v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, G.Adj a v} with h0 | ⟨s, hs⟩
      · rw [Set.eq_empty_of_forall_notMem fun U hU => (hne B U hU).ne_empty h0]
        simp
      have hs' := Set.ncard_sdiff_singleton_add_one hs
      have h1 := ihm (insert s B) (by
        refine (Set.ncard_le_ncard (t := {v | v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, G.Adj a v} \ {s}) ?_).trans
          (by omega)
        rintro v ⟨hA, hB, ha⟩
        rw [Finset.mem_insert, not_or] at hB
        exact ⟨⟨hA, hB.2, ha⟩, hB.1⟩)
      have h2 := ihn (m + Δ) (insert s A) B (Finset.mem_insert_of_mem hx) (by
        refine (Set.ncard_le_ncard
          (t := ({v | v ∉ A ∧ v ∉ B ∧ ∃ a ∈ A, G.Adj a v} \ {s}) ∪ G.neighborSet s) ?_).trans
          ((Set.ncard_union_le _ _).trans (by have := hΔ s; omega))
        rintro v ⟨hA, hB, a, ha, hav⟩
        rw [Finset.mem_insert, not_or] at hA
        rcases Finset.mem_insert.1 ha with rfl | ha
        exacts [.inr hav, .inl ⟨⟨hA.2, hB, a, ha, hav⟩, hA.1⟩])
      rw [exploreCount]
      refine (Set.ncard_le_ncard ?_).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add h1 h2))
      rintro U ⟨hU, hAU, hB, hc⟩
      by_cases h : s ∈ U
      · refine .inr ⟨hU, Finset.insert_subset h hAU, hB, ?_⟩
        rw [Finset.card_insert_of_notMem hs.1]
        omega
      · exact .inl ⟨hU, hAU, Finset.disjoint_insert_right.2 ⟨h, hB⟩, hc⟩

/-- **Result 1.** In a graph of maximum degree at most `Δ`, at most `(Δ * j).choose (j - 1) / j`
connected sets of `j` vertices contain a given vertex. -/
theorem mul_ncard_connected_le [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) (x : V) {j : ℕ} (hj : 1 ≤ j) :
    j * {U : Finset V | x ∈ U ∧ U.card = j ∧ (G.induce (U : Set V)).Connected}.ncard ≤
      (Δ * j).choose (j - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have h := card_grows_le hΔ (x := x) n Δ {x} ∅ (Finset.mem_singleton_self x) (by
    refine (Set.ncard_le_ncard (t := G.neighborSet x) ?_).trans (hΔ x)
    rintro v ⟨-, -, a, ha, hav⟩
    rw [Finset.mem_singleton] at ha
    exact ha ▸ hav)
  have hsub : {U : Finset V | x ∈ U ∧ U.card = n + 1 ∧ (G.induce (U : Set V)).Connected} ⊆
      {U : Finset V | Grows G x U ∧ {x} ⊆ U ∧ Disjoint U ∅ ∧ U.card = ({x} : Finset V).card + n} :=
    fun U ⟨hx, hc, hU⟩ => ⟨grows_of_connected hx hU, Finset.singleton_subset_iff.2 hx,
      Finset.disjoint_empty_right U, by rw [Finset.card_singleton]; omega⟩
  refine (Nat.mul_le_mul_left _ ((Set.ncard_le_ncard hsub).trans h)).trans ?_
  have key := exploreCount_mul Δ n Δ
  rw [show Δ + Δ * n = Δ * (n + 1) by ring] at key
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos Δ with rfl | hpos
  · cases n <;> simp [exploreCount]
  · rw [mul_assoc] at key
    exact (Nat.eq_of_mul_eq_mul_left hpos key).le

/-- A clique of a cycle on at least four vertices has at most two vertices. -/
lemma card_clique_cycleGraph_le {n : ℕ} (hn : 4 ≤ n) {K : Finset (Fin n)}
    (hK : (cycleGraph n).IsClique (K : Set (Fin n))) : K.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  have key : ∀ u v : Fin n, (cycleGraph n).Adj u v → u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = n) ∨ (v.val = 0 ∧ u.val + 1 = n) := by
    have hd : ∀ u v : Fin n, (u - v).val = 1 → v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = n) := by
      intro u v h
      have hu := u.2
      have hv := v.2
      rw [Fin.sub_def] at h
      change (n - v.val + u.val) % n = 1 at h
      rcases le_or_gt v.val u.val with h' | h'
      · rw [show n - v.val + u.val = n + (u.val - v.val) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
    intro u v h
    rw [cycleGraph_adj'] at h
    rcases h with h | h
    · have := hd u v h
      omega
    · have := hd v u h
      omega
  have h1 := key a b (hK ha hb hab)
  have h2 := key a c (hK ha hc hac)
  have h3 := key b c (hK hb hc hbc)
  omega

/-- **Result 2.** The odd antihole on `2 * k + 1 ≥ 7` vertices is not h-perfect. -/
theorem not_hPerfect_compl_cycleGraph {k : ℕ} (hk : 3 ≤ k) :
    ¬ HPerfect (cycleGraph (2 * k + 1))ᶜ := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj : (2 : ℚ) ≤ j := by exact_mod_cast (by omega : 2 ≤ j)
  have hj0 : (0 : ℚ) < j + 1 := by linarith
  refine not_hPerfect_of_cert (x := fun _ => 1 / ((j : ℚ) + 1)) ⟨fun _ => by positivity,
    fun K hK => ?_, fun v c hc _ => ?_⟩ (fun _ => 1) fun S hS => ?_
  · -- a clique is a stable set of the cycle
    have hI : (cycleGraph (2 * j + 3)).IsIndepSet (K : Set (Fin (2 * j + 3))) :=
      fun a ha b hb hab hadj => (hK ha hb hab).2 hadj
    have := sum_cycleGraph_le (inHStab_indicator hI)
    simp only [Set.indicator_apply, Finset.mem_coe, Pi.one_apply, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at this
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one hj0]
    exact this
  · have h : (3 : ℚ) ≤ c.length := by exact_mod_cast hc.three_le_length
    simp only [List.map_const', List.sum_replicate, List.length_tail, Walk.length_support,
      Nat.add_sub_cancel, nsmul_eq_mul]
    rw [mul_one_div, div_le_iff₀ hj0]
    nlinarith
  · -- a stable set is a clique of the cycle
    have h : (S.card : ℚ) ≤ 2 := by
      exact_mod_cast card_clique_cycleGraph_le (by omega) (K := S) fun a ha b hb hab => by
        by_contra hadj
        exact hS ha hb hab ⟨hab, hadj⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    refine h.trans_lt ?_
    rw [one_mul, mul_one_div, lt_div_iff₀ hj0]
    push_cast
    linarith

/-- **Result 3.** In a blow-up of the odd antihole on `2 * k + 1 ≥ 7` vertices with `v₀` over `0`
and at least `t` vertices over every other index, at least `t ^ (2 * k)` sets of `2 * k + 1`
vertices through `v₀` induce graphs that are not h-perfect. -/
theorem pow_le_ncard_antiholes [Fintype V] {k t : ℕ} (hk : 3 ≤ k)
    (f : V → Fin (2 * k + 1)) (v₀ : V) (h0 : f v₀ = 0)
    (ht : ∀ i, i ≠ 0 → t ≤ {v | f v = i}.ncard) :
    t ^ (2 * k) ≤ {U : Finset V | v₀ ∈ U ∧ U.card = 2 * k + 1 ∧
      ¬ HPerfect (((cycleGraph (2 * k + 1))ᶜ.comap f).induce (U : Set V))}.ncard := by
  classical
  -- one vertex from each part, and `v₀` from its own
  let P : Fin (2 * k + 1) → Finset V := fun i =>
    if i = 0 then {v₀} else Finset.univ.filter fun v => f v = i
  have hP : ∀ g ∈ Fintype.piFinset P, ∀ i, f (g i) = i := by
    intro g hg i
    have := Fintype.mem_piFinset.1 hg i
    by_cases h : i = 0
    · subst h
      simp only [P, if_true, Finset.mem_singleton] at this
      rw [this, h0]
    · simpa [P, h] using this
  have hinj : Set.InjOn (fun g : Fin (2 * k + 1) → V => Finset.univ.image g)
      (Fintype.piFinset P : Finset (Fin (2 * k + 1) → V)) := by
    intro g hg g' hg' h
    funext i
    have h : Finset.univ.image g = Finset.univ.image g' := h
    have hi : g i ∈ Finset.univ.image g' :=
      h ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 hi
    have e := congrArg f hi'
    rw [hP g' hg', hP g hg] at e
    rw [← hi', e]
  have hcard : t ^ (2 * k) ≤ (Fintype.piFinset P).card := by
    rw [Fintype.card_piFinset, Fin.prod_univ_succ]
    have h1 : ∀ i : Fin (2 * k), t ≤ (P i.succ).card := fun i => by
      have := ht i.succ (Fin.succ_ne_zero i)
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at this
      simpa [P, Fin.succ_ne_zero] using this
    calc t ^ (2 * k) = ∏ _i : Fin (2 * k), t := by simp
      _ ≤ ∏ i : Fin (2 * k), (P i.succ).card := Finset.prod_le_prod' fun i _ => h1 i
      _ = _ := by simp [P]
  refine hcard.trans ?_
  rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_
  intro U hU
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hU)
  have hfg := hP g hg
  have ginj : Function.Injective g := fun a b h => by rw [← hfg a, ← hfg b, h]
  refine ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, ?_⟩, ?_, fun h => ?_⟩
  · simpa [P] using Fintype.mem_piFinset.1 hg 0
  · rw [Finset.card_image_of_injective _ ginj, Finset.card_univ, Fintype.card_fin]
  · refine not_hPerfect_compl_cycleGraph hk (h.of_embedding
      ⟨⟨fun i => ⟨g i, by simp⟩, fun a b h => ginj (congrArg Subtype.val h)⟩, ?_⟩)
    intro a b
    change (cycleGraph (2 * k + 1))ᶜ.Adj (f (g a)) (f (g b)) ↔ _
    rw [hfg, hfg]

end ErdosSwarm.Erdos530HPerfect
