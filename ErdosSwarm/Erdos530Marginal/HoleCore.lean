import ErdosSwarm.Erdos530Marginal.CliqueCore

/-!
# Erdős #530 P9fj: only vertices on odd holes, or with twice the excess degree, matter

`CliqueCore.lean` restores a vertex `v` if some clique `Q ∋ v` has
`min 1 (#Q δ) + #(N(v) \ Q) δ ≤ a`. Here a vertex that lies on no odd hole (chordless cycle of odd
length at least `5`) is restored already if the left side is at most `2 a - 1`. For a full clique
row this allows `2 (a - 1) / δ` neighbours outside `Q` instead of `(a - 1) / δ`.

Write the point without `v` as an average of independent sets, as many as possible of them without
a neighbour of `v`. If two of the sets contain exactly one neighbour of `v` each, `u` and `w`, and
`u`, `w` are distinct and not adjacent, then swapping the two sets on the component of `u` frees
one set, unless a chordless path in their union closes to an odd hole through `v`. So the single
neighbours form a clique with `v`, and the clique row bounds their number. All other sets that
meet the neighbourhood of `v` meet it at least twice.

* `onOddHole_of_walk` and `exists_kempe_swap` are the two halves of the swap argument.
* `isAverage_of_mem_stab` and `IsAverage.mem_stab`: rational points of the stable-set polytope are
  the averages of finite families of independent sets.
* `mem_stab_of_update_zero_of_no_oddHole` restores the coordinate at `v`.
* `ApproxCliqueTight.of_erase_of_no_oddHole` restores the vertex `v`.
* `exists_deletion_of_holeDense` and `limsup_le_of_deletion_holeDense`: the deletion hypothesis is
  needed only for clique-dense sets in which every vertex that is restorable at level `2 a - 1`
  lies on an odd hole.

The deletion hypothesis for the remaining sets is open. The unconditional upper bound on the
limsup stays `√(2/3)` (`MainTwoThirds.limsup_le_sqrt_two_thirds`).
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset SimpleGraph
open scoped Classical
variable {V : Type*}

/-- `v` lies on an odd hole of `G[Z]`: a chordless cycle of odd length at least `5` in `Z`. -/
def OnOddHole (G : SimpleGraph V) (Z : Set V) (v : V) : Prop :=
  ∃ c : G.Walk v v, c.IsCycle ∧ c.IsChordless ∧ Odd c.length ∧ 5 ≤ c.length ∧
    ∀ u ∈ c.support, u ∈ Z

/-- Let `I` and `J` be independent sets without `v`, whose only neighbours of `v` are `u` and `w`,
respectively. If `u` and `w` are distinct, not adjacent, and joined by a walk in `I ∪ J`, then `v`
lies on an odd hole. -/
theorem onOddHole_of_walk {G : SimpleGraph V} {v u w : V} {I J : Set V} (hI : G.IsIndepSet I)
    (hJ : G.IsIndepSet J) (hvI : v ∉ I) (hvJ : v ∉ J) (hu : u ∈ I) (hvu : G.Adj v u)
    (hvw : G.Adj v w) (hIu : ∀ z ∈ I, G.Adj v z → z = u) (hJw : ∀ z ∈ J, G.Adj v z → z = w)
    (huw : u ≠ w) (hn : ¬ G.Adj u w) (h : ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∈ I ∪ J) :
    OnOddHole G Set.univ v := by
  -- a shortest such walk
  have hex : ∃ n, ∃ p : G.Walk u w, p.length = n ∧ ∀ z ∈ p.support, z ∈ I ∪ J :=
    let ⟨p, hp⟩ := h; ⟨_, p, rfl, hp⟩
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk u w, (∀ z ∈ q.support, z ∈ I ∪ J) → p.length ≤ q.length :=
    fun q hq => hlen ▸ Nat.find_min' hex ⟨q, rfl, hq⟩
  have hpath : p.IsPath := by
    have := hmin p.bypass fun z hz => hp z (p.support_bypass_subset_support hz)
    rw [← p.bypass_eq_self_of_length_le_length_bypass this]
    exact p.bypass_isPath
  have hshort : ∀ i j, i < j → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) → j = i + 1 := by
    intro i j hij hj hadj
    have := hmin ((p.take i).append ((p.drop j).cons hadj)) fun z hz => by
      rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      · exact hp z (p.isSubwalk_take i |>.support_subset hz)
      · exact hp _ (p.getVert_mem_support i)
      · exact hp z (p.isSubwalk_drop j |>.support_subset hz)
    simp only [Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length] at this
    omega
  -- the walk alternates between `I` and `J`
  have halt : ∀ i ≤ p.length, (Even i → p.getVert i ∈ I) ∧ (¬ Even i → p.getVert i ∈ J) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun _ => by simpa using hu, fun h => absurd Even.zero h⟩
    | succ i ih =>
      intro hi
      have hadj := p.adj_getVert_succ (i := i) (by omega)
      have hm := hp _ (p.getVert_mem_support (i + 1))
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [Nat.even_add_one, not_not]
      refine ⟨fun he => hm.resolve_right fun h => ?_, fun he => hm.resolve_left fun h => ?_⟩
      · exact hJ (h2 he) h hadj.ne hadj
      · exact hI (h1 he) h hadj.ne hadj
  have hodd : ¬ Even p.length := fun he => huw <| by
    have := (halt _ le_rfl).1 he
    rw [p.getVert_length] at this
    exact (hIu w this hvw).symm
  have h1 : p.length ≠ 1 := fun e => hn (p.adj_of_length_eq_one e)
  have hvp : v ∉ p.support := fun hv => (hp v hv).elim hvI hvJ
  have hvN : ∀ z ∈ p.support, G.Adj v z → z = u ∨ z = w := fun z hz hadj =>
    (hp z hz).imp (fun h => hIu z h hadj) fun h => hJw z h hadj
  refine ⟨(p.concat hvw.symm).cons hvu, ?_, ?_, ?_, ?_, fun _ _ => Set.mem_univ _⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨hpath.concat hvp hvw.symm, fun he => ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hvp (p.fst_mem_support_of_mem_edges he)
    · rcases Sym2.eq_iff.1 he with ⟨e, -⟩ | ⟨-, e⟩
      · exact hvw.ne e
      · exact huw e
  · have hpp : ∀ y ∈ p.support, ∀ z ∈ p.support, G.Adj y z → s(y, z) ∈ p.edges := by
      have key : ∀ i j, i < j → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) →
          s(p.getVert i, p.getVert j) ∈ p.edges := by
        intro i j hij hj hadj
        obtain rfl := hshort i j hij hj hadj
        exact p.toSubgraph_adj_iff.2 ⟨i, rfl, by omega⟩ |> (p.mem_edges_toSubgraph).1
      intro y hy z hz hadj
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hy
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 hz
      rcases lt_trichotomy i j with h | rfl | h
      · exact key i j h hj hadj
      · exact absurd hadj (G.irrefl)
      · rw [Sym2.eq_swap]; exact key j i h hi hadj.symm
    have hvz : ∀ z ∈ p.support, G.Adj v z → s(v, z) ∈ ((p.concat hvw.symm).cons hvu).edges := by
      intro z hz hadj
      rcases hvN z hz hadj with rfl | rfl
      · simp
      · simp [Walk.edges_concat, Sym2.eq_swap]
    have hs : ∀ z ∈ ((p.concat hvw.symm).cons hvu).support, z = v ∨ z ∈ p.support := by
      intro z hz
      simp only [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hz
      tauto
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro y z hy hz hadj
    rcases hs y hy with rfl | hy' <;> rcases hs z hz with rfl | hz'
    · exact absurd hadj (G.irrefl)
    · exact hvz z hz' hadj
    · rw [Sym2.eq_swap]; exact hvz y hy' hadj.symm
    · simp [Walk.edges_concat, hpp y hy' z hz' hadj]
  · rw [Walk.length_cons, Walk.length_concat, ← Nat.not_even_iff_odd]
    simpa [Nat.even_add_one] using hodd
  · rw [Walk.length_cons, Walk.length_concat]
    have : p.length ≠ 0 := fun h => hodd (by simp [h])
    have : p.length ≠ 2 := fun h => hodd (by simp [h])
    omega

/-- **Kempe swap.** With `I`, `J`, `u`, `w` as in `onOddHole_of_walk`, suppose that `v` lies on no
odd hole. Then `I` and `J` can be exchanged for independent sets `I'` and `J'` with the same
sum of indicators, such that `I'` contains no neighbour of `v`. -/
theorem exists_kempe_swap {G : SimpleGraph V} {v u w : V} {I J : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hJ : G.IsIndepSet (J : Set V)) (hvI : v ∉ I) (hvJ : v ∉ J)
    (hu : u ∈ I) (hvu : G.Adj v u) (hvw : G.Adj v w) (hIu : ∀ z ∈ I, G.Adj v z → z = u)
    (hJw : ∀ z ∈ J, G.Adj v z → z = w) (huw : u ≠ w) (hn : ¬ G.Adj u w)
    (hv : ¬ OnOddHole G Set.univ v) :
    ∃ I' J' : Finset V, G.IsIndepSet (I' : Set V) ∧ G.IsIndepSet (J' : Set V) ∧
      v ∉ I' ∧ v ∉ J' ∧ (∀ z ∈ I', ¬ G.Adj v z) ∧
      ∀ z, ((if z ∈ I' then 1 else 0) + if z ∈ J' then 1 else 0 : ℚ) =
        (if z ∈ I then 1 else 0) + if z ∈ J then 1 else 0 := by
  -- `C` is the component of `u` in `G[I ∪ J]`
  let C : V → Prop := fun z => ∃ p : G.Walk u z, ∀ t ∈ p.support, t ∈ (I : Set V) ∪ J
  have hCu : C u := ⟨.nil, by simp [hu]⟩
  have hCw : ¬ C w := fun h => hv (onOddHole_of_walk hI hJ (by simpa) (by simpa) (by simpa)
    hvu hvw (by simpa using hIu) (by simpa using hJw) huw hn h)
  have hC : ∀ y z, C y → G.Adj y z → z ∈ (I : Set V) ∪ J → C z := by
    rintro y z ⟨p, hp⟩ hadj hz
    refine ⟨p.concat hadj, fun t ht => ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · exact hp t ht
    · exact hz
  have ind : ∀ A B : Finset V, G.IsIndepSet (A : Set V) → G.IsIndepSet (B : Set V) →
      A ⊆ I ∪ J → B ⊆ I ∪ J →
      G.IsIndepSet ((A.filter (¬ C ·) ∪ B.filter C : Finset V) : Set V) := by
    intro A B hA hB hAs hBs y hy z hz hyz hadj
    have hs : ∀ t, t ∈ I ∪ J → t ∈ (I : Set V) ∪ J := fun t ht => by simpa using ht
    simp only [coe_union, coe_filter, Set.mem_union, Set.mem_ofPred_eq] at hy hz
    rcases hy with ⟨hy, hyC⟩ | ⟨hy, hyC⟩ <;> rcases hz with ⟨hz, hzC⟩ | ⟨hz, hzC⟩
    · exact hA hy hz hyz hadj
    · exact hyC (hC z y hzC hadj.symm (hs _ (hAs hy)))
    · exact hzC (hC y z hyC hadj (hs _ (hAs hz)))
    · exact hB hy hz hyz hadj
  refine ⟨I.filter (¬ C ·) ∪ J.filter C, J.filter (¬ C ·) ∪ I.filter C,
    ind I J hI hJ subset_union_left subset_union_right,
    ind J I hJ hI subset_union_right subset_union_left, by simp [hvI, hvJ], by simp [hvI, hvJ],
    fun z hz hadj => ?_, fun z => ?_⟩
  · simp only [mem_union, mem_filter] at hz
    rcases hz with ⟨hz, hzC⟩ | ⟨hz, hzC⟩
    · exact hzC (hIu z hz hadj ▸ hCu)
    · exact hCw (hJw z hz hadj ▸ hzC)
  · by_cases h : C z <;> simp [h, add_comm]

/-- `y` is the average of the indicators of a finite family of independent sets. -/
def IsAverage (G : SimpleGraph V) (y : V → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → Finset V),
    (∀ i, G.IsIndepSet (g i : Set V)) ∧
      ∀ z, ∑ i, (if z ∈ g i then 1 else 0 : ℚ) = Fintype.card ι * y z

/-- Every rational point of the stable-set polytope is an average of indicators. -/
theorem isAverage_of_mem_stab [Finite V] {G : SimpleGraph V} {y : V → ℚ} (hy : y ∈ stab G) :
    IsAverage G y := by
  cases nonempty_fintype V
  suffices h : Convex ℚ {y | IsAverage G y} by
    refine convexHull_min ?_ h hy
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨Unit, inferInstance, inferInstance, fun _ => S.toFinset, by simpa using hS, fun z => ?_⟩
    simp [Set.indicator_apply]
  rintro y ⟨ι, _, _, g, hg, hy⟩ z ⟨κ, _, _, k, hk, hz⟩ a b ha hb hab
  let p := a.num.toNat * b.den * Fintype.card κ
  let q := b.num.toNat * a.den * Fintype.card ι
  have ea : (a.num.toNat : ℚ) = a * a.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 ha)
  have eb : (b.num.toNat : ℚ) = b * b.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hb)
  have hι : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hκ : (0 : ℚ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hda : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hdb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  have hcard : (Fintype.card ((Fin p × ι) ⊕ (Fin q × κ)) : ℚ) =
      a.den * b.den * Fintype.card ι * Fintype.card κ := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, p, q]
    push_cast
    rw [ea, eb]
    linear_combination (a.den * b.den * Fintype.card ι * Fintype.card κ : ℚ) * hab
  refine ⟨(Fin p × ι) ⊕ (Fin q × κ), inferInstance, ?_, Sum.elim (fun i => g i.2) fun i => k i.2,
    ?_, fun t => ?_⟩
  · rw [← Fintype.card_pos_iff]
    have : (0 : ℚ) < Fintype.card ((Fin p × ι) ⊕ (Fin q × κ)) := by rw [hcard]; positivity
    exact_mod_cast this
  · rintro (i | i)
    · exact hg i.2
    · exact hk i.2
  · rw [hcard, Fintype.sum_sum_type]
    change ∑ i : Fin p × ι, (if t ∈ g i.2 then 1 else 0 : ℚ) +
      ∑ i : Fin q × κ, (if t ∈ k i.2 then 1 else 0 : ℚ) = _
    simp only [Fintype.sum_prod_type, hy, hz, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [ea, eb]
    ring

/-- An average of indicators of independent sets lies in the stable-set polytope. -/
theorem IsAverage.mem_stab {G : SimpleGraph V} {y : V → ℚ} (hy : IsAverage G y) : y ∈ stab G := by
  obtain ⟨ι, _, _, g, hg, hy⟩ := hy
  have hι : (Fintype.card ι : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have := (convex_convexHull ℚ {x | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}).sum_mem
    (t := univ) (w := fun _ : ι => (1 / Fintype.card ι : ℚ))
    (z := fun i => (g i : Set V).indicator (1 : V → ℚ)) (fun _ _ => by positivity) (by simp [hι])
    fun i _ => subset_convexHull ℚ _ ⟨_, hg i, rfl⟩
  refine (congrArg (· ∈ stab G) (funext fun z => ?_)).mpr this
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, Set.indicator_apply, mem_coe, Pi.one_apply]
  rw [hy z]
  field_simp

/-- **Restoring a vertex on no odd hole.** Let `y ≥ 0`, let every clique have weight at most `b`,
and let `y` with the coordinate at `v` set to `0` lie in the stable-set polytope. If `v` lies on no
odd hole, and `v` and its neighbours have total weight at most `2 - b`, then `y` lies in the
stable-set polytope. -/
theorem mem_stab_of_update_zero_of_no_oddHole [Fintype V] {G : SimpleGraph V} {y : V → ℚ} {v : V}
    {b : ℚ} (h0 : ∀ u, 0 ≤ y u) (hy : Function.update y v 0 ∈ stab G)
    (hK : ∀ K : Finset V, G.IsClique (K : Set V) → ∑ u ∈ K, y u ≤ b)
    (hv : ¬ OnOddHole G Set.univ v) (hs : y v + ∑ u ∈ G.neighborFinset v, y u ≤ 2 - b) :
    y ∈ stab G := by
  obtain ⟨ι, _, _, g₀, hg₀, hc₀⟩ := isAverage_of_mem_stab hy
  let good : (ι → Finset V) → Prop := fun g => (∀ i, G.IsIndepSet (g i : Set V)) ∧
    (∀ i, v ∉ g i) ∧ ∀ z ≠ v, ∑ i, (if z ∈ g i then 1 else 0 : ℚ) = Fintype.card ι * y z
  -- the members of the family without neighbours of `v`
  let F : (ι → Finset V) → Finset ι := fun g => univ.filter fun i => ∀ z ∈ g i, ¬ G.Adj v z
  have h₀ : good g₀ := by
    refine ⟨hg₀, fun i hi => ?_, fun z hz => by rw [hc₀, Function.update_of_ne hz]⟩
    have h1 := hc₀ v
    rw [Function.update_self, mul_zero] at h1
    have := (sum_eq_zero_iff_of_nonneg fun i _ => by split_ifs <;> simp).1 h1 i (mem_univ i)
    simp [hi] at this
  -- choose a family with as many of them as possible
  obtain ⟨g, hg, hmax⟩ := (univ.filter good).exists_max_image (fun g => (F g).card)
    ⟨g₀, by simpa using h₀⟩
  obtain ⟨hgI, hgv, hgc⟩ : good g := by simpa using hg
  -- the neighbours of `v` that are the only one in some member
  let one : ι → V → Prop := fun i u => G.Adj v u ∧ u ∈ g i ∧ ∀ z ∈ g i, G.Adj v z → z = u
  let Q : Finset V := univ.filter fun u => ∃ i, one i u
  have hQ : ∀ i j u w, one i u → one j w → u ≠ w → G.Adj u w := by
    intro i j u w hu hw huw
    by_contra hn
    have hij : i ≠ j := by
      rintro rfl
      exact huw (hw.2.2 u hu.2.1 hu.1)
    obtain ⟨I', J', hI', hJ', hvI', hvJ', hI'N, hsum⟩ := exists_kempe_swap (hgI i) (hgI j)
      (hgv i) (hgv j) hu.2.1 hu.1 hw.1 hu.2.2 hw.2.2 huw hn hv
    let g' : ι → Finset V := fun k => if k = i then I' else if k = j then J' else g k
    have gi : g' i = I' := if_pos rfl
    have gj : g' j = J' := by simp [g', hij.symm]
    have gk : ∀ k, k ≠ i → k ≠ j → g' k = g k := fun k h1 h2 => by simp [g', h1, h2]
    have hg' : good g' := by
      refine ⟨fun k => ?_, fun k => ?_, fun z hz => ?_⟩
      · by_cases h1 : k = i
        · rw [h1, gi]; exact hI'
        by_cases h2 : k = j
        · rw [h2, gj]; exact hJ'
        rw [gk k h1 h2]; exact hgI k
      · by_cases h1 : k = i
        · rw [h1, gi]; exact hvI'
        by_cases h2 : k = j
        · rw [h2, gj]; exact hvJ'
        rw [gk k h1 h2]; exact hgv k
      · rw [← hgc z hz, ← sub_eq_zero, ← sum_sub_distrib, ← sum_subset (subset_univ {i, j}),
          sum_pair hij, gi, gj]
        · linear_combination hsum z
        · intro k _ hk
          rw [mem_insert, mem_singleton, not_or] at hk
          rw [gk k hk.1 hk.2, sub_self]
    refine absurd (hmax g' (by simpa using hg')) (not_le.2 (card_lt_card ?_))
    refine (ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩
    · have hk' := (mem_filter.1 hk).2
      have h1 : k ≠ i := fun h => hk' u (h ▸ hu.2.1) hu.1
      have h2 : k ≠ j := fun h => hk' w (h ▸ hw.2.1) hw.1
      exact mem_filter.2 ⟨mem_univ k, by rw [gk k h1 h2]; exact hk'⟩
    · exact mem_filter.2 ⟨mem_univ i, by rw [gi]; exact hI'N⟩
    · exact fun h => (mem_filter.1 h).2 u hu.2.1 hu.1
  -- so these neighbours form a clique together with `v`
  have hvQ : v ∉ Q := fun h => by
    obtain ⟨i, hi⟩ := (mem_filter.1 h).2
    exact hi.1.ne rfl
  have hQK : y v + ∑ u ∈ Q, y u ≤ b := by
    rw [← sum_insert hvQ]
    refine hK _ ?_
    rw [coe_insert, isClique_insert]
    refine ⟨fun u hu w hw huw => ?_, fun u hu _ => ?_⟩
    · obtain ⟨i, hi⟩ := (mem_filter.1 (mem_coe.1 hu)).2
      obtain ⟨j, hj⟩ := (mem_filter.1 (mem_coe.1 hw)).2
      exact hQ i j u w hi hj huw
    · obtain ⟨i, hi⟩ := (mem_filter.1 (mem_coe.1 hu)).2
      exact hi.1
  -- double count: every member without a neighbour of `v` counts twice, one with a single
  -- neighbour is counted in `N(v)` and in `Q`, and any other is counted twice in `N(v)`
  have hcount : ∀ S : Finset V, v ∉ S →
      ∑ i, ∑ u ∈ S, (if u ∈ g i then 1 else 0 : ℚ) = Fintype.card ι * ∑ u ∈ S, y u := by
    intro S hS
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun u hu => hgc u fun h => hS (h ▸ hu)
  have hpt : ∀ i, (2 : ℚ) ≤ ∑ u ∈ G.neighborFinset v, (if u ∈ g i then 1 else 0 : ℚ) +
      ∑ u ∈ Q, (if u ∈ g i then 1 else 0 : ℚ) + 2 * if i ∈ F g then 1 else 0 := by
    intro i
    have nn : ∀ (S : Finset V), 0 ≤ ∑ u ∈ S, (if u ∈ g i then 1 else 0 : ℚ) := fun S =>
      sum_nonneg fun u _ => by split_ifs <;> simp
    by_cases hi : i ∈ F g
    · rw [if_pos hi]
      linarith [nn (G.neighborFinset v), nn Q]
    rw [if_neg hi]
    obtain ⟨u, hui, hu⟩ : ∃ u ∈ g i, G.Adj v u := by
      by_contra hc
      push Not at hc
      exact hi (mem_filter.2 ⟨mem_univ i, hc⟩)
    have huN := (G.mem_neighborFinset v u).2 hu
    by_cases h1 : ∀ z ∈ g i, G.Adj v z → z = u
    · have a1 := single_le_sum (f := fun u => (if u ∈ g i then 1 else 0 : ℚ))
        (fun u _ => by split_ifs <;> simp) huN
      have a2 := single_le_sum (f := fun u => (if u ∈ g i then 1 else 0 : ℚ))
        (fun u _ => by split_ifs <;> simp) (mem_filter.2 ⟨mem_univ u, i, hu, hui, h1⟩ : u ∈ Q)
      simp only [if_pos hui] at a1 a2
      linarith
    · push Not at h1
      obtain ⟨z, hzi, hz, hzu⟩ := h1
      have := sum_le_sum_of_subset_of_nonneg (f := fun u => (if u ∈ g i then 1 else 0 : ℚ))
        (insert_subset ((G.mem_neighborFinset v z).2 hz) (singleton_subset_iff.2 huN))
        (fun u _ _ => by split_ifs <;> simp)
      rw [sum_pair hzu, if_pos hzi, if_pos hui] at this
      linarith [nn Q]
  have hn : (0 : ℚ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hF : Fintype.card ι * y v ≤ (F g).card := by
    have := sum_le_sum fun i (_ : i ∈ univ) => hpt i
    rw [sum_add_distrib, sum_add_distrib, hcount _ (by simp), hcount _ hvQ, ← mul_sum,
      sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ, nsmul_eq_mul] at this
    nlinarith
  -- put `v` into the members without neighbours of `v`
  let k : ι → Finset V := fun i => if i ∈ F g then insert v (g i) else g i
  have hk : IsAverage G fun z => (∑ i, (if z ∈ k i then 1 else 0 : ℚ)) / Fintype.card ι := by
    refine ⟨ι, inferInstance, inferInstance, k, fun i => ?_, fun z => by field_simp⟩
    by_cases hi : i ∈ F g
    · simp only [k, if_pos hi, coe_insert]
      have hi' := (mem_filter.1 hi).2
      rintro p (rfl | hp) q (rfl | hq) hpq hadj
      · exact hpq rfl
      · exact hi' q hq hadj
      · exact hi' p hp hadj.symm
      · exact hgI i hp hq hpq hadj
    · simp only [k, if_neg hi]
      exact hgI i
  refine mem_stab_of_le hk.mem_stab h0 fun z => ?_
  rw [le_div_iff₀ hn, mul_comm]
  by_cases hz : z = v
  · subst hz
    refine hF.trans (le_of_eq ?_)
    have : ∀ i, (if z ∈ k i then 1 else 0 : ℚ) = if i ∈ F g then 1 else 0 := fun i => by
      by_cases hi : i ∈ F g <;> simp [k, hi, hgv]
    simp only [this, sum_boole, filter_mem_eq_inter, univ_inter]
  · rw [← hgc z hz]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ F g <;> simp [k, hi, hz]

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Embeddings map odd holes to odd holes. -/
lemma OnOddHole.map {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) {v : W}
    (h : OnOddHole H Set.univ v) : OnOddHole G (Set.range f) (f v) := by
  obtain ⟨c, hc, hch, hodd, h5, -⟩ := h
  have hs : ∀ z ∈ (c.map f.toHom).support, ∃ t ∈ c.support, f t = z := fun z hz => by
    rw [Walk.support_map] at hz
    exact List.mem_map.1 hz
  refine ⟨c.map f.toHom, hc.map f.injective, ?_, (c.length_map f.toHom).symm ▸ hodd,
    (c.length_map f.toHom).symm ▸ h5, fun z hz => ?_⟩
  · refine Walk.isChordless_iff_forall_mem_edges.2 fun y z hy hz hadj => ?_
    obtain ⟨y', hy', rfl⟩ := hs y hy
    obtain ⟨z', hz', rfl⟩ := hs z hz
    rw [Walk.edges_map]
    exact List.mem_map.2 ⟨s(y', z'), hch.mem_edges hy' hz' (f.map_adj_iff.1 hadj), rfl⟩
  · obtain ⟨t, -, rfl⟩ := hs z hz
    exact ⟨t, rfl⟩

omit [DecidableEq V] in
/-- An odd hole of the induced graph `G[Y]` is an odd hole of `G` inside `Y`. -/
lemma OnOddHole.of_induce {G : SimpleGraph V} {Y : Set V} {v : Y}
    (h : OnOddHole (G.induce Y) Set.univ v) : OnOddHole G Y v := by
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := h.map (Embedding.induce Y)
  refine ⟨c, h1, h2, h3, h4, fun u hu => ?_⟩
  obtain ⟨t, rfl⟩ := h5 u hu
  exact t.2

/-- **A vertex on no odd hole costs less.** Let `v` lie on no odd hole of `G[Y]`, and in a clique
`Q` of `G[Y]` with `min 1 (#Q δ) + #(N(v) \ Q) δ ≤ 2 a - 1`. If `G[Y]` without `v` is
`(δ, a)`-clique-tight, then so is `G[Y]`. -/
theorem ApproxCliqueTight.of_erase_of_no_oddHole {G : SimpleGraph V} {δ a : ℚ} (ha : 0 < a)
    {Y : Finset V} {v : V} (hv : v ∈ Y) (hhole : ¬ OnOddHole G (Y : Set V) v)
    (hr : CliqueRestorable δ (2 * a - 1) G Y v)
    (h : ApproxCliqueTight δ a (G.induce ((Y.erase v : Finset V) : Set V))) :
    ApproxCliqueTight δ a (G.induce (Y : Set V)) := by
  obtain ⟨Q, hQY, hQ, hvQ, hd⟩ := hr
  intro x h0 h1 h2
  refine mem_stab_of_update_zero_of_no_oddHole (v := ⟨v, hv⟩) (b := 1 / a)
    (fun u => div_nonneg (h0 u) ha.le) (by convert h.update_zero_mem_stab hv h0 h1 h2)
    (fun K hK => ?_) (fun hh => hhole hh.of_induce) ?_
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (h2 K hK) ha.le
  · have := (sum_neighbor_le_of_clique hv hQY hQ hvQ h0 h1 h2).trans hd
    rw [← sum_div, ← add_div, div_le_iff₀ ha, sub_mul, one_div_mul_cancel ha.ne']
    exact this

/-- `Z` is clique-dense, and every vertex of `Z` that is restorable at level `2 a - 1` lies on an
odd hole of `G[Z]`. -/
def HoleDense (δ a : ℚ) (G : SimpleGraph V) (Z : Finset V) : Prop :=
  CliqueDense δ a G Z ∧
    ∀ v ∈ Z, CliqueRestorable δ (2 * a - 1) G Z v → OnOddHole G (Z : Set V) v

/-- **Deletions are needed only in hole-dense sets.** Suppose every hole-dense `W ⊆ U` with more
than `B` vertices becomes `(δ, a)`-clique-tight after deleting at most `B` vertices. Then so does
`U`. -/
theorem exists_deletion_of_holeDense {G : SimpleGraph V} {δ a : ℚ} (hδ : 0 ≤ δ) (ha : 0 < a)
    {B : ℝ} (U : Finset V) (h : ∀ W ⊆ U, B < W.card → HoleDense δ a G W →
      ∃ X ⊆ W, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((W \ X : Finset V) : Set V))) :
    ∃ X ⊆ U, (X.card : ℝ) ≤ B ∧ ApproxCliqueTight δ a (G.induce ((U \ X : Finset V) : Set V)) := by
  refine exists_deletion_of_core hδ (R := fun Z v => CliqueRestorable δ a G Z v ∨
      (CliqueRestorable δ (2 * a - 1) G Z v ∧ ¬ OnOddHole G (Z : Set V) v)) ?_ ?_ U
    fun W hW hB hD => h W hW hB ⟨fun v hv hr => hD v hv (.inl hr), fun v hv hr => ?_⟩
  · rintro Z W hZW v hv (hr | ⟨hr, hh⟩)
    · exact .inl (hr.mono hδ hZW hv)
    · refine .inr ⟨hr.mono hδ hZW hv, fun ⟨c, h1, h2, h3, h4, h5⟩ => hh ⟨c, h1, h2, h3, h4, ?_⟩⟩
      exact fun u hu => coe_subset.2 hZW (h5 u hu)
  · rintro Z v hv (⟨Q, hQZ, hQ, hvQ, hd⟩ | ⟨hr, hh⟩) ht
    · exact .of_erase_of_clique ha hv hQZ hQ hvQ hd ht
    · exact .of_erase_of_no_oddHole ha hv hh hr ht
  · by_contra hh
    exact hD v hv (.inr ⟨hr, hh⟩)

end ErdosSwarm.Erdos530HPerfect

namespace ErdosSwarm.Erdos530Marginal
open Filter Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530HPerfect
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)
open scoped Classical Topology

/-- **Only hole-dense sets of live sites matter.** Let `ε_K / √K → 0` and `a_K → 1`. Suppose that,
for infinitely many `K`, every hole-dense set `W` of more than `ε_K m` live sites of a final leaf
becomes `(b (2 - b), a_K)`-tight, `b = 1/K`, after deleting at most `ε_K m` vertices. Then
`limsup ℓ(N)/√N ≤ 1/√2`. In such a `W` each vertex lies on an odd hole or has, for each clique
`Q ∋ v` in `W`, more than `2 (a_K - 1) / (b (2 - b))` neighbours in `W \ Q`. The hypothesis is
open. -/
theorem limsup_le_of_deletion_holeDense {ε : ℕ → ℝ} {a : ℕ → ℚ} (hε : ∀ K, 0 ≤ ε K)
    (ha : ∀ K, 0 < a K) (hlim : Tendsto (fun K : ℕ => ε K / Real.sqrt K) atTop (𝓝 0))
    (halim : Tendsto (fun K => (a K : ℝ)) atTop (𝓝 1))
    (h : ∃ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 < A → ∀ᶠ M : ℕ in atTop,
      ∀ C ⊆ host M, (C.card : ℝ) ≤ A * m M →
      ∀ P ∈ leavesT C (Thresholds.final ⌈m M ^ (1 / 8 : ℝ)⌉₊),
        ∀ W ⊆ P.live, ε K * m M < W.card →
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
  exact exists_deletion_of_holeDense hb (ha K) P.live fun W hW hB hD =>
    hM C hC hcard P hP W hW hB hD

end ErdosSwarm.Erdos530Marginal
