import ErdosSwarm.Erdos530HPerfect

/-!
# Erdős #530 P9du. Shortening a degree-two chain preserves h-perfection

This formalises the converse in
`experiments/erdos530/upper-marginal-sharp/terminal/CHAIN_LEMMA.md`, adapting the
proof by cc-amber-ibis in the P9du thread (81788–81799).

For a segment `u, a, b, v`, replace `a, b` by the edge `uv`. Lift a feasible point of the
shortened graph by setting `x a = 1 - x u` and `x b = x u`. The two new coordinates sum to
one, exactly the increase in the bound for an odd cycle that uses the segment.
The tight edge `ab` alone suffices for projection. Each stable set of positive weight
must meet it, so the set cannot contain both `u` and `v`.

`HPerfect.shorten_chain` and its contrapositive `not_hPerfect_of_shorten_chain` apply
even to infinite graphs. The forward direction and the Sidon bounds are outside this proof.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- Close an even path by the new edge and apply the resulting odd-cycle row. -/
private lemma sum_path_le {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v)
    {z : V → ℚ} (hz : InHStab (G ⊔ SimpleGraph.edge u v) z)
    (q : G.Walk v u) (hq : q.IsPath) (he : Even q.length) :
    (q.support.map z).sum ≤ (q.length : ℚ) / 2 := by
  have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
  have hadj : (G ⊔ SimpleGraph.edge u v).Adj u v :=
    .inr ((edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, huv⟩)
  have hcyc : (Walk.cons hadj (q.mapLe hle)).IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.edges_mapLe_eq_edges]
    exact ⟨hq.mapLe hle, fun h => hn (Walk.edges_subset_edgeSet q h)⟩
  have := hz.cycle _ _ hcyc (by rw [Walk.length_cons, Walk.length_mapLe]; exact he.add_one)
  rw [Walk.support_cons, List.tail_cons, Walk.support_mapLe_eq_support, Walk.length_cons,
    Walk.length_mapLe] at this
  push_cast at this
  linarith

/-- Replace the coordinates at `a, b`. Only rows through these vertices need new bounds. -/
private lemma inHStab_lift {G : SimpleGraph V} {a b u v : V}
    (ha : ∀ w, G.Adj a w ↔ w = u ∨ w = b) (hb : ∀ w, G.Adj b w ↔ w = a ∨ w = v)
    (hub : u ≠ b) (hva : v ≠ a) (huv : u ≠ v) (hn : ¬ G.Adj u v)
    {z : V → ℚ} (hz : InHStab (G ⊔ SimpleGraph.edge u v) z)
    {z' : V → ℚ} (h1 : ∀ w, w ≠ a → w ≠ b → z' w = z w)
    (h2 : z' a = 1 - z' u) (h3 : z' b = z' u) : InHStab G z' := by
  classical
  have ua : u ≠ a := ((ha u).2 (.inl rfl)).ne.symm
  have vb : v ≠ b := ((hb v).2 (.inr rfl)).ne.symm
  have hab := (ha b).2 (.inr rfl)
  have uv1 : z' u + z' v ≤ 1 := by
    rw [h1 u ua hub, h1 v hva vb]
    exact hz.edge _ _ (.inr ((edge_adj ..).2 ⟨.inl ⟨rfl, rfl⟩, huv⟩))
  have u0 : 0 ≤ z' u := by rw [h1 u ua hub]; exact hz.nonneg _
  have v0 : 0 ≤ z' v := by rw [h1 v hva vb]; exact hz.nonneg _
  have nn : ∀ w, 0 ≤ z' w := by
    intro w
    by_cases wa : w = a
    · rw [wa, h2]; linarith
    by_cases wb : w = b
    · rw [wb, h3]; exact u0
    rw [h1 w wa wb]; exact hz.nonneg _
  have pair : ∀ (K : Finset V) (x y : V), x ≠ y → z' x + z' y ≤ 1 → (∀ w ∈ K, w = x ∨ w = y) →
      ∑ w ∈ K, z' w ≤ 1 := fun K x y hxy h hK =>
    calc ∑ w ∈ K, z' w ≤ ∑ w ∈ {x, y}, z' w :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => by simpa using hK w hw)
            fun w _ _ => nn w
      _ ≤ 1 := by rwa [Finset.sum_pair hxy]
  -- the row of an odd cycle through `a`
  have thru : ∀ r : G.Walk b u, r.IsPath → a ∉ r.support → Odd r.length →
      (r.support.map z').sum + z' a ≤ ((r.length : ℚ) + 1) / 2 := by
    intro r hr hra ho
    cases r with
    | nil => simp at ho
    | @cons _ w _ hw q =>
    rw [Walk.cons_isPath_iff] at hr
    obtain rfl : w = v := ((hb w).1 hw).resolve_left fun e => hra (by simp [← e])
    have e : q.support.map z' = q.support.map z := List.map_congr_left fun x hx =>
      h1 x (fun h => hra (by simp [← h, hx])) (fun h => hr.2 (h ▸ hx))
    have := sum_path_le huv hn hz q hr.1 (by simpa [Nat.odd_add_one] using ho)
    rw [Walk.support_cons, List.map_cons, List.sum_cons, Walk.length_cons, h2, h3, e]
    push_cast
    linarith
  -- Starting at a, the two neighbours on the cycle are u and b, in either order.
  have based : ∀ p : G.Walk a a, p.IsCycle → Odd p.length →
      (p.support.tail.map z').sum ≤ ((p.length : ℚ) - 1) / 2 := by
    intro p hp ho
    cases p with
    | nil => simp at ho
    | @cons _ x _ hx p =>
    rw [Walk.cons_isCycle_iff] at hp
    obtain ⟨hp, hne⟩ := hp
    obtain ⟨r, hr⟩ : ∃ r, r = p.reverse := ⟨_, rfl⟩
    have hrp : p = r.reverse := by simp [hr]
    subst hrp
    cases r with
    | nil => exact absurd hx (SimpleGraph.irrefl _)
    | @cons _ w _ hw r =>
    have hr' : (Walk.cons hw r).IsPath := (Walk.isPath_reverse_iff _).1 hp
    rw [Walk.cons_isPath_iff] at hr'
    have hwx : w ≠ x := by
      rintro rfl
      simp at hne
    have hl : ((Walk.cons hx (Walk.cons hw r).reverse).support.tail.map z').sum =
        (r.support.map z').sum + z' a := by
      rw [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.map_reverse,
        List.sum_reverse, Walk.support_cons, List.map_cons, List.sum_cons, add_comm]
    have hlen : (Walk.cons hx (Walk.cons hw r).reverse).length = r.length + 2 := by simp
    rw [hlen] at ho
    have ho' : Odd r.length := by obtain ⟨k, hk⟩ := ho; exact ⟨k - 1, by omega⟩
    rw [hl, hlen]
    push_cast
    rcases (ha w).1 hw with rfl | rfl <;> rcases (ha x).1 hx with rfl | rfl
    · exact absurd rfl hwx
    · have := thru r.reverse hr'.1.reverse (by simpa using hr'.2) (by simpa using ho')
      simp only [Walk.support_reverse, List.map_reverse, List.sum_reverse,
        Walk.length_reverse] at this
      linarith
    · have := thru r hr'.1 hr'.2 ho'
      linarith
    · exact absurd rfl hwx
  refine ⟨nn, fun K hK => ?_, fun x p hp ho => ?_⟩
  · by_cases hbK : b ∈ K
    · by_cases haK : a ∈ K
      · refine pair K a b hab.ne (by linarith) fun w hw => ?_
        by_contra! h
        have e1 := ((ha w).1 (hK haK hw h.1.symm)).resolve_right h.2
        have e2 := ((hb w).1 (hK hbK hw h.2.symm)).resolve_left h.1
        exact huv (e1.symm.trans e2)
      · refine pair K b v vb.symm (by linarith) fun w hw => ?_
        by_cases h : w = b
        · exact .inl h
        · exact .inr (((hb w).1 (hK hbK hw (Ne.symm h))).resolve_left fun e => haK (e ▸ hw))
    · by_cases haK : a ∈ K
      · refine pair K a u ua.symm (by linarith) fun w hw => ?_
        by_cases h : w = a
        · exact .inl h
        · exact .inr (((ha w).1 (hK haK hw (Ne.symm h))).resolve_right fun e => hbK (e ▸ hw))
      · rw [Finset.sum_congr rfl (fun w hw => h1 w (fun e => haK (e ▸ hw))
          (fun e => hbK (e ▸ hw)))]
        exact hz.clique K fun _ hx _ hy hxy => .inl (hK hx hy hxy)
  · by_cases hap : a ∈ p.support
    · have := based (p.rotate a hap) (hp.rotate hap) (by simpa using ho)
      have e := ((p.support_rotate a hap).perm.map z').sum_eq
      rw [e] at this
      simpa using this
    have hbp : b ∉ p.support := by
      intro hbp
      have hc := hp.rotate hbp
      have hna : a ∉ (p.rotate b hbp).support := by simpa using hap
      revert hc hna
      generalize p.rotate b hbp = c
      intro hc hna
      have e1 := ((hb _).1 (c.adj_snd hc.not_nil)).resolve_left fun e =>
        hna (e ▸ c.getVert_mem_support 1)
      have e2 := ((hb _).1 (c.adj_penultimate hc.not_nil).symm).resolve_left fun e =>
        hna (e ▸ c.getVert_mem_support _)
      exact hc.snd_ne_penultimate (e1.trans e2.symm)
    -- The cycle avoids the whole segment's interior. It may acquire a chord.
    have hle : G ≤ G ⊔ SimpleGraph.edge u v := le_sup_left
    have := hz.cycle _ _ (hp.mapLe hle) (by rw [Walk.length_mapLe]; exact ho)
    rw [Walk.support_mapLe_eq_support, Walk.length_mapLe] at this
    have e : p.support.tail.map z' = p.support.tail.map z := by
      refine List.map_congr_left fun w hw => ?_
      have hw' := List.mem_of_mem_tail hw
      exact h1 w (fun h => hap (h ▸ hw')) (fun h => hbp (h ▸ hw'))
    rwa [e]

/-- On the face where `ab` is tight, restriction takes the stable-set polytope into
that of the shortened graph. This step only needs the three edges of the segment. -/
lemma mem_stab_shorten_of_tight {G : SimpleGraph V} {a b u v : V}
    (hau : G.Adj a u) (hab : G.Adj a b) (hbv : G.Adj b v)
    {z : V → ℚ} (hmem : z ∈ stab G) (htight : z a + z b = 1) :
    (fun w : {w | w ≠ a ∧ w ≠ b} => z w) ∈
      stab ((G ⊔ SimpleGraph.edge u v).induce {w | w ≠ a ∧ w ≠ b}) := by
  classical
  let T : Set (V → ℚ) := {x | x a + x b ≤ 1 ∧ (x a + x b = 1 →
    (fun w : {w | w ≠ a ∧ w ≠ b} => x w) ∈
      stab ((G ⊔ SimpleGraph.edge u v).induce {w | w ≠ a ∧ w ≠ b}))}
  have hT : Convex ℚ T := by
    rw [convex_iff_forall_pos]
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ s t hs ht hst
    have hx := mul_le_mul_of_nonneg_left x1 hs.le
    have hy := mul_le_mul_of_nonneg_left y1 ht.le
    refine ⟨?_, fun e => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
    have ex : x a + x b = 1 := mul_left_cancel₀ hs.ne' (by linarith)
    have ey : y a + y b = 1 := mul_left_cancel₀ ht.ne' (by linarith)
    exact convex_convexHull ℚ _ (x2 ex) (y2 ey) hs.le ht.le hst
  have hsub : z ∈ T := by
    refine convexHull_min ?_ hT hmem
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨(inHStab_indicator hS).edge _ _ hab, fun e2 => subset_convexHull ℚ _ ?_⟩
    refine ⟨{w | w.1 ∈ S}, ?_, ?_⟩
    · have key : ¬ (u ∈ S ∧ v ∈ S) := by
        rintro ⟨hu, hv⟩
        have haS : a ∉ S := fun h => hS hu h hau.symm.ne hau.symm
        have hbS : b ∉ S := fun h => hS h hv hbv.ne hbv
        simp [haS, hbS] at e2
      intro x hx y hy hxy hadj
      rcases hadj with hadj | hadj
      · exact hS hx hy (fun e => hxy (Subtype.ext e)) hadj
      · rcases ((edge_adj ..).1 hadj).1 with ⟨e, e'⟩ | ⟨e, e'⟩
        · exact key ⟨e ▸ hx, e' ▸ hy⟩
        · exact key ⟨e' ▸ hy, e ▸ hx⟩
    · ext w
      simp [Set.indicator_apply]
  exact hsub.2 htight

/-- **Chain lemma, converse.** Let `a, b` be adjacent vertices of degree 2 with other neighbours
`u ~ a` and `v ~ b`, where `u ≠ v` and `uv` is not an edge. If `G` is h-perfect, so is `G` minus
`a, b` plus the edge `uv`. -/
theorem HPerfect.shorten_chain {G : SimpleGraph V} {a b u v : V}
    (ha : ∀ w, G.Adj a w ↔ w = u ∨ w = b) (hb : ∀ w, G.Adj b w ↔ w = a ∨ w = v)
    (hub : u ≠ b) (hva : v ≠ a) (huv : u ≠ v) (hn : ¬ G.Adj u v) (h : HPerfect G) :
    HPerfect ((G ⊔ SimpleGraph.edge u v).induce {w | w ≠ a ∧ w ≠ b}) := by
  classical
  intro z hz
  have hau := (ha u).2 (.inl rfl)
  have hab := (ha b).2 (.inr rfl)
  have hbv := (hb v).2 (.inr rfl)
  -- Extend by zero first, so every walk can be handled on the same vertex type.
  let f : (G ⊔ SimpleGraph.edge u v).induce {w | w ≠ a ∧ w ≠ b} ↪g
      (G ⊔ SimpleGraph.edge u v) := .induce _
  let y := Function.extend f z 0
  let x := fun w => if w = a then 1 - y u else if w = b then y u else y w
  have he : ∀ w, w ≠ a → w ≠ b → x w = y w := fun w wa wb => by simp [x, wa, wb]
  have xa : x a = 1 - x u := by rw [he u hau.symm.ne hub]; simp [x]
  have xb : x b = x u := by rw [he u hau.symm.ne hub]; simp [x, hab.symm.ne]
  have hx := h x (inHStab_lift ha hb hub hva huv hn (hz.extend f) he xa xb)
  have hm := mem_stab_shorten_of_tight hau hab hbv hx (by linarith)
  have eq : (fun w : {w | w ≠ a ∧ w ≠ b} => x w) = z := by
    funext w
    exact (he w w.2.1 w.2.2).trans (f.injective.extend_apply _ _ w)
  rwa [eq] at hm

/-- If the shortened graph is not h-perfect, neither is the original. -/
theorem not_hPerfect_of_shorten_chain {G : SimpleGraph V} {a b u v : V}
    (ha : ∀ w, G.Adj a w ↔ w = u ∨ w = b) (hb : ∀ w, G.Adj b w ↔ w = a ∨ w = v)
    (hub : u ≠ b) (hva : v ≠ a) (huv : u ≠ v) (hn : ¬ G.Adj u v)
    (h : ¬ HPerfect ((G ⊔ SimpleGraph.edge u v).induce {w | w ≠ a ∧ w ≠ b})) : ¬ HPerfect G :=
  fun hG => h (hG.shorten_chain ha hb hub hva huv hn)

end ErdosSwarm.Erdos530HPerfect
