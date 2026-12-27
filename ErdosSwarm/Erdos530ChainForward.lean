import ErdosSwarm.Erdos530CliqueSum
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Erdős #530 BOUND P9dv: the chain lemma, forward direction, for at least 3 interior vertices

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/CHAIN_LEMMA_M3B.md`, with
`CHAIN_LEMMA_M3.md` and `REACH2_CLOSE.md`. Let `a, b, c` be consecutive vertices of degree 2, with
outer neighbours `s ~ a` and `t ~ c`.

**Lean-checked here:** `HPerfect.of_shorten`. If `G - {b, c}` plus the edge `a t` is h-perfect, so
is `G`. A chain with `m ≥ 3` interior vertices contains such a path, so every shortening by 2 of
such a chain is covered. `s = t` and `s ~ t` are allowed, and `G` may be infinite.

**Proof.** It differs from the paper's: it treats every point `z` of the row polytope at once, with
no vertices of the polytope and no perturbation case. Give `a` the value
`y = max (z a + z b + z c - 1) 0` in the shortened graph. All rows hold there, so the point is an
average of stable sets `S`. Extend each `S` by `{b}` with some share and otherwise by `a` (if
`s ∉ S`) and `c` (if `t ∉ S`). The mass of the sets containing both `s` and `t` is at least
`z s + z t + y - 1`, and this is what makes shares exist whose average dominates `z` on `a, b, c`
(`exists_shares`). Lowering a coordinate stays in the stable-set polytope.

**Not Lean-checked here:** the converse, and that 3 is sharp (it fails for 2 interior vertices). No
bound for Sidon subsets changes.
-/
namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- Lowering one coordinate stays in the stable-set polytope. -/
lemma update_mem_stab [DecidableEq V] {G : SimpleGraph V} {x : V → ℚ} (hx : x ∈ stab G) (v : V)
    {r : ℚ} (h0 : 0 ≤ r) (hr : r ≤ x v) : Function.update x v r ∈ stab G := by
  have h1 : Function.update x v 0 ∈ stab G := by
    have hc : Convex ℚ {x : V → ℚ | Function.update x v 0 ∈ stab G} := by
      intro p hp q hq s t hs ht hst
      have := (convex_convexHull ℚ _) hp hq hs ht hst
      have e : Function.update (s • p + t • q) v 0 =
          s • Function.update p v 0 + t • Function.update q v 0 := by
        funext w
        by_cases hw : w = v <;> simp [hw]
      show Function.update (s • p + t • q) v 0 ∈ stab G
      rw [e]; exact this
    refine convexHull_min ?_ hc hx
    rintro _ ⟨S, hS, rfl⟩
    refine subset_convexHull ℚ _ ⟨S \ {v}, fun p hp q hq => hS hp.1 hq.1, ?_⟩
    funext w
    by_cases hw : w = v
    · subst hw; simp
    · by_cases hs : w ∈ S <;> simp [hw, hs]
  rcases eq_or_lt_of_le (h0.trans hr) with h | h
  · have : r = x v := by linarith
    rw [this, Function.update_eq_self]; exact hx
  have := (convex_convexHull ℚ _) hx h1 (a := r / x v) (b := 1 - r / x v) (by positivity)
    (by rw [sub_nonneg, div_le_one h]; exact hr) (by ring)
  have e : Function.update x v r = (r / x v) • x + (1 - r / x v) • Function.update x v 0 := by
    funext w
    by_cases hw : w = v
    · subst hw; simp [h.ne']
    · simp [hw]; ring
  rw [e]; exact this

/-- On a walk of even length, all vertices but the first pair up into edges. -/
lemma sum_tail_le {G : SimpleGraph V} {x : V → ℚ} (hx : ∀ u v, G.Adj u v → x u + x v ≤ 1) :
    ∀ {u v : V} (p : G.Walk u v), Even p.length → (p.support.tail.map x).sum ≤ (p.length : ℚ) / 2
  | _, _, .nil, _ => by simp
  | _, _, .cons _ .nil, h => by simp at h
  | _, _, .cons h (.cons h' p), hp => by
    have h1 := sum_tail_le hx p (by simpa [Nat.even_add_one] using hp)
    have h2 := hx _ _ h'
    simp only [Walk.support_cons, List.tail_cons, List.map_cons, List.sum_cons, Walk.length_cons]
    rw [← Walk.cons_tail_support p, List.map_cons, List.sum_cons]
    push_cast
    linarith

/-- On a walk of odd length, all vertices pair up into edges. -/
lemma sum_support_le_of_odd {G : SimpleGraph V} {x : V → ℚ}
    (hx : ∀ u v, G.Adj u v → x u + x v ≤ 1) {u v : V} (q : G.Walk u v) (hq : Odd q.length) :
    (q.support.map x).sum ≤ ((q.length : ℚ) + 1) / 2 := by
  cases q with
  | nil => simp at hq
  | cons h q =>
    have h1 := sum_tail_le hx q (by simpa [Nat.odd_add_one] using hq)
    have h2 := hx _ _ h
    rw [Walk.support_cons, List.map_cons, List.sum_cons, ← Walk.cons_tail_support q,
      List.map_cons, List.sum_cons, Walk.length_cons]
    push_cast
    linarith

/-- `G` with the path `a b c t` shortened to the edge `a t`. -/
abbrev shorten (G : SimpleGraph V) (a b c t : V) : SimpleGraph {w | w ≠ b ∧ w ≠ c} :=
  (G ⊔ SimpleGraph.edge a t).induce {w | w ≠ b ∧ w ≠ c}

/-- `s a b c t` is a path (`s = t` allowed) whose interior vertices `a, b, c` have degree 2. -/
structure Chain3 (G : SimpleGraph V) (s a b c t : V) : Prop where
  ha : ∀ w, G.Adj a w ↔ w = s ∨ w = b
  hb : ∀ w, G.Adj b w ↔ w = a ∨ w = c
  hc : ∀ w, G.Adj c w ↔ w = b ∨ w = t
  hac : a ≠ c
  hsb : s ≠ b
  hsc : s ≠ c
  hta : t ≠ a
  htb : t ≠ b

/-- A walk of the shortened graph that avoids `a` is a walk of `G`. -/
lemma walk_lift {G : SimpleGraph V} {a b c t : V} {u v : {w | w ≠ b ∧ w ≠ c}}
    (p : (shorten G a b c t).Walk u v) (hp : ∀ w ∈ p.support, w.1 ≠ a) :
    ∃ q : G.Walk u v, q.length = p.length ∧ q.support = p.support.map Subtype.val := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | @cons u w v h p ih =>
    obtain ⟨q, h1, h2⟩ := ih fun w hw => hp w (by simp [hw])
    have hu := hp u (by simp)
    have hw := hp w (by simp)
    have : G.Adj u w := by
      simp only [comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj] at h
      rcases h with h | ⟨⟨h, h'⟩ | ⟨h, h'⟩, _⟩
      · exact h
      · exact absurd h hu
      · exact absurd h' hw
    exact ⟨.cons this q, by simp [h1], by simp [h2]⟩

/-- The row of the cycle that closes a path from `t` to `s` through `a, b, c`. -/
lemma long_row {G : SimpleGraph V} {s a b c t : V} (C : Chain3 G s a b c t) {z : V → ℚ}
    (hz : InHStab G z) (q : G.Walk t s) (hq : q.IsPath) (ho : Odd q.length)
    (qa : a ∉ q.support) (qb : b ∉ q.support) (qc : c ∉ q.support) :
    (q.support.map z).sum + (z a + z b + z c) ≤ ((q.length : ℚ) + 3) / 2 := by
  have sa := ((C.ha s).2 (.inl rfl)).symm
  have ab := (C.ha b).2 (.inr rfl)
  have bc := (C.hb c).2 (.inr rfl)
  have ct := (C.hc t).2 (.inr rfl)
  have hcyc : (Walk.cons sa (.cons ab (.cons bc (.cons ct q)))).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    constructor
    · simp [Walk.cons_isPath_iff, hq, qa, qb, qc, ab.ne, bc.ne, C.hac]
    · have : s(s, a) ∉ q.edges := fun h => qa (q.snd_mem_support_of_mem_edges h)
      simp [this, C.hac, C.hsb, C.hsc, ab.ne, sa.ne]
  have := hz.cycle s _ hcyc (by
    obtain ⟨k, hk⟩ := ho; exact ⟨k + 2, by simp only [Walk.length_cons]; omega⟩)
  simp only [Walk.support_cons, List.tail_cons, List.map_cons, List.sum_cons,
    Walk.length_cons] at this
  push_cast at this
  linarith

/-- `long_row` for either direction of the path. -/
lemma long_row' {G : SimpleGraph V} {s a b c t : V} (C : Chain3 G s a b c t) {z : V → ℚ}
    (hz : InHStab G z) {u v : V} (q : G.Walk u v) (huv : u = t ∧ v = s ∨ u = s ∧ v = t)
    (hq : q.IsPath) (ho : Odd q.length)
    (qa : a ∉ q.support) (qb : b ∉ q.support) (qc : c ∉ q.support) :
    (q.support.map z).sum + (z a + z b + z c) ≤ ((q.length : ℚ) + 3) / 2 := by
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact long_row C hz q hq ho qa qb qc
  · have := long_row C hz q.reverse hq.reverse (by simpa using ho) (by simpa using qa)
      (by simpa using qb) (by simpa using qc)
    simpa using this

/-- The point on the shortened graph: `a` gets `max (z a + z b + z c - 1) 0`. -/
lemma inHStab_shorten [DecidableEq V] {G : SimpleGraph V} {s a b c t : V}
    (C : Chain3 G s a b c t) {z : V → ℚ} (hz : InHStab G z) :
    InHStab (shorten G a b c t)
      (fun w => if w.1 = a then max (z a + z b + z c - 1) 0 else z w.1) := by
  have as' := (C.ha s).2 (.inl rfl)
  have ab := (C.ha b).2 (.inr rfl)
  have bc := (C.hb c).2 (.inr rfl)
  have ct := (C.hc t).2 (.inr rfl)
  have eas := hz.edge _ _ as'
  have eab := hz.edge _ _ ab
  have ebc := hz.edge _ _ bc
  have ect := hz.edge _ _ ct
  have na := hz.nonneg a
  have nb := hz.nonneg b
  have nc := hz.nonneg c
  set y : {w | w ≠ b ∧ w ≠ c} → ℚ :=
    fun w => if w.1 = a then max (z a + z b + z c - 1) 0 else z w.1 with hy
  have hyd : ∀ w, w.1 = a → y w = max (z a + z b + z c - 1) 0 := fun w h => by simp [hy, h]
  have hyn : ∀ w, w.1 ≠ a → y w = z w.1 := fun w h => by simp [hy, h]
  have nbr : ∀ v w, v.1 = a → (shorten G a b c t).Adj v w → w.1 = s ∨ w.1 = t := by
    intro v w hv h
    simp only [comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj, hv, C.ha] at h
    rcases h with (h | h) | ⟨⟨h, h'⟩ | ⟨h, h'⟩, _⟩
    · exact .inl h
    · exact absurd h w.2.1
    · exact .inr h'
    · exact absurd h.symm C.hta
  have edge : ∀ v w, (shorten G a b c t).Adj v w → y v + y w ≤ 1 := by
    have key : ∀ v w, v.1 = a → (shorten G a b c t).Adj v w → y v + y w ≤ 1 := by
      intro v w hv h
      have hw : w.1 ≠ a := fun e => h.ne (Subtype.ext (hv.trans e.symm))
      rw [hyd v hv, hyn w hw]
      rcases nbr v w hv h with e | e <;> rw [e] <;>
        rcases max_cases (z a + z b + z c - 1) 0 with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] <;> linarith
    intro v w h
    by_cases hv : v.1 = a
    · exact key v w hv h
    by_cases hw : w.1 = a
    · rw [add_comm]; exact key w v hw h.symm
    rw [hyn v hv, hyn w hw]
    refine hz.edge _ _ ?_
    simp only [comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj] at h
    tauto
  have cycle : ∀ v (p : (shorten G a b c t).Walk v v), p.IsCycle → Odd p.length →
      (p.support.tail.map y).sum ≤ ((p.length : ℚ) - 1) / 2 := by
    -- a cycle based at `a`
    have based : ∀ v (p : (shorten G a b c t).Walk v v), v.1 = a → p.IsCycle → Odd p.length →
        (p.support.tail.map y).sum ≤ ((p.length : ℚ) - 1) / 2 := by
      intro v p hv hp ho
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
      obtain ⟨rp, rd⟩ := hr'
      have hwx : w ≠ x := by
        rintro rfl
        simp at hne
      have rnd : ∀ u ∈ r.support, u.1 ≠ a := fun u hu e => rd (by
        rwa [show v = u from Subtype.ext (hv.trans e.symm)])
      obtain ⟨q, q1, q2⟩ := walk_lift r rnd
      have hs : (r.support.map y).sum = (q.support.map z).sum := by
        rw [q2, List.map_map]
        exact congrArg _ (List.map_congr_left fun u hu => hyn u (rnd u hu))
      have hl : ((Walk.cons hx (Walk.cons hw r).reverse).support.tail.map y).sum =
          (q.support.map z).sum + max (z a + z b + z c - 1) 0 := by
        rw [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.map_reverse,
          List.sum_reverse, Walk.support_cons, List.map_cons, List.sum_cons, hs, hyd v hv, add_comm]
      have hlen : (Walk.cons hx (Walk.cons hw r).reverse).length = q.length + 2 := by
        simp [q1]
      rw [hlen] at ho
      rw [hl, hlen]
      have hqo : Odd q.length := by
        rcases ho with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
      have qp : q.IsPath := by
        rw [Walk.isPath_def, q2]
        exact (List.nodup_map_iff Subtype.val_injective).2 rp.support_nodup
      have qb : b ∉ q.support := by rw [q2]; simp
      have qc : c ∉ q.support := by rw [q2]; simp
      have qa : a ∉ q.support := by
        rw [q2, List.mem_map]; rintro ⟨u, hu, e⟩; exact rnd u hu e
      -- the zero case: pair up the edges of `q`
      have zero : (q.support.map z).sum ≤ ((q.length : ℚ) + 1) / 2 :=
        sum_support_le_of_odd (fun u v => hz.edge u v) q hqo
      -- the long cycle of `G`
      have long : (q.support.map z).sum + (z a + z b + z c) ≤ ((q.length : ℚ) + 3) / 2 := by
        have hw' := nbr v w hv hw
        have hx' := nbr v x hv hx
        have hne' : w.1 ≠ x.1 := fun e => hwx (Subtype.ext e)
        refine long_row' C hz q ?_ qp hqo qa qb qc
        rcases hw' with e | e <;> rcases hx' with e' | e'
        · exact absurd (e.trans e'.symm) hne'
        · exact .inr ⟨e, e'⟩
        · exact .inl ⟨e, e'⟩
        · exact absurd (e.trans e'.symm) hne'
      push_cast
      rcases max_cases (z a + z b + z c - 1) 0 with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] <;> linarith
    intro v p hp ho
    by_cases h : ∃ u ∈ p.support, u.1 = a
    · obtain ⟨u, hu, hd⟩ := h
      have := based u (p.rotate u hu) hd (hp.rotate hu) (by simpa using ho)
      have e := ((p.support_rotate u hu).perm.map y).sum_eq
      rw [e] at this
      simpa using this
    · push Not at h
      let f : shorten G a b c t ↪g (G ⊔ SimpleGraph.edge a t) := Embedding.induce _
      have hpm : (p.map f.toHom).IsCycle :=
        (Walk.isCycle_map_iff_of_injective f.injective).2 hp
      have hd : a ∉ (p.map f.toHom).support := by
        rw [Walk.support_map, List.mem_map]
        rintro ⟨u, hu, e⟩
        exact h u hu e
      have hG : ∀ e ∈ (p.map f.toHom).edges, e ∈ G.edgeSet := by
        intro e he
        have h1 := Walk.edges_subset_edgeSet _ he
        induction e with
        | _ u w =>
        rw [mem_edgeSet, sup_adj, edge_adj] at h1
        rcases h1 with h1 | ⟨⟨e, _⟩ | ⟨_, e⟩, _⟩
        · exact h1
        · have h2 := Walk.fst_mem_support_of_mem_edges _ he
          rw [e] at h2; exact absurd h2 hd
        · have h2 := Walk.snd_mem_support_of_mem_edges _ he
          rw [e] at h2; exact absurd h2 hd
      have := hz.cycle _ _ (hpm.transfer hG) (by simpa using ho)
      rw [Walk.support_transfer, Walk.length_transfer, Walk.length_map, Walk.support_map,
        ← List.map_tail, List.map_map] at this
      rw [List.map_congr_left fun u hu => hyn u (h u (List.mem_of_mem_tail hu))]
      exact this
  refine ⟨fun w => ?_, fun K hK => ?_, cycle⟩
  · by_cases h : w.1 = a
    · rw [hyd w h]; exact le_max_right _ _
    · rw [hyn w h]; exact hz.nonneg _
  · classical
    by_cases hD : ∃ D ∈ K, D.1 = a
    · obtain ⟨D, hD, hd⟩ := hD
      let A : {w | w ≠ b ∧ w ≠ c} := ⟨s, C.hsb, C.hsc⟩
      let T : {w | w ≠ b ∧ w ≠ c} := ⟨t, C.htb, ct.ne'⟩
      have hsub : ∀ w ∈ K, w = D ∨ w = A ∨ w = T := by
        intro w hw
        by_cases e : w = D
        · exact .inl e
        · rcases nbr D w hd (hK hD hw (Ne.symm e)) with e | e
          · exact .inr (.inl (Subtype.ext e))
          · exact .inr (.inr (Subtype.ext e))
      have y0 : ∀ w, 0 ≤ y w := fun w => by
        by_cases h : w.1 = a
        · rw [hyd w h]; exact le_max_right _ _
        · rw [hyn w h]; exact hz.nonneg _
      have hDA : D ≠ A := fun e => as'.ne (hd ▸ (congrArg Subtype.val e))
      have hDT : D ≠ T := fun e => C.hta (hd ▸ (congrArg Subtype.val e)).symm
      have pair : ∀ X, D ≠ X → (∀ w ∈ K, w = D ∨ w = X) → ∑ w ∈ K, y w ≤ 1 := by
        intro X hX hs
        by_cases hXK : X ∈ K
        · calc ∑ w ∈ K, y w ≤ ∑ w ∈ {D, X}, y w :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => by simpa using hs w hw)
                  fun w _ _ => y0 w
            _ ≤ 1 := by rw [Finset.sum_pair hX]; exact edge D X (hK hD hXK hX)
        · have : K = {D} := by
            ext w; constructor
            · intro hw
              rcases hs w hw with rfl | rfl
              · simp
              · exact absurd hw hXK
            · intro hw; rw [Finset.mem_singleton.1 hw]; exact hD
          rw [this, Finset.sum_singleton, hyd D hd]
          exact max_le (by linarith) zero_le_one
      by_cases hA : A ∈ K
      · by_cases hT : T ∈ K
        · by_cases hAT : A = T
          · exact pair A hDA fun w hw => (hsub w hw).imp_right fun h => h.elim id (·.trans hAT.symm)
          have h1 := hK hD hA hDA
          have h2 := hK hA hT hAT
          have h3 := hK hT hD hDT.symm
          have hc : (Walk.cons h1 (.cons h2 (.cons h3 .nil))).IsCycle := by
            rw [Walk.cons_isCycle_iff]
            constructor
            · simp [Walk.cons_isPath_iff, hAT, hDA.symm, hDT.symm]
            · simp [hAT, hDA, hDT, hDA.symm]
          have := cycle D _ hc ⟨1, by simp⟩
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, Walk.length_cons, Walk.length_nil] at this
          calc ∑ w ∈ K, y w ≤ ∑ w ∈ {D, A, T}, y w :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => by simpa using hsub w hw)
                  fun w _ _ => y0 w
            _ ≤ 1 := by
              rw [Finset.sum_insert (by simp [hDA, hDT]), Finset.sum_pair hAT]
              norm_num at this
              linarith
        · exact pair A hDA fun w hw => (hsub w hw).imp_right fun h => h.resolve_right
            fun e => hT (e ▸ hw)
      · exact pair T hDT fun w hw => (hsub w hw).imp_right fun h => h.resolve_left
          fun e => hA (e ▸ hw)
    · push Not at hD
      have hk : G.IsClique (↑(K.map (Function.Embedding.subtype _)) : Set V) := by
        intro p hp q hq hpq
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hp hq
        obtain ⟨p, hp, rfl⟩ := hp
        obtain ⟨q, hq, rfl⟩ := hq
        have h := hK hp hq fun e => hpq (by rw [e])
        simp only [comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj] at h ⊢
        have := hD p hp
        have := hD q hq
        tauto
      have := hz.clique _ hk
      rw [Finset.sum_map] at this
      rw [Finset.sum_congr rfl fun u hu => hyn u (hD u hu)]
      exact this

/-- Extending a stable set `S` of the shortened graph by a subset of `{a, b, c}`. -/
lemma indep_extend {G : SimpleGraph V} {s a b c t : V} (C : Chain3 G s a b c t)
    {S : Set {w | w ≠ b ∧ w ≠ c}} (hS : (shorten G a b c t).IsIndepSet S) (Y T)
    (hY : Y.1 = s) (hT : T.1 = t) {Pa Pb Pc : Prop} (h1 : Pa → ¬ Pb) (h2 : Pb → ¬ Pc)
    (h3 : Pa → Y ∉ S) (h4 : Pc → T ∉ S) :
    G.IsIndepSet {w | w = a ∧ Pa ∨ w = b ∧ Pb ∨ w = c ∧ Pc ∨
      w ≠ a ∧ ∃ h : w ≠ b ∧ w ≠ c, (⟨w, h⟩ : {w | w ≠ b ∧ w ≠ c}) ∈ S} := by
  obtain ⟨Y, hYm⟩ := Y
  obtain ⟨T, hTm⟩ := T
  simp only at hY hT
  subst hY hT
  have as' := (C.ha Y).2 (.inl rfl)
  have ab := (C.ha b).2 (.inr rfl)
  have bc := (C.hb c).2 (.inr rfl)
  have hac := C.hac
  have hta := C.hta
  set X : Set V := {w | w = a ∧ Pa ∨ w = b ∧ Pb ∨ w = c ∧ Pc ∨
    w ≠ a ∧ ∃ h : w ≠ b ∧ w ≠ c, (⟨w, h⟩ : {w | w ≠ b ∧ w ≠ c}) ∈ S} with hX
  have ma : a ∈ X → Pa := by simp [hX, ab.ne, hac]
  have mb : b ∈ X → Pb := by simp [hX, ab.ne', bc.ne]
  have mc : c ∈ X → Pc := by simp [hX, hac.symm, bc.ne']
  have mo : ∀ w (h : w ≠ b ∧ w ≠ c), w ≠ a → w ∈ X → (⟨w, h⟩ : {w | w ≠ b ∧ w ≠ c}) ∈ S := by
    intro w h h' hw
    simpa [hX, h.1, h.2, h'] using hw
  have ka : ∀ w, a ∈ X → w ∈ X → ¬ G.Adj a w := by
    intro w ha hw h
    rcases (C.ha w).1 h with rfl | rfl
    · exact h3 (ma ha) (mo w hYm as'.ne' hw)
    · exact h1 (ma ha) (mb hw)
  have kc : ∀ w, c ∈ X → w ∈ X → ¬ G.Adj c w := by
    intro w hc hw h
    rcases (C.hc w).1 h with rfl | rfl
    · exact h2 (mb hw) (mc hc)
    · exact h4 (mc hc) (mo w hTm hta hw)
  have kb : ∀ w, b ∈ X → w ∈ X → ¬ G.Adj b w := by
    intro w hb hw h
    rcases (C.hb w).1 h with rfl | rfl
    · exact ka _ hw hb h.symm
    · exact kc _ hw hb h.symm
  intro p hp q hq hpq h
  by_cases p1 : p = c
  · subst p1; exact kc _ hp hq h
  by_cases p2 : p = b
  · subst p2; exact kb _ hp hq h
  by_cases p3 : p = a
  · subst p3; exact ka _ hp hq h
  by_cases q1 : q = c
  · subst q1; exact kc _ hq hp h.symm
  by_cases q2 : q = b
  · subst q2; exact kb _ hq hp h.symm
  by_cases q3 : q = a
  · subst q3; exact ka _ hq hp h.symm
  exact hS (mo p ⟨p2, p1⟩ p3 hp) (mo q ⟨q2, q1⟩ q3 hq)
    (fun e => hpq (congrArg Subtype.val e)) (by simp [h])

/-- A share `θ ∈ [0,1]` of a mass `m` that realises a given amount `x ≤ m`. -/
lemma exists_share {x m : ℚ} (h0 : 0 ≤ x) (h : x ≤ m) : ∃ θ : ℚ, 0 ≤ θ ∧ θ ≤ 1 ∧ m * θ = x := by
  rcases eq_or_lt_of_le (h0.trans h) with e | e
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · exact ⟨x / m, div_nonneg h0 e.le, (div_le_one e).2 h, by field_simp⟩

/-- How often to use `b` on stable sets with `s` only, `t` only, or none of `s, t, a`.
`p` is the mass of the sets containing both `s` and `t`. -/
lemma exists_shares {xa xb xc s t y p : ℚ} (hy : xa + xb + xc - 1 ≤ y) (hp : s + t + y - 1 ≤ p)
    (ps : p ≤ s) (pt : p ≤ t) (sa : s + xa ≤ 1) (tc : t + xc ≤ 1)
    (ab : xa + xb ≤ 1) (bc : xb + xc ≤ 1) (yb : xb + y ≤ 1) :
    ∃ θ₁ θ₂ θ₃ : ℚ, (0 ≤ θ₁ ∧ θ₁ ≤ 1) ∧ (0 ≤ θ₂ ∧ θ₂ ≤ 1) ∧ (0 ≤ θ₃ ∧ θ₃ ≤ 1) ∧
      xb ≤ p + (s - p) * θ₁ + (t - p) * θ₂ + (1 - y - s - t + p) * θ₃ ∧
      xa ≤ 1 - s - (t - p) * θ₂ - (1 - y - s - t + p) * θ₃ ∧
      xc ≤ 1 - t - (s - p) * θ₁ - (1 - y - s - t + p) * θ₃ := by
  obtain ⟨β, γ, α, b0, b1, c0, c1, a0, a1, e1, e2, e3⟩ : ∃ β γ α : ℚ, 0 ≤ β ∧ β ≤ s - p ∧
      0 ≤ γ ∧ γ ≤ t - p ∧ 0 ≤ α ∧ α ≤ 1 - y - s - t + p ∧ xb ≤ p + β + γ + α ∧
      xa ≤ 1 - s - γ - α ∧ xc ≤ 1 - t - β - α := by
    rcases le_total (1 - t - xc) (s - p) with h1 | h1 <;>
    rcases le_total (1 - s - xa) (t - p) with h2 | h2
    · exact ⟨1 - t - xc, 1 - s - xa, 0, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨1 - t - xc, t - p, 0, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · exact ⟨s - p, 1 - s - xa, 0, by linarith, by linarith, by linarith, by linarith,
        by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨s - p, t - p, min (1 - y - s - t + p) (min (1 - s - xa - (t - p))
        (1 - t - xc - (s - p))), by linarith, by linarith, by linarith, by linarith,
        le_min (by linarith) (le_min (by linarith) (by linarith)), min_le_left _ _, ?_, ?_, ?_⟩
      · rcases min_choice (1 - y - s - t + p) (min (1 - s - xa - (t - p))
          (1 - t - xc - (s - p))) with h | h <;> rw [h]
        · linarith
        · rcases min_choice (1 - s - xa - (t - p)) (1 - t - xc - (s - p)) with h | h <;>
            rw [h] <;> linarith
      · have := (min_le_right (1 - y - s - t + p) _).trans
          (min_le_left (1 - s - xa - (t - p)) (1 - t - xc - (s - p)))
        linarith
      · have := (min_le_right (1 - y - s - t + p) _).trans
          (min_le_right (1 - s - xa - (t - p)) (1 - t - xc - (s - p)))
        linarith
  obtain ⟨θ₁, t1, t1', r1⟩ := exists_share b0 b1
  obtain ⟨θ₂, t2, t2', r2⟩ := exists_share c0 c1
  obtain ⟨θ₃, t3, t3', r3⟩ := exists_share a0 a1
  exact ⟨θ₁, θ₂, θ₃, ⟨t1, t1'⟩, ⟨t2, t2'⟩, ⟨t3, t3'⟩, by linarith, by linarith, by linarith⟩

/-- Averages of the shares: `σ, τ, υ, π` are the indicators of `s`, `t`, `a` and of `s` and `t`. -/
lemma sum_shares {I : Type*} [Fintype I] {p σ τ υ π θ : I → ℚ} {S T Y P θ₁ θ₂ θ₃ : ℚ}
    (hp : ∑ i, p i = 1) (hσ : ∑ i, p i * σ i = S) (hτ : ∑ i, p i * τ i = T)
    (hυ : ∑ i, p i * υ i = Y) (hπ : ∑ i, p i * π i = P)
    (hθ : ∀ i, θ i = π i + (σ i - π i) * θ₁ + (τ i - π i) * θ₂ +
      (1 - υ i - σ i - τ i + π i) * θ₃)
    (h1 : ∀ i, (1 - σ i) * (1 - θ i) =
      1 - σ i - (τ i - π i) * θ₂ - (1 - υ i - σ i - τ i + π i) * θ₃)
    (h2 : ∀ i, (1 - τ i) * (1 - θ i) =
      1 - τ i - (σ i - π i) * θ₁ - (1 - υ i - σ i - τ i + π i) * θ₃) :
    ∑ i, p i * θ i = P + (S - P) * θ₁ + (T - P) * θ₂ + (1 - Y - S - T + P) * θ₃ ∧
    ∑ i, p i * ((1 - σ i) * (1 - θ i)) =
      1 - S - (T - P) * θ₂ - (1 - Y - S - T + P) * θ₃ ∧
    ∑ i, p i * ((1 - τ i) * (1 - θ i)) =
      1 - T - (S - P) * θ₁ - (1 - Y - S - T + P) * θ₃ := by
  have key : ∀ c0 c1 c2 c3 c4 : ℚ,
      ∑ i, p i * (c0 + c1 * σ i + c2 * τ i + c3 * υ i + c4 * π i) =
        c0 + c1 * S + c2 * T + c3 * Y + c4 * P := by
    intro c0 c1 c2 c3 c4
    rw [← hσ, ← hτ, ← hυ, ← hπ, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      show c0 = ∑ i, c0 * p i by rw [← Finset.mul_sum, hp, mul_one], ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hp]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i _ => show p i * θ i = p i * (θ₃ + (θ₁ - θ₃) * σ i +
      (θ₂ - θ₃) * τ i + (-θ₃) * υ i + (1 - θ₁ - θ₂ + θ₃) * π i) by rw [hθ i]; ring, key]
    ring
  · rw [Finset.sum_congr rfl fun i _ => show p i * ((1 - σ i) * (1 - θ i)) =
      p i * ((1 - θ₃) + (θ₃ - 1) * σ i + (θ₃ - θ₂) * τ i + θ₃ * υ i + (θ₂ - θ₃) * π i) by
        rw [h1 i]; ring, key]
    ring
  · rw [Finset.sum_congr rfl fun i _ => show p i * ((1 - τ i) * (1 - θ i)) =
      p i * ((1 - θ₃) + (θ₃ - θ₁) * σ i + (θ₃ - 1) * τ i + θ₃ * υ i + (θ₁ - θ₃) * π i) by
        rw [h2 i]; ring, key]
    ring

/-- Everything about the `0/1` values on one stable set. -/
lemma share_facts {σ τ υ θ₁ θ₂ θ₃ : ℚ} (hσ : σ = 0 ∨ σ = 1) (hτ : τ = 0 ∨ τ = 1)
    (hυ : υ = 0 ∨ υ = 1) (h1 : υ * σ = 0) (h2 : υ * τ = 0) (t1 : 0 ≤ θ₁ ∧ θ₁ ≤ 1)
    (t2 : 0 ≤ θ₂ ∧ θ₂ ≤ 1) (t3 : 0 ≤ θ₃ ∧ θ₃ ≤ 1) {θ : ℚ}
    (hθ : θ = σ * τ + (σ - σ * τ) * θ₁ + (τ - σ * τ) * θ₂ + (1 - υ - σ - τ + σ * τ) * θ₃) :
    (0 ≤ θ ∧ θ ≤ 1) ∧ (σ = 1 → τ = 1 → θ = 1) ∧
    (1 - σ) * (1 - θ) = 1 - σ - (τ - σ * τ) * θ₂ - (1 - υ - σ - τ + σ * τ) * θ₃ ∧
    (1 - τ) * (1 - θ) = 1 - τ - (σ - σ * τ) * θ₁ - (1 - υ - σ - τ + σ * τ) * θ₃ := by
  subst hθ
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> rcases hυ with rfl | rfl <;>
    first
    | (norm_num at h1; done)
    | (norm_num at h2; done)
    | (refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2])

/-- One stable set of the shortened graph gives a point of `stab G`: `b` with share `θ`, and
otherwise `a` and `c` where allowed. -/
lemma point_mem [DecidableEq V] {G : SimpleGraph V} {s a b c t : V} (C : Chain3 G s a b c t)
    {S : Set {w | w ≠ b ∧ w ≠ c}} (hS : (shorten G a b c t).IsIndepSet S) (Y T)
    (hY : Y.1 = s) (hT : T.1 = t) {θ : ℚ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h2 : Y ∈ S → T ∈ S → θ = 1) :
    (fun w => if w = a then (1 - S.indicator 1 Y) * (1 - θ) else if w = b then θ else
      if w = c then (1 - S.indicator 1 T) * (1 - θ) else
      if h : w ≠ b ∧ w ≠ c then S.indicator 1 ⟨w, h⟩ else 0) ∈ stab G := by
  classical
  have ab := (C.ha b).2 (.inr rfl)
  have bc := (C.hb c).2 (.inr rfl)
  have hac := C.hac
  have I1 := subset_convexHull ℚ {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}
    ⟨_, indep_extend C hS Y T hY hT (Pa := False) (Pb := True) (Pc := False) (by simp) (by simp)
      (by simp) (by simp), rfl⟩
  have I2 := subset_convexHull ℚ {x : V → ℚ | ∃ S : Set V, G.IsIndepSet S ∧ x = S.indicator 1}
    ⟨_, indep_extend C hS Y T hY hT (Pa := Y ∉ S) (Pb := False) (Pc := T ∉ S) (by simp) (by simp)
      id id, rfl⟩
  have := (convex_convexHull ℚ _) I1 I2 h0 (sub_nonneg.2 h1) (by ring)
  refine (congrArg (· ∈ stab G) (funext fun w => ?_)).mpr this
  by_cases w1 : w = a
  · subst w1
    by_cases hy : Y ∈ S <;> simp [hy, ab.ne, hac]
  by_cases w2 : w = b
  · subst w2; simp [w1, bc.ne]
  by_cases w3 : w = c
  · subst w3
    by_cases hy : T ∈ S <;> simp [hy, w1, w2]
  by_cases hw : (⟨w, w2, w3⟩ : {w | w ≠ b ∧ w ≠ c}) ∈ S <;>
    simp [w1, w2, w3, hw]

/-- **Chain lemma, forward direction, for chains with at least 3 interior vertices.** If the graph
with the path `a b c t` replaced by the edge `a t` is h-perfect, so is `G`. -/
theorem HPerfect.of_shorten {G : SimpleGraph V} {s a b c t : V} (C : Chain3 G s a b c t)
    (h : HPerfect (shorten G a b c t)) : HPerfect G := by
  classical
  intro z hz
  have as' := (C.ha s).2 (.inl rfl)
  have ab := (C.ha b).2 (.inr rfl)
  have bc := (C.hb c).2 (.inr rfl)
  have ct := (C.hc t).2 (.inr rfl)
  have hac := C.hac
  have eas := hz.edge _ _ as'
  have eab := hz.edge _ _ ab
  have ebc := hz.edge _ _ bc
  have ect := hz.edge _ _ ct
  have na := hz.nonneg a
  have nb := hz.nonneg b
  have nc := hz.nonneg c
  let A : {w | w ≠ b ∧ w ≠ c} := ⟨a, ab.ne, C.hac⟩
  let Y : {w | w ≠ b ∧ w ≠ c} := ⟨s, C.hsb, C.hsc⟩
  let T : {w | w ≠ b ∧ w ≠ c} := ⟨t, C.htb, ct.ne'⟩
  obtain ⟨I, _, p, x, hp, hp1, hx, he⟩ := mem_convexHull_iff_exists_fintype.mp
    (h _ (inHStab_shorten C hz))
  change ∀ i, ∃ S : Set {w | w ≠ b ∧ w ≠ c}, (shorten G a b c t).IsIndepSet S ∧
    x i = S.indicator 1 at hx
  choose S hS hxS using hx
  have marg : ∀ w, ∑ i, p i * (S i).indicator (1 : {w | w ≠ b ∧ w ≠ c} → ℚ) w =
      if w.1 = a then max (z a + z b + z c - 1) 0 else z w.1 := fun w => by
    have := congrFun he w
    rw [Finset.sum_apply] at this
    simpa [hxS] using this
  set y := max (z a + z b + z c - 1) 0 with hydef
  let σ : I → ℚ := fun i => (S i).indicator 1 Y
  let τ : I → ℚ := fun i => (S i).indicator 1 T
  let υ : I → ℚ := fun i => (S i).indicator 1 A
  have mσ : ∑ i, p i * σ i = z s := by simpa [Y, as'.ne'] using marg Y
  have mτ : ∑ i, p i * τ i = z t := by simpa [T, C.hta] using marg T
  have mυ : ∑ i, p i * υ i = y := by simpa [A] using marg A
  have cases3 : ∀ i, (σ i = 0 ∨ σ i = 1) ∧ (τ i = 0 ∨ τ i = 1) ∧ (υ i = 0 ∨ υ i = 1) ∧
      υ i * σ i = 0 ∧ υ i * τ i = 0 := by
    intro i
    have h1 : ¬ (A ∈ S i ∧ Y ∈ S i) := fun h => hS i h.1 h.2
      (fun e => as'.ne (congrArg Subtype.val e)) (by simp [A, Y, as'])
    have h2 : ¬ (A ∈ S i ∧ T ∈ S i) := fun h => hS i h.1 h.2
      (fun e => C.hta (congrArg Subtype.val e).symm) (by simp [A, T, edge_adj, C.hta.symm])
    simp only [σ, τ, υ, Set.indicator_apply, Pi.one_apply]
    by_cases hA : A ∈ S i
    · have hY : Y ∉ S i := fun h => h1 ⟨hA, h⟩
      have hT : T ∉ S i := fun h => h2 ⟨hA, h⟩
      simp [hA, hY, hT]
    · by_cases hY : Y ∈ S i <;> by_cases hT : T ∈ S i <;> simp [hA, hY, hT]
  set P := ∑ i, p i * (σ i * τ i) with hP
  have P1 : P ≤ z s := by
    rw [← mσ]; refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    rcases (cases3 i).1 with e | e <;> rcases (cases3 i).2.1 with e' | e' <;> simp [e, e']
  have P2 : P ≤ z t := by
    rw [← mτ]; refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    rcases (cases3 i).1 with e | e <;> rcases (cases3 i).2.1 with e' | e' <;> simp [e, e']
  have P3 : z s + z t + y - 1 ≤ P := by
    rw [← mσ, ← mτ, ← mυ, ← hp1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have : σ i + τ i + υ i - 1 ≤ σ i * τ i := by
      obtain ⟨h1, h2, h3, h4, h5⟩ := cases3 i
      generalize σ i = x1 at *
      generalize τ i = x2 at *
      generalize υ i = x3 at *
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
        first
        | (norm_num at h4; done)
        | (norm_num at h5; done)
        | norm_num
    nlinarith [mul_le_mul_of_nonneg_left this (hp i)]
  obtain ⟨θ₁, θ₂, θ₃, t1, t2, t3, E1, E2, E3⟩ := exists_shares (le_max_left _ _) P3 P1 P2
    (by linarith) (by linarith) eab ebc
    (by rcases max_cases (z a + z b + z c - 1) 0 with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] <;> linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ : I → ℚ, ∀ i, θ i = σ i * τ i + (σ i - σ i * τ i) * θ₁ +
      (τ i - σ i * τ i) * θ₂ + (1 - υ i - σ i - τ i + σ i * τ i) * θ₃ := ⟨_, fun _ => rfl⟩
  have facts := fun i => share_facts (cases3 i).1 (cases3 i).2.1 (cases3 i).2.2.1
    (cases3 i).2.2.2.1 (cases3 i).2.2.2.2 t1 t2 t3 (hθ i)
  obtain ⟨F1, F2, F3⟩ := sum_shares hp1 mσ mτ mυ hP.symm hθ (fun i => (facts i).2.2.1)
    (fun i => (facts i).2.2.2)
  have R := (convex_convexHull ℚ _).sum_mem (t := Finset.univ) (fun i _ => hp i) hp1
    fun i _ => point_mem C (hS i) Y T rfl rfl (facts i).1.1 (facts i).1.2
      fun h1 h2 => (facts i).2.1 (Set.indicator_of_mem h1 _) (Set.indicator_of_mem h2 _)
  have R1 := update_mem_stab R a (r := z a) na (by
    refine E2.trans (le_of_eq ?_)
    rw [← F2, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [σ])
  have R2 := update_mem_stab R1 b (r := z b) nb (by
    rw [Function.update_of_ne ab.ne']
    refine E1.trans (le_of_eq ?_)
    rw [← F1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [ab.ne'])
  have R3 := update_mem_stab R2 c (r := z c) nc (by
    rw [Function.update_of_ne bc.ne', Function.update_of_ne hac.symm]
    refine E3.trans (le_of_eq ?_)
    rw [← F3, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [τ, hac.symm, bc.ne'])
  convert R3 using 1
  funext w
  by_cases w1 : w = c
  · subst w1; simp
  by_cases w2 : w = b
  · subst w2; simp [w1]
  by_cases w3 : w = a
  · subst w3; simp [w1, w2]
  have := marg ⟨w, w2, w1⟩
  simp only [w3, if_false] at this
  simp [w1, w2, w3, Finset.sum_apply, this]

end ErdosSwarm.Erdos530HPerfect
