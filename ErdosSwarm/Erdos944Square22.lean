import ErdosSwarm.Erdos944Strip2

/-!
# The 37-vertex square graph `squareGraph 3 2 2` for Erdős #944 (k = 5, r = 2)

Lean-checked. `squareGraph 3 2 2` lives on `ZMod 37`; its nonedges are the offsets `i + 6 j`
with `|i|, |j| ≤ 2`. We prove `Hyp944 (squareGraph 3 2 2) 9 4 2`, so the graph is 5-chromatic,
vertex-critical, and has no critical set of at most two edges (Erdős #944 with `k = 5`, `r = 2`).

The deletion clause rests on `Sq22.edges_ge`: every 10-set of sites spans at least three edges.
After a translation we may assume the set contains `0`. The depth-first search `Sq22.go` runs
over increasing 9-sets of `1, …, 36` and prunes once three edges are spanned. `Sq22.go_ok`
evaluates it with `decide +kernel`, by kernel reduction alone. `Sq22.go_sound` and
`Sq22.edges_pc_le` turn the search into the edge count. The colouring clause is the accepted
`square_colorable`.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944.LargeK

namespace Sq22

/-- The number of entries of `cur` adjacent to `x`. -/
def cnt {α : Type*} (adj : α → α → Bool) (x : α) (cur : List α) : ℕ := (cur.filter (adj x)).length

/-- Edges inside `T` plus edges between `T` and `cur`, counted along `T`. -/
def pc {α : Type*} (adj : α → α → Bool) : List α → List α → ℕ
  | [], _ => 0
  | x :: T, cur => cnt adj x cur + pc adj T (x :: cur)

/-- `go adj r cands cur e j = true` certifies that no `j`-element sublist of `cands` added to
`cur` keeps the edge count `e` at most `r`. -/
def go (adj : ℕ → ℕ → Bool) (r : ℕ) : List ℕ → List ℕ → ℕ → ℕ → Bool
  | _, _, _, 0 => false
  | [], _, _, _ + 1 => true
  | x :: xs, cur, e, j + 1 =>
      (if e + cnt adj x cur ≤ r then go adj r xs (x :: cur) (e + cnt adj x cur) j else true) &&
        go adj r xs cur e (j + 1)

theorem go_sound (adj : ℕ → ℕ → Bool) (r : ℕ) :
    ∀ (cands cur : List ℕ) (e j : ℕ), go adj r cands cur e j = true →
      ∀ T : List ℕ, T.Sublist cands → T.length = j → r < e + pc adj T cur := by
  intro cands
  induction cands with
  | nil =>
    intro cur e j h T hT hlen
    cases j with
    | zero => simp [go] at h
    | succ j =>
      rw [List.sublist_nil.mp hT] at hlen
      simp at hlen
  | cons x xs ih =>
    intro cur e j h T hT hlen
    cases j with
    | zero => simp [go] at h
    | succ j =>
      simp only [go, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases hT with
      | cons _ hT' => exact ih cur e (j + 1) h2 T hT' hlen
      | cons_cons _ hT' =>
        rename_i T'
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        simp only [pc]
        by_cases hle : e + cnt adj x cur ≤ r
        · rw [if_pos hle] at h1
          have := ih (x :: cur) (e + cnt adj x cur) j h1 T' hT' hlen
          omega
        · omega

/-- Close offsets `i + 6 j` with `|i|, |j| ≤ 2` modulo 37. -/
def closeB (d : ℕ) : Bool := (119982292471 >>> d) % 2 == 1

/-- The bitmask lists exactly the close offsets. -/
theorem closeB_iff : ∀ d : Fin 37, closeB d = true ↔
    (d : ℕ) ∈ [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33,
      35, 36] := by decide

/-- Adjacency of `squareGraph 3 2 2` on representatives `0, …, 36`. -/
def adj37 (i j : ℕ) : Bool := !closeB ((j + 37 - i) % 37)

/-- The 25 short displacements `(i, j)`, `|i|, |j| ≤ 2`. -/
def pairs : List (ℤ × ℤ) :=
  [(-2,-2),(-2,-1),(-2,0),(-2,1),(-2,2),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),(0,0),
   (0,1),(0,2),(1,-2),(1,-1),(1,0),(1,1),(1,2),(2,-2),(2,-1),(2,0),(2,1),(2,2)]

theorem pairs_close : ∀ p ∈ pairs, closeB (((p.1 + 6 * p.2 : ℤ) : ZMod 37)).val = true := by decide

theorem close_pairs : ∀ d : ZMod 37, closeB d.val = true →
    ∃ p ∈ pairs, d = ((p.1 + 6 * p.2 : ℤ) : ZMod 37) := by decide

theorem pairs_small : ∀ p ∈ pairs, |p.1| < 3 ∧ |p.2| < 3 := by decide

theorem val_sub37 : ∀ u v : ZMod 37, (v - u).val = (v.val + 37 - u.val) % 37 := by decide

/-- `adj37` is the adjacency of `squareGraph 3 2 2` on values. -/
theorem adj37_iff (u v : SquareSite 3 2 2) :
    (squareGraph 3 2 2).Adj u v ↔ adj37 u.val v.val = true := by
  have key : ¬ (squareGraph 3 2 2).Adj u v ↔ closeB (v - u).val = true := by
    rw [squareGraph_not_adj_iff (by norm_num)]
    constructor
    · rintro ⟨i, j, hi, hj, h⟩
      have hi' : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by
        rw [abs_lt] at hi; push_cast at hi; omega
      have hj' : j = -2 ∨ j = -1 ∨ j = 0 ∨ j = 1 ∨ j = 2 := by
        rw [abs_lt] at hj; push_cast at hj; omega
      have hp : (i, j) ∈ pairs := by
        rcases hi' with rfl | rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl | rfl <;>
          decide
      have := pairs_close _ hp
      rw [h]
      simpa using this
    · intro h
      obtain ⟨p, hp, hd⟩ := close_pairs _ h
      obtain ⟨h1, h2⟩ := pairs_small p hp
      exact ⟨p.1, p.2, by exact_mod_cast h1, by exact_mod_cast h2, by simpa using hd⟩
  unfold adj37
  rw [← val_sub37 u v, ← not_iff_not, key]
  cases closeB (v - u).val <;> simp

/-- Translations are automorphisms of every square graph. -/
theorem squareGraph_adj_add {s a b : ℕ} (u v c : SquareSite s a b) :
    (squareGraph s a b).Adj (u + c) (v + c) ↔ (squareGraph s a b).Adj u v := by
  rw [← not_iff_not, squareGraph_not_adj_iff_eq_or, squareGraph_not_adj_iff_eq_or,
    add_sub_add_right_eq_sub, add_left_inj]

theorem go_ok : go adj37 2 (List.range' 1 36) [0] 0 9 = true := by decide +kernel


theorem pc_map {α β : Type*} (adj : β → β → Bool) (f : α → β) :
    ∀ (T cur : List α), pc adj (T.map f) (cur.map f) = pc (fun x y => adj (f x) (f y)) T cur := by
  intro T
  induction T with
  | nil => intro cur; rfl
  | cons x T ih =>
    intro cur
    show cnt adj (f x) (cur.map f) + pc adj (T.map f) ((x :: cur).map f) =
      cnt (fun x y => adj (f x) (f y)) x cur + pc _ T (x :: cur)
    rw [ih]
    congr 1
    simp [cnt, List.filter_map, Function.comp_def]

/-- Adding a vertex `x` outside `cur` adds at least its edges to `cur`. -/
theorem edges_cons_ge {V : Type*} [Finite V] (G : SimpleGraph V) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) (x : V) (cur : List V) (hx : x ∉ cur)
    (hcur : cur.Nodup) :
    (G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ cur}).ncard + cnt adj x cur ≤
      (G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ x :: cur}).ncard := by
  classical
  set A := G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ cur} with hA
  set Y : Set V := {y | y ∈ cur ∧ G.Adj x y} with hY
  have hYc : Y.ncard = cnt adj x cur := by
    have : Y = ↑((cur.filter (adj x)).toFinset) := by
      ext y; simp [Y, hadj]
    rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hcur.filter _)]
    rfl
  have hB : ((fun y => s(x, y)) '' Y).ncard = Y.ncard :=
    Set.ncard_image_of_injective _ (fun a b h => Sym2.congr_right.mp h)
  have hdisj : Disjoint A ((fun y => s(x, y)) '' Y) := by
    rw [Set.disjoint_left]
    rintro e ⟨_, he⟩ ⟨y, _, rfl⟩
    exact hx (he x (Sym2.mem_mk_left x y))
  have hsub : A ∪ ((fun y => s(x, y)) '' Y) ⊆
      G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ x :: cur} := by
    rintro e (⟨he, hm⟩ | ⟨y, ⟨hy, hxy⟩, rfl⟩)
    · exact ⟨he, fun z hz => List.mem_cons_of_mem _ (hm z hz)⟩
    · refine ⟨(SimpleGraph.mem_edgeSet G).mpr hxy, fun z hz => ?_⟩
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · simp
      · exact List.mem_cons_of_mem _ hy
  rw [← hYc, ← hB, ← Set.ncard_union_eq hdisj]
  exact Set.ncard_le_ncard hsub

/-- `pc` counts at most the new edges spanned by `T ++ cur`. -/
theorem edges_pc_le {V : Type*} [Finite V] (G : SimpleGraph V) (adj : V → V → Bool)
    (hadj : ∀ u v, adj u v = true ↔ G.Adj u v) :
    ∀ (T cur : List V), (T ++ cur).Nodup →
      (G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ cur}).ncard + pc adj T cur ≤
        (G.edgeSet ∩ {e : Sym2 V | ∀ z ∈ e, z ∈ T ++ cur}).ncard := by
  intro T
  induction T with
  | nil => intro cur _; simp [pc]
  | cons x T ih =>
    intro cur hnd
    have hperm : (T ++ x :: cur).Perm (x :: (T ++ cur)) := List.perm_middle
    have hnd' : (T ++ x :: cur).Nodup := hperm.nodup_iff.mpr hnd
    have h1 := ih (x :: cur) hnd'
    have hx : x ∉ cur := fun h => (List.nodup_cons.mp hnd).1 (List.mem_append_right _ h)
    have hcur : cur.Nodup := (List.nodup_cons.mp hnd).2.of_append_right
    have h2 := edges_cons_ge G adj hadj x cur hx hcur
    have hset : {e : Sym2 V | ∀ z ∈ e, z ∈ T ++ x :: cur} =
        {e : Sym2 V | ∀ z ∈ e, z ∈ x :: T ++ cur} := by
      ext e
      simp only [Set.mem_ofPred_eq, List.cons_append, hperm.mem_iff]
    rw [hset] at h1
    simp only [pc]
    omega

/-- Translating by `-c` does not increase the number of spanned edges. -/
theorem edges_translate_le (t : Finset (SquareSite 3 2 2)) (c : SquareSite 3 2 2) :
    ((squareGraph 3 2 2).edgeSet ∩ {e : Sym2 _ | ∀ z ∈ e, z ∈ t.image (· - c)}).ncard ≤
      ((squareGraph 3 2 2).edgeSet ∩ {e : Sym2 _ | ∀ z ∈ e, z ∈ t}).ncard := by
  refine le_trans (Set.ncard_le_ncard (t := Sym2.map (· - c) ''
    ((squareGraph 3 2 2).edgeSet ∩ {e : Sym2 _ | ∀ z ∈ e, z ∈ t})) ?_ (Set.toFinite _))
    (Set.ncard_image_le (Set.toFinite _))
  rintro e ⟨he, hm⟩
  induction e using Sym2.ind with
  | h u v =>
    refine ⟨s(u + c, v + c), ⟨?_, ?_⟩, ?_⟩
    · rw [SimpleGraph.mem_edgeSet, squareGraph_adj_add]; exact he
    · intro z hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hm u (Sym2.mem_mk_left u v))
        simpa using hw
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (hm v (Sym2.mem_mk_right u v))
        simpa using hw
    · simp

/-- Every 10-set of sites of `squareGraph 3 2 2` spans at least three edges. -/
theorem edges_ge (t : Finset (SquareSite 3 2 2)) (ht : t.card = 10) :
    2 < ((squareGraph 3 2 2).edgeSet ∩ {e : Sym2 _ | ∀ x ∈ e, x ∈ t}).ncard := by
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
  refine lt_of_lt_of_le ?_ (edges_translate_le t c)
  set t' := t.image (· - c) with ht'def
  have ht' : t'.card = 10 := by
    rw [ht'def, Finset.card_image_of_injective _ (sub_left_injective)]; exact ht
  have h0 : (0 : SquareSite 3 2 2) ∈ t' := Finset.mem_image.mpr ⟨c, hc, sub_self c⟩
  set L : List ℕ := ((t'.erase 0).image ZMod.val).sort with hLdef
  have hLmem : ∀ n, n ∈ L ↔ ∃ y ∈ t'.erase 0, y.val = n := by
    intro n; rw [hLdef, Finset.mem_sort, Finset.mem_image]
  have hLlen : L.length = 9 := by
    rw [hLdef, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective _),
      Finset.card_erase_of_mem h0, ht']
  have hLsub : L.Sublist (List.range' 1 36) := by
    refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·))
      (List.subperm_of_subset (Finset.sort_nodup _ _) ?_) (Finset.pairwise_sort _ _) ?_
    · intro n hn
      obtain ⟨y, hy, rfl⟩ := (hLmem n).mp hn
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have h1 : y.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
      have h2 : y.val < 37 := ZMod.val_lt y
      rw [List.mem_range']
      exact ⟨y.val - 1, by omega, by omega⟩
    · decide
  have hgo := go_sound adj37 2 _ [0] 0 9 go_ok L hLsub hLlen
  set L' : List (SquareSite 3 2 2) := L.map Nat.cast with hL'def
  have hmap : L'.map ZMod.val = L := by
    rw [hL'def, List.map_map]
    conv_rhs => rw [← List.map_id L]
    apply List.map_congr_left
    intro n hn
    obtain ⟨y, hy, rfl⟩ := (hLmem n).mp hn
    simp
  have hL'mem : ∀ x, x ∈ L' ↔ x ∈ t'.erase 0 := by
    intro x; rw [hL'def, List.mem_map]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨y, hy, rfl⟩ := (hLmem n).mp hn
      simpa [ZMod.natCast_zmod_val] using hy
    · intro hx
      exact ⟨x.val, (hLmem _).mpr ⟨x, hx, rfl⟩, ZMod.natCast_zmod_val x⟩
  have hnd : (L' ++ [0]).Nodup := by
    refine List.Nodup.append (List.Nodup.of_map ZMod.val (hmap ▸ Finset.sort_nodup _ _))
      (List.nodup_singleton _) ?_
    intro a ha hb
    rw [List.mem_singleton] at hb
    subst hb
    simp [hL'mem] at ha
  have hpc : pc adj37 L [0] = pc (fun u v : SquareSite 3 2 2 => adj37 u.val v.val) L' [0] := by
    have := pc_map adj37 ZMod.val L' [0]
    simp only [List.map_cons, List.map_nil, ZMod.val_zero, hmap] at this
    exact this
  have hcnt := edges_pc_le (squareGraph 3 2 2) (fun u v => adj37 u.val v.val)
    (fun u v => (adj37_iff u v).symm) L' [0] hnd
  have hset : {e : Sym2 (SquareSite 3 2 2) | ∀ z ∈ e, z ∈ L' ++ [0]} =
      {e : Sym2 (SquareSite 3 2 2) | ∀ z ∈ e, z ∈ t'} := by
    ext e
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton, hL'mem, Finset.mem_erase]
    refine forall₂_congr fun z _ => ?_
    constructor
    · rintro (⟨_, h⟩ | rfl)
      · exact h
      · exact h0
    · intro h
      by_cases hz : z = 0
      · exact Or.inr hz
      · exact Or.inl ⟨hz, h⟩
  rw [hset] at hcnt
  omega

end Sq22

/-- `squareGraph 3 2 2` (37 sites) satisfies `Hyp944` with `q = 9`, `m = 4`, `r = 2`. Lean-checked:
every 10-set of sites spans at least three edges by a kernel-checked search (`Sq22.edges_ge`). -/
theorem squareGraph_three_two_two_hyp944 :
    Hyp944 (squareGraph 3 2 2) (3 ^ 2) (2 * 2) (3 - 1) := by
  refine ⟨?_, indep_le_of_edges _ _ _ ?_, square_colorable (by norm_num) (by norm_num)⟩
  · rw [Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  · intro t ht
    exact Sq22.edges_ge t ht

end ErdosSwarm.Erdos944.LargeK
