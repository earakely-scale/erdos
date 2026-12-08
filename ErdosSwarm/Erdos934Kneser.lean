import FormalConjectures.ErdosProblems.«934»

/-!
# Erdős Problem 934: `h₃(4) ≥ 71` from the odd graph `KG(7,3)`

FC's `Erdos934.h t d` is the least `m` such that every graph with at least `m` edges and maximum
degree at most `d` has two edges at distance at least `t`.

* `hasFarEdges_three` (an upper bound, needed because `h` is an `sInf`): if `G` has maximum
  degree `≤ d` and more than `2d(1 + d + d²)` edges, it has two edges at distance `≥ 3`. Fix an
  edge `uv`. If no edge is far from it, every edge has an endpoint within distance `2` of `u` or
  `v`; there are at most `2(1 + d + d²)` such vertices and each lies on at most `d` edges.
* `kneser` is the odd graph `KG(7,3)` on `Fin 35`: vertex `i` is the three-element subset of
  `{0, …, 6}` with bit mask `mask i`, and two vertices are adjacent when the subsets are
  disjoint. It is `4`-regular with `70` edges (`kneser_ncard_edgeSet`).
* `kneser_not_hasFarEdges`: two of its edges are never at distance `≥ 3`. Two subsets whose
  intersection does not have exactly one element are at distance `≤ 2` (`near_spec`), and among
  the four endpoint pairs of any two edges one is such a pair (`near_edges`). Both are finite
  checks done by the kernel.
* `le_h_three_four`: `71 ≤ h 3 4` (Kumar–Mohar–Pragada), hence `ccjk_conjecture_false`: the
  bound `h₃(d) ≤ d³ − d² + d + 2` conjectured by Cambie et al. fails at `d = 4`.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

/-- In `ℕ∞`, `3 ≤ e` is `2 < e`. -/
theorem three_le_iff_two_lt (e : ℕ∞) : (3 : ℕ∞) ≤ e ↔ 2 < e := by
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  exact ENat.add_one_le_iff (by decide)

/- ### The upper bound -/

open Classical in
/-- A finset containing every vertex at distance at most `2` from `a`. -/
noncomputable def ball2 {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) : Finset (Fin n) :=
  insert a ((G.neighborSet a).toFinset ∪
    (G.neighborSet a).toFinset.biUnion fun c => (G.neighborSet c).toFinset)

theorem mem_ball2 {n : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (h : ¬ (2 : ℕ∞) < G.edist a b) : b ∈ ball2 G a := by
  classical
  rw [SimpleGraph.two_lt_edist_iff] at h
  unfold ball2
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Set.mem_toFinset,
    SimpleGraph.mem_neighborSet]
  by_cases hab : a = b
  · exact Or.inl hab.symm
  by_cases hadj : G.Adj a b
  · exact Or.inr (Or.inl hadj)
  have hne : G.commonNeighbors a b ≠ ∅ := fun hc => h ⟨hab, hadj, hc⟩
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 hne
  rw [SimpleGraph.mem_commonNeighbors] at hc
  exact Or.inr (Or.inr ⟨c, hc.1, hc.2.symm⟩)

theorem card_ball2_le {n d : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (a : Fin n) :
    (ball2 G a).card ≤ 1 + d + d * d := by
  classical
  have hN : ∀ v, (G.neighborSet v).toFinset.card ≤ d := fun v => by
    rw [← Set.ncard_eq_toFinset_card']
    exact hdeg v
  unfold ball2
  have h1 := Finset.card_insert_le a ((G.neighborSet a).toFinset ∪
    (G.neighborSet a).toFinset.biUnion fun c => (G.neighborSet c).toFinset)
  have h2 := Finset.card_union_le (G.neighborSet a).toFinset
    ((G.neighborSet a).toFinset.biUnion fun c => (G.neighborSet c).toFinset)
  have h3 := Finset.card_biUnion_le (s := (G.neighborSet a).toFinset)
    (t := fun c => (G.neighborSet c).toFinset)
  have h4 : ∑ c ∈ (G.neighborSet a).toFinset, (G.neighborSet c).toFinset.card ≤
      (G.neighborSet a).toFinset.card * d := by
    simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (G.neighborSet a).toFinset
      (fun c => (G.neighborSet c).toFinset.card) d fun c _ => hN c
  have h5 := Nat.mul_le_mul_right d (hN a)
  have h6 := hN a
  linarith

/-- Maximum degree `≤ d` and more than `2d(1 + d + d²)` edges force two edges at distance
`≥ 3`. -/
theorem hasFarEdges_three {d n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (hE : 2 * (d * (1 + d + d * d)) < G.edgeSet.ncard) : HasFarEdges G 3 := by
  classical
  by_contra H
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : G.edgeSet.ncard ≠ 0)
  induction e using Sym2.ind with
  | h u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  set S := ball2 G u ∪ ball2 G v with hS
  have hmem : ∀ w x, G.Adj w x → w ∈ S ∨ x ∈ S := by
    intro w x hwx
    by_contra! hc
    apply H
    refine ⟨u, v, w, x, he, hwx, ?_⟩
    intro a ha b hb
    rw [Nat.cast_ofNat, three_le_iff_two_lt]
    by_contra hab
    have hb' : b ∈ ball2 G a := mem_ball2 G hab
    have hbS : b ∈ S := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with h | h
      · rw [h] at hb'
        exact Finset.mem_union_left _ hb'
      · rw [h] at hb'
        exact Finset.mem_union_right _ hb'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with h | h
    · rw [h] at hbS
      exact hc.1 hbS
    · rw [h] at hbS
      exact hc.2 hbS
  set T : Finset (Sym2 (Fin n)) :=
    S.biUnion fun s => (G.neighborSet s).toFinset.image fun y => s(s, y) with hT
  have hsub : G.edgeSet ⊆ (T : Set (Sym2 (Fin n))) := by
    intro e he'
    induction e using Sym2.ind with
    | h w x =>
      rw [SimpleGraph.mem_edgeSet] at he'
      rw [Finset.mem_coe, hT, Finset.mem_biUnion]
      rcases hmem w x he' with hw | hx
      · exact ⟨w, hw, Finset.mem_image.2 ⟨x, by simpa using he', rfl⟩⟩
      · exact ⟨x, hx, Finset.mem_image.2 ⟨w, by simpa using he'.symm, Sym2.eq_swap⟩⟩
  have hTcard : T.card ≤ S.card * d := by
    refine (Finset.card_biUnion_le).trans ?_
    have : ∀ s ∈ S, ((G.neighborSet s).toFinset.image fun y => s(s, y)).card ≤ d :=
      fun s _ => Finset.card_image_le.trans (by
        rw [← Set.ncard_eq_toFinset_card']
        exact hdeg s)
    simpa using Finset.sum_le_card_nsmul _ _ d this
  have hScard : S.card ≤ 2 * (1 + d + d * d) := by
    have : S.card ≤ (ball2 G u).card + (ball2 G v).card := Finset.card_union_le _ _
    have := card_ball2_le G hdeg u
    have := card_ball2_le G hdeg v
    omega
  have hle := (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (Set.ncard_coe_finset T).le
  have : S.card * d ≤ 2 * (d * (1 + d + d * d)) :=
    calc S.card * d ≤ (2 * (1 + d + d * d)) * d := Nat.mul_le_mul_right d hScard
      _ = 2 * (d * (1 + d + d * d)) := by ring
  omega

/- ### The odd graph `KG(7,3)` -/

/-- Bit masks of the `35` three-element subsets of `{0, …, 6}`, in increasing order. -/
def mask : Fin 35 → ℕ :=
  ![7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70,
    73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]

theorem mask_land_self_ne_zero : ∀ i, mask i &&& mask i ≠ 0 := by decide

/-- The odd graph `KG(7,3)`: three-element subsets of a seven-element set, adjacent when
disjoint. -/
def kneser : SimpleGraph (Fin 35) where
  Adj i j := mask i &&& mask j = 0
  symm := ⟨fun i j h => by rwa [Nat.land_comm]⟩
  loopless := ⟨fun i h => mask_land_self_ne_zero i h⟩

instance : DecidableRel kneser.Adj := fun i j =>
  inferInstanceAs (Decidable (mask i &&& mask j = 0))

theorem kneser_adj (i j : Fin 35) : kneser.Adj i j ↔ mask i &&& mask j = 0 := Iff.rfl

theorem kneser_card_filter : ∀ v : Fin 35,
    (Finset.univ.filter fun w => mask v &&& mask w = 0).card = 4 := by decide

/-- `KG(7,3)` is `4`-regular. -/
theorem kneser_ncard_neighborSet (v : Fin 35) : (kneser.neighborSet v).ncard = 4 := by
  rw [← kneser_card_filter v, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [kneser_adj]

theorem kneser_degree (v : Fin 35) : kneser.degree v = 4 := by
  rw [← kneser_ncard_neighborSet v, ← SimpleGraph.card_neighborFinset_eq_degree,
    Set.ncard_eq_toFinset_card']
  rfl

/-- `KG(7,3)` has `70` edges. -/
theorem kneser_ncard_edgeSet : kneser.edgeSet.ncard = 70 := by
  have h := kneser.sum_degrees_eq_twice_card_edges
  simp only [kneser_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

/-- The same masks as a list. -/
def maskList : List ℕ :=
  [7, 11, 13, 14, 19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 49, 50, 52, 56, 67, 69, 70,
    73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 104, 112]

theorem mask_mem : ∀ i, mask i ∈ maskList := by decide

/-- `nearM x y`: the bit masks `x` and `y` do not share exactly one bit. -/
def nearM (x y : ℕ) : Bool :=
  (x &&& y == 0) || (((x &&& y) &&& ((x &&& y) - 1)) != 0)

/-- `near a b`: the subsets of `a` and `b` do not meet in exactly one element. -/
def near (a b : Fin 35) : Bool := nearM (mask a) (mask b)

/-- Near vertices are at distance at most `2`. -/
theorem near_spec : ∀ a b : Fin 35, near a b = true →
    a = b ∨ kneser.Adj a b ∨ ∃ c, kneser.Adj a c ∧ kneser.Adj c b := by
  decide +kernel

/-- Two disjoint pairs of masks always have a near pair of endpoints. -/
theorem nearM_edges : ∀ x ∈ maskList, ∀ y ∈ maskList, x &&& y = 0 →
    ∀ z ∈ maskList, ∀ w ∈ maskList, z &&& w = 0 →
      (nearM x z || nearM x w || nearM y z || nearM y w) = true := by
  decide +kernel

/-- Any two edges have a near pair of endpoints. -/
theorem near_edges (u v w x : Fin 35) (huv : kneser.Adj u v) (hwx : kneser.Adj w x) :
    (near u w || near u x || near v w || near v x) = true :=
  nearM_edges _ (mask_mem u) _ (mask_mem v) huv _ (mask_mem w) _ (mask_mem x) hwx

theorem not_two_lt_edist_of_near {a b : Fin 35} (h : near a b = true) :
    ¬ (2 : ℕ∞) < kneser.edist a b := by
  rw [SimpleGraph.two_lt_edist_iff]
  rintro ⟨hne, hadj, hcn⟩
  rcases near_spec a b h with h | h | ⟨c, hac, hcb⟩
  · exact hne h
  · exact hadj h
  · have hc : c ∈ kneser.commonNeighbors a b :=
      (kneser.mem_commonNeighbors).2 ⟨hac, hcb.symm⟩
    rw [hcn] at hc
    exact hc

/-- Any two edges of `KG(7,3)` are at distance less than `3`. -/
theorem kneser_not_hasFarEdges : ¬ HasFarEdges kneser 3 := by
  rintro ⟨u, v, w, x, huv, hwx, hfar⟩
  have key : ∀ a ∈ ({u, v} : Set (Fin 35)), ∀ b ∈ ({w, x} : Set (Fin 35)),
      near a b = false := by
    intro a ha b hb
    by_contra hn
    exact not_two_lt_edist_of_near (by simpa using hn) ((three_le_iff_two_lt _).1 (hfar a ha b hb))
  have h := near_edges u v w x huv hwx
  rw [key u (by simp) w (by simp), key u (by simp) x (by simp), key v (by simp) w (by simp),
    key v (by simp) x (by simp)] at h
  exact Bool.false_ne_true h

/- ### The results -/

/-- **Kumar–Mohar–Pragada.** `h₃(4) ≥ 71`. -/
theorem le_h_three_four : 71 ≤ h 3 4 := by
  have hmem : 169 ∈ {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ 4) → m ≤ G.edgeSet.ncard → HasFarEdges G 3} :=
    fun n G hdeg hE => hasFarEdges_three G hdeg (by omega)
  unfold h
  refine le_csInf ⟨_, hmem⟩ fun m hm => ?_
  by_contra! hlt
  exact kneser_not_hasFarEdges (hm 35 kneser (fun v => (kneser_ncard_neighborSet v).le)
    (by rw [kneser_ncard_edgeSet]; omega))

/-- The general upper bound `h₃(d) ≤ 2d(1 + d + d²) + 1`. -/
theorem h_three_le (d : ℕ) : h 3 d ≤ 2 * (d * (1 + d + d * d)) + 1 :=
  h_le fun _ G hdeg hE => hasFarEdges_three G hdeg (by omega)

/-- FC `erdos_934.variants.kmp_h_three_four`. -/
theorem kmp_h_three_four : type_of% @_root_.Erdos934.erdos_934.variants.kmp_h_three_four :=
  le_h_three_four

/-- FC `erdos_934.variants.ccjk_conjecture_false`: `d = 4` breaks `h₃(d) ≤ d³ − d² + d + 2`. -/
theorem ccjk_conjecture_false :
    type_of% @_root_.Erdos934.erdos_934.variants.ccjk_conjecture_false := fun H => by
  have h4 := H 4
  have := le_h_three_four
  norm_num at h4
  omega

end ErdosSwarm.Erdos934
