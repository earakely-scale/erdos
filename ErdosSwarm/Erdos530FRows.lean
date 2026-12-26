import ErdosSwarm.Erdos530CycleCross
import ErdosSwarm.Erdos530FNotHPerfect
import ErdosSwarm.Erdos530HPerfect

/-!
# Erdős #530 BOUND P9cx: `F(3, 2m+1)` is not h-perfect, in the shared definition

`F m = Erdos530InducedBm.F m` is `F(3, 2m+1)` and `x m`, `w m` are the point and the weights of
`Erdos530FNotHPerfect`. That module shows `w(S) < w·x` for every stable set `S`; here we check that
`x` satisfies all the rows of `Erdos530HPerfect.InHStab`.

**Lean-checked here:**

* `skeleton_F`: the labelling `lab` with classes `{0,4,5}`, `{1,6,…,2m+5}`, `{2}`, `{3}` is a
  `Skeleton` of `F m` (`m ≥ 1`): the edges inside the classes form a forest, and any two classes
  are joined by at most one edge.
* `not_triangle`: `F m` has no triangle (`m ≥ 1`), so its clique rows are edge rows.
* `inHStab_x`: `x m` satisfies nonnegativity, every clique row and every odd-cycle row (`m ≥ 1`).
* `F_not_hPerfect`: `F m` is not h-perfect (`m ≥ 2`). This closes the paper step of COVER.md §2 for
  `a = 3`, `b = 2m+1`.

**Not covered:** `F(a, b)` for other `a, b`, and minimality (COVER.md §2(iii)), which stays a paper
proof. No bound on Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530FRows

open SimpleGraph Erdos530InducedBm Erdos530FNotHPerfect Erdos530CycleCross Erdos530HPerfect

/-- A graph in which every vertex has at most one neighbour of smaller rank, for an injective rank,
is a forest: the vertex of largest rank on a cycle would have two. -/
theorem isAcyclic_of_rank {V : Type*} {G : SimpleGraph V} (r : V → ℕ) (hr : Function.Injective r)
    (h : ∀ a b c, G.Adj c a → G.Adj c b → r a < r c → r b < r c → a = b) : G.IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨z, hz, hmax⟩ := c.support.toFinset.exists_max_image r ⟨v, by simp⟩
  rw [List.mem_toFinset] at hz
  have hd := hc.rotate hz
  have hlt : ∀ y ∈ (c.rotate z hz).support, G.Adj z y → r y < r z := by
    intro y hy hzy
    refine lt_of_le_of_ne (hmax y ?_) fun e => hzy.ne (hr e).symm
    rw [List.mem_toFinset]
    exact (Walk.mem_support_rotate_iff _ _ hz).1 hy
  have h1 := Walk.adj_snd hd.not_nil
  have h2 := (Walk.adj_penultimate hd.not_nil).symm
  exact hd.snd_ne_penultimate (h _ _ z h1 h2
    (hlt _ (Walk.getVert_mem_support _ _) h1) (hlt _ (Walk.getVert_mem_support _ _) h2))

/-- The classes `{0,4,5}`, `{2}`, `{3}` and `{1,6,…,2m+5}`, on natural indices. -/
def lab (i : ℕ) : ℕ := if i = 0 ∨ i = 4 ∨ i = 5 then 0
  else if i = 2 then 2 else if i = 3 then 3 else 1

/-- The edges inside a class go from a vertex to its predecessor on the class's path. -/
theorem same_class (m i j : ℕ) (h : adjN m i j) (hl : lab i = lab j) (hij : j < i) :
    (i = 4 ∧ j = 0) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 1) ∨ (7 ≤ i ∧ j + 1 = i) := by
  obtain ⟨-, h⟩ := h
  rw [mem_edges_iff, mem_edges_iff] at h
  unfold lab at hl
  split_ifs at hl <;> omega

/-- The edges between classes, as listed in `edges m`: one for each pair of labels. -/
theorem cross_fwd (m i j : ℕ) (hm : 1 ≤ m) (h : (i, j) ∈ edges m) (hl : lab i ≠ lab j) :
    (i = 0 ∧ j = 1 ∧ lab i = 0 ∧ lab j = 1) ∨ (i = 0 ∧ j = 2 ∧ lab i = 0 ∧ lab j = 2) ∨
    (i = 1 ∧ j = 3 ∧ lab i = 1 ∧ lab j = 3) ∨ (i = 2 ∧ j = 3 ∧ lab i = 2 ∧ lab j = 3) ∨
    (i = 5 ∧ j = 3 ∧ lab i = 0 ∧ lab j = 3) ∨
    (i = 2 * m + 5 ∧ j = 2 ∧ lab i = 1 ∧ lab j = 2) := by
  have h1 : ∀ k, 6 ≤ k → lab k = 1 := fun k hk => by unfold lab; split_ifs <;> omega
  rw [mem_edges_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h6, -, rfl⟩ | ⟨rfl, rfl⟩
  · simp [lab]
  · simp [lab]
  · simp [lab]
  · simp [lab]
  · simp [lab] at hl
  · simp [lab] at hl
  · simp [lab]
  · simp [lab] at hl
  · exact absurd ((h1 i h6).trans (h1 (i + 1) (by omega)).symm) hl
  · have := h1 (2 * m + 5) (by omega)
    have : lab 2 = 2 := rfl
    omega

/-- The labelling by the four classes is a skeleton of `F m`. -/
theorem skeleton_F (m : ℕ) (hm : 1 ≤ m) : Skeleton (F m) fun v => lab v.val where
  forest := by
    refine isAcyclic_of_rank Fin.val Fin.val_injective fun a b c ha hb hac hbc => ?_
    have key : ∀ d : Fin (2 * m + 6), ((F m).deleteEdges
        {e | ∃ a b, e = s(a, b) ∧ lab a.val ≠ lab b.val}).Adj c d →
        adjN m c.val d.val ∧ lab c.val = lab d.val := by
      intro d hd
      rw [deleteEdges_adj] at hd
      exact ⟨(F_adj m c d).1 hd.1, by_contra fun hne => hd.2 ⟨c, d, rfl, hne⟩⟩
    have h1 := same_class m _ _ (key a ha).1 (key a ha).2 hac
    have h2 := same_class m _ _ (key b hb).1 (key b hb).2 hbc
    exact Fin.ext (by omega)
  single := by
    intro a b a' b' h h' hne ha hb
    have key : a.val = a'.val ∧ b.val = b'.val := by
      have hne' := ha ▸ hb ▸ hne
      rcases ((F_adj m a b).1 h).2 with e | e <;> rcases ((F_adj m a' b').1 h').2 with e' | e'
      · have h1 := cross_fwd m _ _ hm e hne
        have h2 := cross_fwd m _ _ hm e' hne'
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
      · have h1 := cross_fwd m _ _ hm e hne
        have h2 := cross_fwd m _ _ hm e' hne'.symm
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
      · have h1 := cross_fwd m _ _ hm e hne.symm
        have h2 := cross_fwd m _ _ hm e' hne'
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
      · have h1 := cross_fwd m _ _ hm e hne.symm
        have h2 := cross_fwd m _ _ hm e' hne'.symm
        rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;> omega
    exact ⟨Fin.ext key.1, Fin.ext key.2⟩

/-- An edge between two classes has `x`-sum at most `2/3`. -/
theorem cross_row (m : ℕ) (hm : 1 ≤ m) (u v : Fin (2 * m + 6)) (h : (F m).Adj u v)
    (hne : lab u.val ≠ lab v.val) : x m u + x m v ≤ 2 / 3 := by
  have key : ¬(u.val = 4 ∨ (6 ≤ u.val ∧ u.val % 2 = 0)) ∧
      ¬(v.val = 4 ∨ (6 ≤ v.val ∧ v.val % 2 = 0)) := by
    rcases ((F_adj m u v).1 h).2 with e | e
    · have h1 := cross_fwd m _ _ hm e hne
      omega
    · have h1 := cross_fwd m _ _ hm e hne.symm
      omega
  rw [x, x, xN_eq, xN_eq, if_neg key.1, if_neg key.2]
  norm_num

/-- `F m` has no triangle, on ordered natural indices. -/
theorem not_triangle_lt (m i j k : ℕ) (hm : 1 ≤ m) (hij : i < j) (hjk : j < k)
    (h1 : adjN m i j) (h2 : adjN m i k) (h3 : adjN m j k) : False := by
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  obtain ⟨-, h3⟩ := h3
  rw [mem_edges_iff, mem_edges_iff] at h1 h2 h3
  have a3 : (j = 2 ∧ k = 3) ∨ (j = 1 ∧ k = 3) ∨ (j = 4 ∧ k = 5) ∨ (j = 3 ∧ k = 5) ∨
      (j = 1 ∧ k = 6) ∨ (6 ≤ j ∧ k = j + 1) ∨ (k = 2 * m + 5 ∧ j = 2) := by omega
  clear h3
  rcases a3 with a | a | a | a | a | a | a <;> omega

theorem adjN_symm {m i j : ℕ} (h : adjN m i j) : adjN m j i := ⟨h.1.symm, h.2.symm⟩

/-- `F m` has no triangle. -/
theorem not_triangle (m : ℕ) (hm : 1 ≤ m) (a b c : Fin (2 * m + 6)) (hab : (F m).Adj a b)
    (hac : (F m).Adj a c) (hbc : (F m).Adj b c) : False := by
  rw [F_adj] at hab hac hbc
  rcases lt_or_gt_of_ne hab.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hac.1 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc.1 with h3 | h3
  · exact not_triangle_lt m _ _ _ hm h1 h3 hab hac hbc
  · exact not_triangle_lt m _ _ _ hm h2 h3 hac hab (adjN_symm hbc)
  · omega
  · exact not_triangle_lt m _ _ _ hm h2 h1 (adjN_symm hac) (adjN_symm hbc) hab
  · exact not_triangle_lt m _ _ _ hm h1 h2 (adjN_symm hab) hbc hac
  · omega
  · exact not_triangle_lt m _ _ _ hm h3 h2 hbc (adjN_symm hab) (adjN_symm hac)
  · exact not_triangle_lt m _ _ _ hm h3 h1 (adjN_symm hbc) (adjN_symm hac) (adjN_symm hab)

/-- The point `x` satisfies every row: nonnegativity, the clique rows and the odd-cycle rows. -/
theorem inHStab_x (m : ℕ) (hm : 1 ≤ m) : InHStab (F m) (x m) where
  nonneg := x_nonneg m
  clique := by
    intro K hK
    have hc : K.card ≤ 2 := by
      by_contra hc
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 hc)
      exact not_triangle m hm a b c (hK ha hb hab) (hK ha hc hac) (hK hb hc hbc)
    interval_cases h : K.card
    · simp [Finset.card_eq_zero.1 h]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      rw [Finset.sum_singleton, x, xN_eq]
      split_ifs <;> norm_num
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h
      rw [Finset.sum_pair hab]
      exact edge_row m a b (hK (by simp) (by simp) hab)
  cycle := fun _ c hc _ => cycle_row (skeleton_F m hm) (x m) (edge_row m) (cross_row m hm) c hc

/-- **`F(3, 2m+1)` is not h-perfect**, for every `m ≥ 2`. -/
theorem F_not_hPerfect (m : ℕ) (hm : 2 ≤ m) : ¬ HPerfect (F m) :=
  not_hPerfect_of_cert (inHStab_x m (by omega)) (fun v => (w m v : ℚ)) (not_stab m hm)

end ErdosSwarm.Erdos530FRows
