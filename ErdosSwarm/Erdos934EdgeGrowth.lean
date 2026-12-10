import FormalConjectures.ErdosProblems.«934»

/-!
# An edge-growth bound for Erdős Problem 934

Fix an edge and extend it from either endpoint, excluding the edge just traversed at each
step. In a graph of maximum degree `d`, each extension has at most `d - 1` successors.
The two resulting sets both contain the initial edge. If every edge has an endpoint at
distance less than `t` from an endpoint of the initial edge, this gives at most
`2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j - 1` edges.

We use the distance and edge-count conventions of Formal Conjectures' Erdős Problem 934.
-/

namespace ErdosSwarm.Erdos934

open _root_.Erdos934

variable {n : ℕ} (G : SimpleGraph (Fin n))

open Classical in
/-- Edges reached from the oriented edge `uv` by at most `r` further steps without
immediately reversing direction. This includes the initial edge. -/
private noncomputable def branch : ℕ → Fin n → Fin n → Finset (Sym2 (Fin n))
  | 0, u, v => {s(u, v)}
  | r + 1, u, v =>
    insert s(u, v) (((G.neighborSet v).toFinset.erase u).biUnion fun w => branch r v w)

private theorem mem_branch_succ {r : ℕ} {u v : Fin n} {e : Sym2 (Fin n)} :
    e ∈ branch G (r + 1) u v ↔
      e = s(u, v) ∨ ∃ w, w ≠ u ∧ G.Adj v w ∧ e ∈ branch G r v w := by
  classical
  simp [branch, and_assoc]

private theorem initial_mem_branch (r : ℕ) (u v : Fin n) : s(u, v) ∈ branch G r u v := by
  cases r with
  | zero => simp [branch]
  | succ r => exact (mem_branch_succ G).2 (Or.inl rfl)

private theorem branch_mono (u v : Fin n) : Monotone (fun r => branch G r u v) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r generalizing u v with
  | zero =>
    intro e he
    have : e = s(u, v) := by simpa [branch] using he
    exact (mem_branch_succ G).2 (Or.inl this)
  | succ r ih =>
    intro e he
    apply (mem_branch_succ G).2
    rcases (mem_branch_succ G).1 he with he | ⟨w, hwu, hvw, hw⟩
    · exact Or.inl he
    · exact Or.inr ⟨w, hwu, hvw, ih v w hw⟩

/-- The two orientations of the initial edge allow extensions from both endpoints. -/
private noncomputable def edgeBall (r : ℕ) (u v : Fin n) : Finset (Sym2 (Fin n)) :=
  branch G r u v ∪ branch G r v u

private theorem edgeBall_comm (r : ℕ) (u v : Fin n) :
    edgeBall G r u v = edgeBall G r v u := Finset.union_comm _ _

private theorem edgeBall_mono (u v : Fin n) : Monotone (fun r => edgeBall G r u v) :=
  fun _ _ h => Finset.union_subset_union (branch_mono G u v h) (branch_mono G v u h)

private theorem branch_subset_edgeBall_succ {v w : Fin n} (hvw : G.Adj v w) (u : Fin n)
    (r : ℕ) : branch G r v w ⊆ edgeBall G (r + 1) u v := by
  intro e he
  by_cases hwu : w = u
  · subst w
    exact Finset.mem_union_right _ (branch_mono G v u (Nat.le_succ r) he)
  · exact Finset.mem_union_left _ ((mem_branch_succ G).2 (Or.inr ⟨w, hwu, hvw, he⟩))

/-- Moving the initial edge across one shared vertex costs at most one step. -/
private theorem edgeBall_subset_succ {v w : Fin n} (hvw : G.Adj v w) (u : Fin n)
    (r : ℕ) : edgeBall G r v w ⊆ edgeBall G (r + 1) u v := by
  intro e he
  rcases Finset.mem_union.1 he with he | he
  · exact branch_subset_edgeBall_succ G hvw u r he
  have hroot : s(w, v) ∈ edgeBall G (r + 1) u v := by
    rw [Sym2.eq_swap]
    exact branch_subset_edgeBall_succ G hvw u r (initial_mem_branch G r v w)
  cases r with
  | zero =>
    have : e = s(w, v) := by simpa [branch] using he
    exact this ▸ hroot
  | succ k =>
    rcases (mem_branch_succ G).1 he with h | ⟨z, _, hvz, hz⟩
    · exact h ▸ hroot
    · exact branch_subset_edgeBall_succ G hvz u (k + 1) (branch_mono G v z (Nat.le_succ k) hz)

private theorem mem_edgeBall_of_walk {v w x : Fin n} (p : G.Walk v w) (hwx : G.Adj w x)
    (u : Fin n) : s(w, x) ∈ edgeBall G (p.length + 1) u v := by
  induction p generalizing u with
  | nil => exact branch_subset_edgeBall_succ G hwx u 0 (initial_mem_branch G 0 _ _)
  | @cons a b c hab p ih => exact edgeBall_subset_succ G hab u (p.length + 1) (ih hwx a)

private theorem mem_edgeBall_of_edist_lt {t : ℕ} {v w x : Fin n} (h : G.edist v w < t)
    (hwx : G.Adj w x) (u : Fin n) : s(w, x) ∈ edgeBall G t u v := by
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (ne_top_of_lt h)
  have hlen : p.length < t := by exact_mod_cast hp.trans_lt h
  exact edgeBall_mono G u v hlen (mem_edgeBall_of_walk G p hwx u)

private theorem card_branch_le {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (r : ℕ) {u v : Fin n} (huv : G.Adj u v) :
    (branch G r u v).card ≤ ∑ j ∈ Finset.range (r + 1), (d - 1) ^ j := by
  classical
  induction r generalizing u v with
  | zero => simp [branch]
  | succ r ih =>
    let S := (G.neighborSet v).toFinset.erase u
    have hS : S.card ≤ d - 1 := by
      have hu : u ∈ (G.neighborSet v).toFinset := by simpa using huv.symm
      rw [show S.card = (G.neighborSet v).toFinset.card - 1 from Finset.card_erase_of_mem hu,
        ← Set.ncard_eq_toFinset_card']
      exact Nat.sub_le_sub_right (hdeg v) 1
    let M := ∑ j ∈ Finset.range (r + 1), (d - 1) ^ j
    have hsum : ∑ w ∈ S, (branch G r v w).card ≤ S.card * M := by
      apply Finset.sum_le_card_nsmul _ _ M
      intro w hw
      exact ih (by simpa using (Finset.mem_erase.1 hw).2)
    calc
      (branch G (r + 1) u v).card ≤ (S.biUnion fun w => branch G r v w).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ S.card * M + 1 := Nat.add_le_add_right (Finset.card_biUnion_le.trans hsum) 1
      _ ≤ (d - 1) * M + 1 := by gcongr
      _ = ∑ j ∈ Finset.range (r + 1 + 1), (d - 1) ^ j := by
        rw [geom_sum_succ]

private theorem card_edgeBall_lt {d : ℕ} (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d)
    (t : ℕ) {u v : Fin n} (huv : G.Adj u v) :
    (edgeBall G t u v).card < 2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j := by
  have hleft := card_branch_le G hdeg t huv
  have hright := card_branch_le G hdeg t huv.symm
  have hboth : s(u, v) ∈ branch G t u v ∩ branch G t v u :=
    Finset.mem_inter.2 ⟨initial_mem_branch G t u v, Sym2.eq_swap ▸ initial_mem_branch G t v u⟩
  have hinter := Finset.card_pos.2 ⟨_, hboth⟩
  have hcard := Finset.card_union_add_card_inter (branch G t u v) (branch G t v u)
  unfold edgeBall
  omega

/-- If every pair of edges has a pair of endpoints at distance less than `t`, the
number of edges is strictly below twice the geometric sum for branching factor `d - 1`. -/
theorem ncard_edgeSet_lt_two_mul_geom_sum {t d : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ d) (hfar : ¬ HasFarEdges G t) :
    G.edgeSet.ncard < 2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j := by
  classical
  by_cases hempty : G.edgeSet = ∅
  · rw [hempty, Set.ncard_empty, geom_sum_succ]
    omega
  obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.2 hempty
  induction e using Sym2.ind with
  | h u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  have hsub : G.edgeSet ⊆ (edgeBall G t u v : Set (Sym2 (Fin n))) := by
    intro f hf
    induction f using Sym2.ind with
    | h w x =>
    rw [SimpleGraph.mem_edgeSet] at hf
    have hclose : ∃ a ∈ ({u, v} : Set (Fin n)), ∃ b ∈ ({w, x} : Set (Fin n)),
        G.edist a b < t := by
      by_contra! h
      exact hfar ⟨u, v, w, x, he, hf, h⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hclose
    have hmem (z : Fin n) (hbz : G.Adj b z) : s(b, z) ∈ edgeBall G t u v := by
      rcases Set.mem_insert_iff.1 ha with rfl | ha
      · rw [edgeBall_comm]
        exact mem_edgeBall_of_edist_lt G hab hbz v
      · rw [Set.mem_singleton_iff] at ha
        subst a
        exact mem_edgeBall_of_edist_lt G hab hbz u
    rcases Set.mem_insert_iff.1 hb with rfl | hb
    · exact hmem x hf
    · rw [Set.mem_singleton_iff] at hb
      subst b
      rw [Sym2.eq_swap]
      exact hmem w hf.symm
  exact (Set.ncard_le_ncard hsub).trans_lt (by
    rw [Set.ncard_coe_finset]
    exact card_edgeBall_lt G hdeg t he)

/-- The edge-growth bound for the far-edge threshold in Erdős Problem 934. -/
theorem h_le_two_mul_geom_sum (t d : ℕ) (_ht : 1 ≤ t) :
    h t d ≤ 2 * ∑ j ∈ Finset.range (t + 1), (d - 1) ^ j := by
  apply h_le
  intro n G hdeg hcard
  by_contra hfar
  exact (ncard_edgeSet_lt_two_mul_geom_sum G hdeg hfar).not_ge hcard

end ErdosSwarm.Erdos934
