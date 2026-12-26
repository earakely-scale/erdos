import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith

/-!
# Erdős #530 BOUND P9co: a cycle crosses a forest skeleton at least three times

Label the vertices of a simple graph `G` by `f`. `Skeleton G f` says that the edges inside the
label classes form a forest and that any two classes are joined by at most one edge.

Lean-checked here, for every simple graph `G` (no finiteness) and every such `f`:

* `three_le_crossings`: every cycle has at least 3 darts whose ends have different labels.
* `cycle_row`: if `x u + x v ≤ 1` on every edge, and `≤ 2/3` on every edge between two classes,
  then the sum of `x` over the vertices of any cycle is at most `(length - 1) / 2`.
* An example: the triangle with the identity labelling is a skeleton.

**[paper proof]** (EP3C.md §2 in `experiments/erdos530/upper-terminal-hperfect/`, not formalized
here): in an odd-face subdivision of `K₄` the light edges cut the graph into four trees, with one
light edge between any two of them, so that labelling each vertex by its tree gives a skeleton.
Applying this module to those subdivisions is still a paper step. The bounds on Sidon subsets are
unchanged.
-/

namespace ErdosSwarm.Erdos530CycleCross

open SimpleGraph

variable {V W : Type*} [DecidableEq W] {G : SimpleGraph V}

/-- The number of darts of `c` whose ends have different labels. -/
def crossings (f : V → W) {u v : V} (c : G.Walk u v) : ℕ :=
  c.darts.countP fun d => f d.fst ≠ f d.snd

/-- The edges inside the label classes form a forest, and any two classes are joined by at most
one edge. -/
structure Skeleton (G : SimpleGraph V) (f : V → W) : Prop where
  forest : (G.deleteEdges {e | ∃ a b, e = s(a, b) ∧ f a ≠ f b}).IsAcyclic
  single : ∀ a b a' b', G.Adj a b → G.Adj a' b' → f a ≠ f b → f a = f a' → f b = f b' →
    a = a' ∧ b = b'

lemma crossings_cons (f : V → W) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    crossings f (Walk.cons h p) = crossings f p + if f u ≠ f v then 1 else 0 := by
  simp [crossings, List.countP_cons]

/-- A walk without crossings stays in one class. -/
lemma label_eq_of_crossings_eq_zero (f : V → W) {u v : V} (p : G.Walk u v)
    (h : crossings f p = 0) : f u = f v := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [crossings_cons] at h
    split_ifs at h with hne
    exact (not_not.mp hne).trans (ih (by omega))

/-- A walk with exactly one crossing uses an edge from the class of its start to the class of its
end, and these classes differ. -/
lemma exists_edge_of_crossings_eq_one (f : V → W) {u v : V} (p : G.Walk u v)
    (h : crossings f p = 1) :
    ∃ a b, G.Adj a b ∧ s(a, b) ∈ p.edges ∧ f a ≠ f b ∧ f a = f u ∧ f b = f v := by
  induction p with
  | nil => simp [crossings] at h
  | @cons u w v e p ih =>
    rw [crossings_cons] at h
    split_ifs at h with hne
    · exact ⟨u, w, e, by simp, hne, rfl, label_eq_of_crossings_eq_zero f p (by omega)⟩
    · obtain ⟨a, b, hab, hmem, h1, h2, h3⟩ := ih (by omega)
      exact ⟨a, b, hab, by simp [hmem], h1, h2.trans (not_not.mp hne).symm, h3⟩

/-- A trail that starts and ends in the same class does not have exactly two crossings. -/
lemma crossings_ne_two {f : V → W} (h : Skeleton G f) {u v : V} (p : G.Walk u v)
    (hp : p.IsTrail) (huv : f u = f v) : crossings f p ≠ 2 := by
  induction p with
  | nil => simp [crossings]
  | @cons u w v e p ih =>
    intro hc
    rw [Walk.isTrail_cons] at hp
    rw [crossings_cons] at hc
    split_ifs at hc with hne
    · obtain ⟨a, b, hab, hmem, -, h2, h3⟩ := exists_edge_of_crossings_eq_one f p (by omega)
      obtain ⟨rfl, rfl⟩ := h.single u w b a e hab.symm hne (huv.trans h3.symm) h2.symm
      exact hp.2 (Sym2.eq_swap ▸ hmem)
    · exact ih hp.1 ((not_not.mp hne).symm.trans huv) (by omega)

/-- Every cycle crosses between the classes of a skeleton at least three times. -/
theorem three_le_crossings {f : V → W} (h : Skeleton G f) {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) : 3 ≤ crossings f c := by
  have h0 : crossings f c ≠ 0 := by
    intro h0
    refine h.forest (c.transfer _ ?_) (hc.transfer _)
    intro e he
    refine (edgeSet_deleteEdges _).symm ▸ ⟨c.edges_subset_edgeSet he, ?_⟩
    rintro ⟨a, b, rfl, hab⟩
    obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
    have hz := List.countP_eq_zero.mp h0 d hd
    simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hz
    rcases (dart_edge_eq_mk'_iff' (d := d)).mp hde with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1 ▸ h2 ▸ hz)
    · exact hab (h1 ▸ h2 ▸ hz.symm)
  have h1 : crossings f c ≠ 1 := by
    intro h1
    obtain ⟨a, b, -, -, hne, ha, hb⟩ := exists_edge_of_crossings_eq_one f c h1
    exact hne (ha.trans hb.symm)
  have h2 := crossings_ne_two h c hc.isTrail rfl
  omega

/-- The edge bounds summed along a walk; each inner vertex counts twice. -/
lemma two_mul_sum_le (f : V → W) (x : V → ℚ)
    (h1 : ∀ u v, G.Adj u v → x u + x v ≤ 1)
    (h2 : ∀ u v, G.Adj u v → f u ≠ f v → x u + x v ≤ 2 / 3) {u v : V} (p : G.Walk u v) :
    2 * (p.support.tail.map x).sum + x u - x v ≤ (p.length : ℚ) - (crossings f p : ℚ) / 3 := by
  induction p with
  | nil => simp [crossings]
  | @cons u w v e p ih =>
    rw [crossings_cons, Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support, List.map_cons,
      List.sum_cons, Walk.length_cons]
    split_ifs with hne
    · have := h2 u w e hne
      push_cast
      linarith
    · have := h1 u w e
      push_cast
      linarith

/-- The odd-cycle row: under the edge bounds `1`, and `2 / 3` between classes, the sum of `x` over
the vertices of a cycle is at most `(length - 1) / 2`. -/
theorem cycle_row {f : V → W} (h : Skeleton G f) (x : V → ℚ)
    (h1 : ∀ u v, G.Adj u v → x u + x v ≤ 1)
    (h2 : ∀ u v, G.Adj u v → f u ≠ f v → x u + x v ≤ 2 / 3)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    (c.support.tail.map x).sum ≤ ((c.length : ℚ) - 1) / 2 := by
  have h3 : (3 : ℚ) ≤ crossings f c := by exact_mod_cast three_le_crossings h c hc
  linarith [two_mul_sum_le f x h1 h2 c]

/-- The triangle, with every vertex its own class, is a skeleton. -/
example : Skeleton (⊤ : SimpleGraph (Fin 3)) id where
  forest := by
    have : (⊤ : SimpleGraph (Fin 3)).deleteEdges
        {e | ∃ a b, e = s(a, b) ∧ id a ≠ id b} = ⊥ := by
      ext a b
      simp only [deleteEdges_adj, top_adj, bot_adj, iff_false, not_and, not_not]
      exact fun h => ⟨a, b, rfl, h⟩
    rw [this]; exact isAcyclic_bot
  single := by simp_all

end ErdosSwarm.Erdos530CycleCross
