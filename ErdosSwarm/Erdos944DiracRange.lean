import ErdosSwarm.Erdos944Mono
import ErdosSwarm.Erdos944Separated
import ErdosSwarm.Results
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# The lower chromatic cutoff in Erdős problem 944

In a vertex-critical three-chromatic graph, every odd closed walk visits every vertex.
On a shortest odd closed walk based at a vertex, a chord from the base would give a
shorter odd closed walk. The base therefore has at most two neighbours, whereas the
critical-edge bound at budget one requires at least four.
-/

open Erdos944 SimpleGraph

namespace ErdosSwarm.Erdos944

universe u

private theorem not_isErdos944_two_one {V : Type u} (G : SimpleGraph V) :
    ¬ G.IsErdos944 2 1 := by
  classical
  intro h
  have hnc : ¬ G.Colorable 1 :=
    lt_chromaticNumber_iff_not_colorable.mp (by rw [h.1.1]; decide)
  obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp (fun he => hnc (colorable_one_iff.mpr he))
  -- The edge ab survives deletion of every vertex other than its endpoints.
  let _ : Fintype V := Fintype.ofList [a, b] fun v => by
    by_contra hv
    have ha : a ≠ v := by rintro rfl; simp at hv
    have hb : b ≠ v := by rintro rfl; simp at hv
    obtain ⟨c⟩ := colorable_induce_compl_of_isCritical G (m := 1) h.1 v
    exact c.valid (show (G.induce ({v}ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
      (Subsingleton.elim _ _)
  have hbound := mul_mul_succ_le_of_isErdos944 G (m := 1) h (by decide)
  norm_num at hbound

/-- Deleting a vertex missed by an odd closed walk would leave the walk in a bipartite graph. -/
private theorem mem_support_of_critical_odd_walk {V : Type u} {G : SimpleGraph V}
    (h : G.IsCritical 3) {v : V} (p : G.Walk v v) (hp : Odd p.length) (w : V) :
    w ∈ p.support := by
  by_contra hw
  have hsub (x : V) (hx : x ∈ p.support) : x ∈ ({w}ᶜ : Set V) :=
    fun hxw => hw (Set.mem_singleton_iff.mp hxw ▸ hx)
  have he := two_colorable_iff_forall_loop_even.mp
    (colorable_induce_compl_of_isCritical G (m := 2) h w) _ (p.induce {w}ᶜ hsub)
  have hlen := congrArg Walk.length (p.map_induce (s := {w}ᶜ) hsub)
  rw [Walk.length_map] at hlen
  rw [hlen] at he
  exact Nat.not_odd_iff_even.mpr he hp

/-- A neighbour of the base on a shortest odd closed walk occurs only at the first or last step. -/
private theorem neighbor_index_of_shortest_odd_walk {V : Type u} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (hp : Odd p.length)
    (hmin : ∀ q : G.Walk v v, Odd q.length → p.length ≤ q.length)
    {i : ℕ} (hadj : G.Adj v (p.getVert i)) : i = 1 ∨ i = p.length - 1 := by
  have hi₀ : i ≠ 0 := fun h => hadj.ne (by simp [h])
  have hi : i < p.length :=
    lt_of_not_ge fun h => hadj.ne (p.getVert_of_length_le h).symm
  -- The edge closes each part of the walk. Their new lengths sum to the odd number p.length + 2.
  have hleft := hmin ((p.take i).concat hadj.symm)
  have hright := hmin ((p.drop i).cons hadj)
  simp only [Walk.length_concat, Walk.take_length, inf_eq_left.mpr hi.le, Nat.odd_iff] at hleft
  simp only [Walk.length_cons, Walk.drop_length, Nat.odd_iff] at hright
  rw [Nat.odd_iff] at hp
  omega

private theorem not_isErdos944_three_one {V : Type u} (G : SimpleGraph V) :
    ¬ G.IsErdos944 3 1 := by
  classical
  intro h
  have hnc : ¬ G.Colorable 2 :=
    lt_chromaticNumber_iff_not_colorable.mp (by rw [h.1.1]; decide)
  rw [two_colorable_iff_forall_loop_even] at hnc
  push Not at hnc
  obtain ⟨v, q, hq⟩ := hnc
  have hex : ∃ n, ∃ p : G.Walk v v, p.length = n ∧ Odd p.length :=
    ⟨_, q, rfl, Nat.not_even_iff_odd.mp hq⟩
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  have hmin (w : G.Walk v v) (hw : Odd w.length) : p.length ≤ w.length := by
    rw [hlen]
    exact Nat.find_min' hex ⟨w, rfl, hw⟩
  have hvisit := mem_support_of_critical_odd_walk h.1 p hp
  let _ : Fintype V := Fintype.ofList p.support hvisit
  have hsubset : G.neighborFinset v ⊆ {p.getVert 1, p.getVert (p.length - 1)} := by
    intro x hx
    have heq := p.getVert_support_idxOf (hvisit x)
    have hadj : G.Adj v (p.getVert (p.support.idxOf x)) := by
      rw [heq]
      exact (mem_neighborFinset G v x).mp hx
    rw [← heq]
    rcases neighbor_index_of_shortest_odd_walk p hp hmin hadj with hi | hi <;> simp [hi]
  have hupper : G.degree v ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsubset).trans Finset.card_le_two
  have hlower := mul_succ_le_degree_of_isErdos944 G (m := 2) h v
  omega

/-- Chromatic numbers two and three are impossible at every positive critical-edge budget. -/
theorem not_isErdos944_of_two_le_of_le_three {V : Type u} (G : SimpleGraph V) {k r : ℕ}
    (hk : 2 ≤ k) (hk' : k ≤ 3) (hr : 1 ≤ r) : ¬ G.IsErdos944 k r := by
  intro h
  have hone := isErdos944_mono h hr
  rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
  · exact not_isErdos944_two_one G hone
  · exact not_isErdos944_three_one G hone

/-- Among chromatic numbers at least two, Dirac's edge budget one is realized exactly from four on. -/
theorem exists_isErdos944_one_iff_four_le {k : ℕ} (hk : 2 ≤ k) :
    (∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k 1) ↔ 4 ≤ k := by
  constructor
  · rintro ⟨V, G, hG⟩
    by_contra! hlt
    exact not_isErdos944_of_two_le_of_le_three G hk (by omega) le_rfl hG
  · exact Results.erdos_944_variants_dirac_conjecture.{u} k

end ErdosSwarm.Erdos944
