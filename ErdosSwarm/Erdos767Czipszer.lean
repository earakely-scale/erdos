import FormalConjectures.ErdosProblems.«767»

/-!
# Erdős #767: Czipszer's bound `g k n ≤ (k + 1) n`

FC `erdos_767.variants.czipszer` says that a graph on `n` vertices with no cycle having `k`
chords at one cycle vertex has at most `(k + 1) n` edges.

Proof (longest-path degeneracy). Let `s` be a nonempty finite vertex set and let `p` be a longest
path with all vertices in `s`, starting at `u`. Every neighbour of `u` in `s` lies on `p`, since
otherwise `p` extends. If `u` had at least `k + 2` neighbours in `s`, let `y` be the one farthest
along `p`. The path `p` up to `y`, closed by the edge `yu`, is a cycle. Every other neighbour `z`
of `u` except the second vertex of `p` gives a chord `uz`, and there are at least `k` of them.
So some vertex of `s` has at most `k + 1` neighbours in `s`. Deleting it and inducting on `#s`
bounds the number of edges inside `s` by `(k + 1) #s`.
-/

namespace ErdosSwarm.Erdos767

open Finset SimpleGraph
open _root_.Erdos767

variable {V : Type*} {G : SimpleGraph V}

/-- In a path starting at `u`, the only edge through `u` is the first one. -/
lemma eq_getVert_one_of_mem_edges {u v z : V} {q : G.Walk u v} (hq : q.IsPath)
    (h : s(u, z) ∈ q.edges) : z = q.getVert 1 := by
  cases q with
  | nil => simp at h
  | cons ha q' =>
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with h | h
    · rw [Walk.getVert_cons_succ, Walk.getVert_zero]
      exact (Sym2.congr_right.mp h)
    · exact absurd (q'.fst_mem_support_of_mem_edges h) hq.2

/-- Some vertex of a nonempty finite set `s` has at most `k + 1` neighbours in `s`, unless `G`
has a cycle with `k` chords at one cycle vertex. -/
theorem exists_card_neighbors_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ)
    (hG : ¬ HasCycleWithIncidentChords G k) {s : Finset V} (hs : s.Nonempty) :
    ∃ u ∈ s, #{z ∈ s | G.Adj u z} ≤ k + 1 := by
  classical
  -- `P m`: there is a path of length `m` with all vertices in `s`.
  let P : ℕ → Prop := fun m => ∃ (a b : V) (p : G.Walk a b), p.IsPath ∧
    (∀ x ∈ p.support, x ∈ s) ∧ p.length = m
  obtain ⟨a0, ha0⟩ := hs
  have hP0 : P 0 := ⟨a0, a0, Walk.nil, Walk.IsPath.nil, by simpa using ha0, rfl⟩
  set m := Nat.findGreatest P (Fintype.card V) with hm
  have hPm : P m := Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ m', P m' → m' ≤ m := by
    intro m' hm'
    by_contra! hlt
    obtain ⟨a, b, p, hp, hps, rfl⟩ := hm'
    have hle : p.length ≤ Fintype.card V := hp.length_lt.le
    exact Nat.findGreatest_is_greatest hlt hle ⟨a, b, p, hp, hps, rfl⟩
  obtain ⟨u, w, p, hp, hps, hpl⟩ := hPm
  refine ⟨u, hps u p.start_mem_support, ?_⟩
  by_contra! hdeg
  set N : Finset V := {z ∈ s | G.Adj u z} with hN
  -- every neighbour of `u` in `s` lies on `p`
  have hNp : ∀ z ∈ N, z ∈ p.support := by
    intro z hz
    rw [hN, mem_filter] at hz
    by_contra hzp
    have hpath : (Walk.cons hz.2.symm p).IsPath := Walk.IsPath.cons hp hzp
    have hlen := hmax _ ⟨z, w, _, hpath, by
      intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hz.1
      · exact hps x hx, rfl⟩
    rw [Walk.length_cons] at hlen
    omega
  -- indices of neighbours along `p`
  set I : Finset ℕ := {i ∈ range (p.length + 1) | G.Adj u (p.getVert i)} with hI
  have hNI : N ⊆ I.image p.getVert := by
    intro z hz
    obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (hNp z hz)
    rw [mem_image]
    refine ⟨j, ?_, hj⟩
    rw [hI, mem_filter, mem_range]
    rw [hN, mem_filter] at hz
    exact ⟨by omega, hj ▸ hz.2⟩
  have hIcard : k + 2 ≤ #I := by
    calc k + 2 ≤ #N := hdeg
      _ ≤ #(I.image p.getVert) := card_le_card hNI
      _ ≤ #I := card_image_le
  have hIne : I.Nonempty := by
    rw [← card_pos]; omega
  set i := I.max' hIne with hi
  have hiI : i ∈ I := I.max'_mem hIne
  have hiI' := hiI
  rw [hI, mem_filter, mem_range] at hiI'
  -- `i ≥ 2`
  have hi2 : 2 ≤ i := by
    obtain ⟨j, hj, hj1⟩ := I.exists_mem_ne (by omega) 1
    have hj' := hj
    rw [hI, mem_filter] at hj'
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [Walk.getVert_zero] at hj'
      exact G.loopless.irrefl u hj'.2
    have := I.le_max' j hj
    omega
  set y := p.getVert i with hy
  have hyu : G.Adj u y := hiI'.2
  set q := p.take i with hq
  have hqp : q.IsPath := hp.take i
  have hq1 : q.getVert 1 = p.getVert 1 := by
    rw [hq, Walk.take_getVert]
    congr 1
    omega
  have hy1 : y ≠ p.getVert 1 := by
    intro h
    have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) h
    omega
  -- the cycle
  have hyq : s(u, y) ∉ q.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]
    intro h
    exact hy1 ((eq_getVert_one_of_mem_edges hqp h).trans hq1)
  let c : G.Walk u u := Walk.cons hyu q.reverse
  have hc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨hqp.reverse, hyq⟩
  -- the chords
  set N' : Finset V := (N.erase y).erase (p.getVert 1) with hN'
  have hN'card : k ≤ #N' := by
    have h1 := pred_card_le_card_erase (s := N.erase y) (a := p.getVert 1)
    have h2 := pred_card_le_card_erase (s := N) (a := y)
    have h3 : k + 2 ≤ #N := hdeg
    rw [hN']
    omega
  obtain ⟨t, htN', htk⟩ := exists_subset_card_eq hN'card
  have hchord : ∀ z ∈ N', c.IsChord s(u, z) := by
    intro z hz
    rw [hN', mem_erase, mem_erase] at hz
    obtain ⟨hz1, hzy, hzN⟩ := hz
    have hzN' := hzN
    rw [hN, mem_filter] at hzN'
    rw [Walk.isChord_sym2Mk]
    refine ⟨hzN'.2, ?_, c.start_mem_support, ?_⟩
    · intro h
      rw [Walk.edges_cons, List.mem_cons] at h
      rcases h with h | h
      · exact hzy (Sym2.congr_right.mp h)
      · rw [Walk.edges_reverse, List.mem_reverse] at h
        exact hz1 ((eq_getVert_one_of_mem_edges hqp h).trans hq1)
    · -- `z` lies on `q`
      obtain ⟨j, hj, hjl⟩ := Walk.mem_support_iff_exists_getVert.mp (hNp z hzN)
      have hjI : j ∈ I := by
        rw [hI, mem_filter, mem_range]
        exact ⟨by omega, hj ▸ hzN'.2⟩
      have hji : j ≤ i := I.le_max' j hjI
      have : q.getVert j = z := by
        rw [hq, Walk.take_getVert, ← hj]
        congr 1
        omega
      rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
      exact Or.inr (this ▸ q.getVert_mem_support j)
  apply hG
  refine ⟨u, c, hc, fun j => (t.equivFin.symm (Fin.cast htk.symm j) : V), ?_, fun j => ?_⟩
  · intro j₁ j₂ h
    exact Fin.cast_injective _ (t.equivFin.symm.injective (Subtype.ext h))
  · exact hchord _ (htN' (t.equivFin.symm (Fin.cast htk.symm j)).2)

/-- The edges of `G` with both ends in `s`. -/
def edgesIn [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (s : Finset V) :
    Finset (Sym2 V) :=
  {e ∈ G.edgeFinset | ∀ x ∈ e, x ∈ s}

/-- At most `(k + 1) #s` edges lie inside `s`. -/
theorem card_edgesIn_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (k : ℕ)
    (hG : ¬ HasCycleWithIncidentChords G k) (s : Finset V) :
    #(edgesIn (G := G) s) ≤ (k + 1) * #s := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : edgesIn (G := G) (∅ : Finset V) = ∅ := by
        rw [edgesIn, filter_eq_empty_iff]
        intro e _ h
        induction e using Sym2.ind with
        | _ a b => exact absurd (h a (Sym2.mem_mk_left a b)) (notMem_empty a)
      rw [this, card_empty]
      exact Nat.zero_le _
    obtain ⟨u, hu, hdeg⟩ := exists_card_neighbors_le k hG hs
    have hsub : edgesIn (G := G) s ⊆
        edgesIn (G := G) (s.erase u) ∪ ({z ∈ s | G.Adj u z}).image (fun z => s(u, z)) := by
      intro e he
      rw [edgesIn, mem_filter] at he
      obtain ⟨he, hes⟩ := he
      rw [mem_union]
      by_cases heu : u ∈ e
      · right
        obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp heu
        rw [mem_image]
        refine ⟨z, ?_, rfl⟩
        rw [mem_filter]
        exact ⟨hes z (Sym2.mem_mk_right u z), by simpa using he⟩
      · left
        rw [edgesIn, mem_filter]
        refine ⟨he, fun x hx => ?_⟩
        rw [mem_erase]
        exact ⟨fun h => heu (h ▸ hx), hes x hx⟩
    have hlt : #(s.erase u) < n := by
      rw [card_erase_of_mem hu]
      have := hs.card_pos
      omega
    have h1 := ih _ hlt (s.erase u) rfl
    have h2 := card_image_le (s := {z ∈ s | G.Adj u z}) (f := fun z => s(u, z))
    have h3 := card_union_le (edgesIn (G := G) (s.erase u))
      (({z ∈ s | G.Adj u z}).image (fun z => s(u, z)))
    have h4 := card_le_card hsub
    rw [card_erase_of_mem hu] at h1
    have hpos : 1 ≤ n := by rw [← hn]; exact hs.card_pos
    calc #(edgesIn (G := G) s) ≤ (k + 1) * (#s - 1) + (k + 1) := by omega
      _ = (k + 1) * n := by
        rw [hn]
        obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hpos
        simp [Nat.mul_add]

/-- A graph with no cycle having `k` chords at one cycle vertex has at most `(k + 1) |V|`
edges. -/
theorem card_edgeFinset_le [Fintype V] [DecidableRel G.Adj] (k : ℕ)
    (hG : ¬ HasCycleWithIncidentChords G k) :
    #G.edgeFinset ≤ (k + 1) * Fintype.card V := by
  classical
  have h := card_edgesIn_le k hG (univ : Finset V)
  have : edgesIn (G := G) (univ : Finset V) = G.edgeFinset := by
    rw [edgesIn]
    exact filter_true_of_mem fun e _ x _ => mem_univ x
  rw [this, card_univ] at h
  convert h using 2

/-- Czipszer: `g k n ≤ (k + 1) n`. -/
theorem czipszer (k n : ℕ) : g k n ≤ (k + 1) * n := by
  classical
  apply csSup_le'
  rintro m ⟨G, hG, rfl⟩
  have := card_edgeFinset_le k hG
  rw [Fintype.card_fin] at this
  convert this

end ErdosSwarm.Erdos767
