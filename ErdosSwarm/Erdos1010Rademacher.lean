import FormalConjectures.ErdosProblems.«1010»

/-!
# Erdős Problem 1010: Rademacher's theorem

We prove `Erdos1010.erdos_1010.variants.rademacher`: a graph on `n` vertices with
`⌊n²/4⌋ + 1` edges has at least `⌊n/2⌋` triangles.

Everything is proved inside a vertex set `s` of one graph: `dg s x` is the degree of `x` in `s`,
`E s` is twice the number of edges in `s`, and `tri s` is the set of triangles in `s`.

* `E_erase2`: deleting the ends of an edge `xy` removes `dg s x + dg s y - 1` edges.
* `mantel`: if `s` has no triangle, `E s ≤ 2⌊|s|²/4⌋`. A triangle-free edge `xy` has
  `dg s x + dg s y ≤ |s|`; delete its ends and use `⌊(n-2)²/4⌋ + n = ⌊n²/4⌋ + 1`.
* `count3`: for a triangle `xyz` in `s`, `dg s x + dg s y + dg s z ≤ #tri s + 2 + |s|`. Count
  the triangles `xyw`, `xzw` (`w ≠ y`) and `yzw` (`w ≠ x`), and use, for each `w ∈ s`, that `w`
  is adjacent to at most one more of `x, y, z` than the number of pairs of them it is adjacent to.
* `rademacher`: induction on `|s|`. By `mantel` there is a triangle `xyz`. If one of its edges
  `ab` has `dg s a + dg s b ≤ |s|`, delete `a, b`: the rest still has `⌊(n-2)²/4⌋ + 1` edges, so it
  has `⌊n/2⌋ - 1` triangles, and `xyz` is one more. Otherwise the three degree sums give
  `2(dg s x + dg s y + dg s z) ≥ 3|s| + 3`, and `count3` gives `⌊n/2⌋` triangles.
-/

namespace ErdosSwarm.Erdos1010

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree of `x` inside `s`. -/
def dg (s : Finset V) (x : V) : ℕ := #(s.filter (G.Adj x))

/-- Twice the number of edges inside `s`. -/
def E (s : Finset V) : ℕ := ∑ u ∈ s, dg G s u

/-- Triangles inside `s`. -/
def tri (s : Finset V) : Finset (Finset V) := s.powerset.filter (G.IsNClique 3)

theorem mem_tri {s t : Finset V} : t ∈ tri G s ↔ t ⊆ s ∧ G.IsNClique 3 t := by
  simp [tri]

theorem tri_mono {s s' : Finset V} (h : s ⊆ s') : tri G s ⊆ tri G s' := by
  intro t ht
  rw [mem_tri] at ht ⊢
  exact ⟨ht.1.trans h, ht.2⟩

theorem dg_erase (s : Finset V) (x u : V) :
    dg G s u = dg G (s.erase x) u + if x ∈ s ∧ G.Adj u x then 1 else 0 := by
  unfold dg
  rw [filter_erase]
  by_cases h : x ∈ s ∧ G.Adj u x
  · have hm : x ∈ s.filter (G.Adj u) := mem_filter.2 h
    rw [if_pos h, card_erase_add_one hm]
  · have hm : x ∉ s.filter (G.Adj u) := by simpa using h
    rw [if_neg h, erase_eq_of_notMem hm, add_zero]

theorem E_erase (s : Finset V) (x : V) (hx : x ∈ s) :
    E G s = E G (s.erase x) + 2 * dg G s x := by
  unfold E
  rw [← add_sum_erase s _ hx]
  have h1 : ∑ u ∈ s.erase x, dg G s u =
      ∑ u ∈ s.erase x, (dg G (s.erase x) u + if G.Adj u x then 1 else 0) := by
    refine sum_congr rfl fun u _ => ?_
    rw [dg_erase G s x u]
    simp [hx]
  have h2 : ∑ u ∈ s.erase x, (if G.Adj u x then 1 else 0) = dg G s x := by
    rw [← card_filter, dg, filter_erase, erase_eq_of_notMem (by simp)]
    congr 1
    exact filter_congr fun u _ => G.adj_comm u x
  rw [h1, sum_add_distrib, h2]
  ring

theorem E_erase2 (s : Finset V) (x y : V) (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y) :
    E G s + 2 = E G ((s.erase x).erase y) + 2 * (dg G s x + dg G s y) := by
  have hy' : y ∈ s.erase x := mem_erase.2 ⟨hxy.ne.symm, hy⟩
  have e1 := E_erase G s x hx
  have e2 := E_erase G (s.erase x) y hy'
  have e3 := dg_erase G s x y
  rw [if_pos ⟨hx, hxy.symm⟩] at e3
  omega

theorem sq_div_four (n : ℕ) (hn : 2 ≤ n) : (n - 2) ^ 2 / 4 + n = n ^ 2 / 4 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have : (m + 2) ^ 2 = m ^ 2 + 4 * (m + 1) := by ring
  rw [this, Nat.add_mul_div_left _ _ (by norm_num), Nat.add_sub_cancel]
  ring

theorem card_erase2 (s : Finset V) (x y : V) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    #((s.erase x).erase y) + 2 = #s := by
  have hy' : y ∈ s.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  have := card_erase_add_one hy'
  have := card_erase_add_one hx
  omega

/-- **Mantel**, inside `s`. -/
theorem mantel (s : Finset V) (h : tri G s = ∅) : E G s ≤ 2 * (#s ^ 2 / 4) := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  by_cases hE : ∃ x ∈ s, ∃ y ∈ s, G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hE
    have hc := card_erase2 s x y hx hy hxy.ne
    have hsub : (s.erase x).erase y ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
    have h' : tri G ((s.erase x).erase y) = ∅ :=
      subset_empty.1 (h ▸ tri_mono G hsub)
    have ih' := ih _ (by omega) _ h' rfl
    have hdisj : Disjoint (s.filter (G.Adj x)) (s.filter (G.Adj y)) := by
      rw [disjoint_left]
      intro w hw hw'
      rw [mem_filter] at hw hw'
      have : ({x, y, w} : Finset V) ∈ tri G s := by
        rw [mem_tri]
        refine ⟨?_, ?_⟩
        · simp only [insert_subset_iff, singleton_subset_iff]
          exact ⟨hx, hy, hw.1⟩
        · rw [SimpleGraph.is3Clique_triple_iff]
          exact ⟨hxy, hw.2, hw'.2⟩
      rw [h] at this
      simp at this
    have hd : dg G s x + dg G s y ≤ n := by
      unfold dg
      rw [← card_union_of_disjoint hdisj, ← hn]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have e := E_erase2 G s x y hx hy hxy
    have hsq := sq_div_four n (by omega)
    have : #((s.erase x).erase y) = n - 2 := by omega
    rw [this] at ih'
    omega
  · push Not at hE
    have : E G s = 0 := by
      unfold E
      refine sum_eq_zero fun u hu => ?_
      unfold dg
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun v hv => hE u hu v hv
    omega

/-- The triangles through the edges of one triangle `{x, y, z}` in `s`. -/
theorem count3 (s : Finset V) (x y z : V) (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    dg G s x + dg G s y + dg G s z ≤ #(tri G s) + 2 + #s := by
  set A := (s.filter (fun w => G.Adj x w ∧ G.Adj y w)).image (fun w => ({x, y, w} : Finset V))
  set B := ((s.filter (fun w => G.Adj x w ∧ G.Adj z w)).erase y).image
    (fun w => ({x, z, w} : Finset V))
  set C := ((s.filter (fun w => G.Adj y w ∧ G.Adj z w)).erase x).image
    (fun w => ({y, z, w} : Finset V))
  have inj : ∀ a b : V, Set.InjOn (fun w => ({a, b, w} : Finset V))
      {w | w ≠ a ∧ w ≠ b} := by
    intro a b w hw w' hw' heq
    dsimp only at heq
    have : w ∈ ({a, b, w'} : Finset V) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact absurd h hw.1
    · exact absurd h hw.2
    · exact h
  have hA : #A = #(s.filter (fun w => G.Adj x w ∧ G.Adj y w)) := by
    refine card_image_of_injOn fun w hw w' hw' heq => inj x y ?_ ?_ heq
    · simp only [mem_coe, mem_filter] at hw
      exact ⟨hw.2.1.ne.symm, hw.2.2.ne.symm⟩
    · simp only [mem_coe, mem_filter] at hw'
      exact ⟨hw'.2.1.ne.symm, hw'.2.2.ne.symm⟩
  have hB : #B + 1 = #(s.filter (fun w => G.Adj x w ∧ G.Adj z w)) := by
    rw [card_image_of_injOn, card_erase_add_one]
    · simp [hy, hxy, hyz.symm]
    · intro w hw w' hw' heq
      simp only [mem_coe, mem_erase, mem_filter] at hw hw'
      exact inj x z ⟨hw.2.2.1.ne.symm, hw.2.2.2.ne.symm⟩ ⟨hw'.2.2.1.ne.symm, hw'.2.2.2.ne.symm⟩ heq
  have hC : #C + 1 = #(s.filter (fun w => G.Adj y w ∧ G.Adj z w)) := by
    rw [card_image_of_injOn, card_erase_add_one]
    · simp [hx, hxy.symm, hxz.symm]
    · intro w hw w' hw' heq
      simp only [mem_coe, mem_erase, mem_filter] at hw hw'
      exact inj y z ⟨hw.2.2.1.ne.symm, hw.2.2.2.ne.symm⟩ ⟨hw'.2.2.1.ne.symm, hw'.2.2.2.ne.symm⟩ heq
  have hsubA : A ⊆ tri G s := by
    intro t ht
    simp only [A, mem_image, mem_filter] at ht
    obtain ⟨w, ⟨hw, h1, h2⟩, rfl⟩ := ht
    rw [mem_tri]
    refine ⟨?_, (SimpleGraph.is3Clique_triple_iff).2 ⟨hxy, h1, h2⟩⟩
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hsubB : B ⊆ tri G s := by
    intro t ht
    simp only [B, mem_image, mem_erase, mem_filter] at ht
    obtain ⟨w, ⟨-, hw, h1, h2⟩, rfl⟩ := ht
    rw [mem_tri]
    refine ⟨?_, (SimpleGraph.is3Clique_triple_iff).2 ⟨hxz, h1, h2⟩⟩
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hsubC : C ⊆ tri G s := by
    intro t ht
    simp only [C, mem_image, mem_erase, mem_filter] at ht
    obtain ⟨w, ⟨-, hw, h1, h2⟩, rfl⟩ := ht
    rw [mem_tri]
    refine ⟨?_, (SimpleGraph.is3Clique_triple_iff).2 ⟨hyz, h1, h2⟩⟩
    intro v hv; simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hAB : Disjoint A B := by
    rw [disjoint_left]
    intro t htA htB
    simp only [A, B, mem_image, mem_erase, mem_filter] at htA htB
    obtain ⟨w, -, rfl⟩ := htA
    obtain ⟨w', ⟨hw'y, -⟩, heq⟩ := htB
    have : y ∈ ({x, z, w'} : Finset V) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hxy.ne h.symm
    · exact hyz.ne h
    · exact hw'y h.symm
  have hAC : Disjoint A C := by
    rw [disjoint_left]
    intro t htA htC
    simp only [A, C, mem_image, mem_erase, mem_filter] at htA htC
    obtain ⟨w, -, rfl⟩ := htA
    obtain ⟨w', ⟨hw'x, -⟩, heq⟩ := htC
    have : x ∈ ({y, z, w'} : Finset V) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hxy.ne h
    · exact hxz.ne h
    · exact hw'x h.symm
  have hBC : Disjoint B C := by
    rw [disjoint_left]
    intro t htB htC
    simp only [B, C, mem_image, mem_erase, mem_filter] at htB htC
    obtain ⟨w, -, rfl⟩ := htB
    obtain ⟨w', ⟨hw'x, -⟩, heq⟩ := htC
    have : x ∈ ({y, z, w'} : Finset V) := by rw [heq]; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h | h
    · exact hxy.ne h
    · exact hxz.ne h
    · exact hw'x h.symm
  have hunion : #A + #B + #C ≤ #(tri G s) := by
    rw [← card_union_of_disjoint hAB, ← card_union_of_disjoint (disjoint_union_left.2 ⟨hAC, hBC⟩)]
    exact card_le_card (union_subset (union_subset hsubA hsubB) hsubC)
  -- pointwise: [x~w] + [y~w] + [z~w] ≤ pairs + 1
  have hpt : dg G s x + dg G s y + dg G s z ≤
      #(s.filter (fun w => G.Adj x w ∧ G.Adj y w)) + #(s.filter (fun w => G.Adj x w ∧ G.Adj z w)) +
        #(s.filter (fun w => G.Adj y w ∧ G.Adj z w)) + #s := by
    unfold dg
    simp only [card_filter]
    rw [card_eq_sum_ones s]
    simp only [← sum_add_distrib]
    refine sum_le_sum fun w _ => ?_
    by_cases a : G.Adj x w <;> by_cases b : G.Adj y w <;> by_cases c : G.Adj z w <;> simp [a, b, c]
  omega

/-- **Rademacher**, inside `s`. -/
theorem rademacher (s : Finset V) (h : 2 * (#s ^ 2 / 4 + 1) ≤ E G s) : #s / 2 ≤ #(tri G s) := by
  induction hn : #s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rw [hn] at h
  by_cases ht : tri G s = ∅
  · have := mantel G s ht
    rw [hn] at this
    omega
  obtain ⟨T, hT⟩ := nonempty_iff_ne_empty.2 ht
  have hT' := hT
  rw [mem_tri, SimpleGraph.is3Clique_iff] at hT'
  obtain ⟨hTs, x, y, z, hxy, hxz, hyz, rfl⟩ := hT'
  have hx : x ∈ s := hTs (by simp)
  have hy : y ∈ s := hTs (by simp)
  have hz : z ∈ s := hTs (by simp)
  -- one edge of `T` with small degree sum: delete its ends and induct
  have key : ∀ a b, a ∈ s → b ∈ s → G.Adj a b → a ∈ ({x, y, z} : Finset V) →
      dg G s a + dg G s b ≤ n → n / 2 ≤ #(tri G s) := by
    intro a b ha hb hab haT hd
    have hc := card_erase2 s a b ha hb hab.ne
    have e := E_erase2 G s a b ha hb hab
    have hsq := sq_div_four n (by omega)
    have hcard : #((s.erase a).erase b) = n - 2 := by omega
    have ih' := ih (n - 2) (by omega) ((s.erase a).erase b) (by rw [hcard]; omega) hcard
    have hsub : tri G ((s.erase a).erase b) ⊆ tri G s :=
      tri_mono G ((erase_subset _ _).trans (erase_subset _ _))
    have hnot : ({x, y, z} : Finset V) ∉ tri G ((s.erase a).erase b) := by
      rw [mem_tri]
      intro h'
      have := h'.1 haT
      simp at this
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq => hnot (heq ▸ hT)⟩)
    omega
  by_cases h1 : dg G s x + dg G s y ≤ n
  · exact key x y hx hy hxy (by simp) h1
  by_cases h2 : dg G s x + dg G s z ≤ n
  · exact key x z hx hz hxz (by simp) h2
  by_cases h3 : dg G s y + dg G s z ≤ n
  · exact key y z hy hz hyz (by simp) h3
  have := count3 G s x y z hx hy hz hxy hxz hyz
  omega

open scoped Classical in
/-- **Rademacher's theorem** (Erdős #1010, `erdos_1010.variants.rademacher`). -/
theorem rademacher_fin : ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
    G.edgeFinset.card = n ^ 2 / 4 + 1 → n / 2 ≤ (G.cliqueFinset 3).card := by
  intro n G h
  have hE : E G univ = 2 * G.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    refine sum_congr rfl fun u _ => ?_
    rw [dg, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  have htri : tri G univ = G.cliqueFinset 3 := by
    ext t; simp [tri, SimpleGraph.mem_cliqueFinset_iff]
  have := rademacher G (univ : Finset (Fin n)) (by rw [card_univ, Fintype.card_fin, hE, h])
  rwa [card_univ, Fintype.card_fin, htri] at this

end ErdosSwarm.Erdos1010
