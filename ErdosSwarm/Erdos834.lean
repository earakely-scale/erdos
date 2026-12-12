import FormalConjectures.ErdosProblems.«834»

/-!
# Erdős #834 `parts.ii`: a `3`-critical `3`-uniform hypergraph with minimum degree `7`

FC `Erdos834.erdos_834.parts.ii` asks for a `3`-uniform hypergraph `H` on `Fin n` with weak
chromatic number `3` such that deleting any edge, or any vertex (all edges through it), leaves a
`2`-colourable hypergraph, and every vertex has degree at least `7`.

We give one on `Fin 9` with `22` edges (`H`, listed as increasing triples in `W`), found by a
SAT search. Its degrees are `7, 7, 7, 10, 7, 7, 7, 7, 7`.

* Not `2`-colourable (`all_mono`): every map `Fin 9 → Fin 2` is constant on some edge. This is a
  kernel `decide` over the `512` colourings, as nine nested `∀ a : Fin 2`.
* Edge-critical (`erase_colorable`): each edge `t` comes with a mask `m` in `W`. The colouring
  `maskCol m` (vertex `i` gets bit `i` of `m`) is constant on no other edge (`private_ok`).
* Vertex-critical: every vertex lies on an edge `e`, and the edges avoiding `v` are a subset of
  `H.erase e`.
* `3`-colourable: `col3 = ![0, 0, 1, 0, 1, 1, 1, 0, 2]` is constant on no edge.
-/

namespace ErdosSwarm.Erdos834

open Finset

/-- Each edge of `H` as an increasing triple, paired with a mask whose colouring `maskCol`
makes that edge the only monochromatic one. -/
def W : List ((Fin 9 × Fin 9 × Fin 9) × ℕ) :=
  [((0, 1, 2), 199), ((0, 1, 5), 204), ((0, 2, 3), 205), ((0, 2, 5), 229), ((0, 3, 4), 198),
   ((0, 4, 6), 142), ((0, 4, 7), 108), ((1, 2, 5), 201), ((1, 3, 5), 197), ((1, 3, 6), 203),
   ((1, 4, 6), 214), ((1, 6, 8), 60), ((2, 3, 8), 195), ((2, 6, 8), 139), ((2, 7, 8), 105),
   ((3, 4, 6), 124), ((3, 4, 7), 158), ((3, 5, 7), 233), ((3, 6, 8), 150), ((3, 7, 8), 116),
   ((4, 5, 7), 244), ((5, 7, 8), 30)]

/-- The 22 edges as triples. -/
def E : List (Fin 9 × Fin 9 × Fin 9) := W.map Prod.fst

/-- The vertex set of a triple. -/
def tri (t : Fin 9 × Fin 9 × Fin 9) : Finset (Fin 9) := {t.1, t.2.1, t.2.2}

/-- The hypergraph: `22` triples on `Fin 9`. -/
def H : Finset (Finset (Fin 9)) := (E.map tri).toFinset

theorem mem_H {e : Finset (Fin 9)} : e ∈ H ↔ ∃ t ∈ E, tri t = e := by
  simp [H]

/-- `c` is constant on the triple `t`. -/
def monoB {k : ℕ} (c : Fin 9 → Fin k) (t : Fin 9 × Fin 9 × Fin 9) : Bool :=
  c t.1 == c t.2.1 && c t.1 == c t.2.2

/-- The colouring given by the binary digits of `m`. -/
def maskCol (m : ℕ) (i : Fin 9) : Fin 2 := if m.testBit i then 1 else 0

/-- A weak proper `3`-colouring of `H`. -/
def col3 : Fin 9 → Fin 3 := ![0, 0, 1, 0, 1, 1, 1, 0, 2]

/-- A colouring that is not constant on `t` is non-constant on the edge `tri t`. -/
theorem exists_ne_of_monoB_false {k : ℕ} {c : Fin 9 → Fin k} {t : Fin 9 × Fin 9 × Fin 9}
    (h : monoB c t = false) : ∃ x ∈ tri t, ∃ y ∈ tri t, c x ≠ c y := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have h1 := hne t.1 (by simp [tri]) t.2.1 (by simp [tri])
  have h2 := hne t.1 (by simp [tri]) t.2.2 (by simp [tri])
  rw [monoB, beq_iff_eq.2 h1, beq_iff_eq.2 h2] at h
  exact Bool.false_ne_true h.symm

/-- A colouring that is constant on `t` is constant on the edge `tri t`. -/
theorem eq_of_monoB {k : ℕ} {c : Fin 9 → Fin k} {t : Fin 9 × Fin 9 × Fin 9}
    (h : monoB c t = true) : ∀ x ∈ tri t, ∀ y ∈ tri t, c x = c y := by
  simp only [monoB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  intro x hx y hy
  simp only [tri, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | exact h1 | exact h2 | exact h1.symm | exact h2.symm |
      exact h1.symm.trans h2 | exact h2.symm.trans h1

/-- Every `2`-colouring of `Fin 9` is constant on some triple of `E` (all `512` cases). -/
theorem all_mono : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Fin 2,
    E.any (monoB ![a0, a1, a2, a3, a4, a5, a6, a7, a8]) = true := by
  decide +kernel

/-- The colouring of mask `m` is constant on no triple of `E` other than its own. -/
theorem private_ok :
    W.all (fun p => E.all (fun t => !(monoB (maskCol p.2) t) || t == p.1)) = true := by
  decide +kernel

theorem col3_ok : E.all (fun t => !(monoB col3 t)) = true := by
  decide +kernel

theorem isUniform : H.IsUniform 3 := by
  unfold Finset.IsUniform
  decide +kernel

theorem degree_ge (v : Fin 9) : 7 ≤ H.hypergraphDegree v := by
  revert v
  unfold Finset.hypergraphDegree
  decide +kernel

theorem not_colorable_two : ¬ H.HypergraphColorable 2 := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, hm⟩ := List.any_eq_true.1 (all_mono (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)
    (c 7) (c 8))
  have hcc : (![c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7, c 8] : Fin 9 → Fin 2) = c := by
    ext i; fin_cases i <;> rfl
  rw [hcc] at hm
  obtain ⟨x, hx, y, hy, hxy⟩ := hc _ (mem_H.2 ⟨t, ht, rfl⟩)
  exact hxy (eq_of_monoB hm x hx y hy)

theorem colorable_three : H.HypergraphColorable 3 := by
  refine ⟨col3, fun e he => ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_H.1 he
  have h := List.all_eq_true.1 col3_ok t ht
  exact exists_ne_of_monoB_false (by simpa using h)

theorem not_colorable_one : ¬ H.HypergraphColorable 1 := by
  rintro ⟨c, hc⟩
  obtain ⟨x, -, y, -, hxy⟩ := hc (tri (0, 1, 2)) (mem_H.2 ⟨(0, 1, 2), by decide, rfl⟩)
  exact hxy (Subsingleton.elim _ _)

theorem not_colorable_zero : ¬ H.HypergraphColorable 0 := by
  rintro ⟨c, -⟩
  exact (c 0).elim0

theorem chromaticNumber_three : H.HasHypergraphChromaticNumber 3 := by
  refine ⟨colorable_three, fun j hj => ?_⟩
  interval_cases j
  · exact not_colorable_zero
  · exact not_colorable_one
  · exact not_colorable_two

/-- Colourability passes to sub-families. -/
theorem colorable_mono {V : Type*} [DecidableEq V] {A B : Finset (Finset V)} {k : ℕ}
    (hAB : A ⊆ B) (hB : B.HypergraphColorable k) : A.HypergraphColorable k := by
  obtain ⟨c, hc⟩ := hB
  exact ⟨c, fun e he => hc e (hAB he)⟩

/-- Deleting any edge leaves a `2`-colourable hypergraph. -/
theorem erase_colorable (e : Finset (Fin 9)) (he : e ∈ H) :
    (H.erase e).HypergraphColorable 2 := by
  obtain ⟨t, ht, rfl⟩ := mem_H.1 he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
  refine ⟨maskCol p.2, fun e' he' => ?_⟩
  obtain ⟨hne, he'⟩ := mem_erase.1 he'
  obtain ⟨t', ht', rfl⟩ := mem_H.1 he'
  have h := List.all_eq_true.1 (List.all_eq_true.1 private_ok p hp) t' ht'
  cases hm : monoB (maskCol p.2) t'
  · exact exists_ne_of_monoB_false hm
  · simp only [hm, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact absurd (by rw [h]) hne

/-- Deleting any vertex (every edge through it) leaves a `2`-colourable hypergraph. -/
theorem filter_colorable (v : Fin 9) :
    (H.filter (fun e ↦ v ∉ e)).HypergraphColorable 2 := by
  have hpos : 0 < #{e ∈ H | v ∈ e} := lt_of_lt_of_le (by norm_num) (degree_ge v)
  obtain ⟨e, he⟩ := card_pos.1 hpos
  obtain ⟨heH, hve⟩ := mem_filter.1 he
  refine colorable_mono (fun e' he' => ?_) (erase_colorable e heH)
  obtain ⟨he'H, hve'⟩ := mem_filter.1 he'
  exact mem_erase.2 ⟨fun h => hve' (h ▸ hve), he'H⟩

/-- FC `erdos_834.parts.ii`: a `3`-critical `3`-uniform hypergraph (chromatic criticality)
with minimum degree at least `7` exists. -/
theorem parts_ii : type_of% @_root_.Erdos834.erdos_834.parts.ii :=
  ⟨9, H, isUniform, chromaticNumber_three, erase_colorable, filter_colorable, degree_ge⟩

end ErdosSwarm.Erdos834
