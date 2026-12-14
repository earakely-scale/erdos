import FormalConjectures.ErdosProblems.«762»
import Mathlib.Tactic.Sat.FromLRAT
import ErdosSwarm.Erdos895

/-!
# Erdős Problem 762: `χ ≤ ζ + 2` fails for `K₅`-free graphs (Steiner's counterexample shape)

FC `erdos_762` (the Erdős–Gimbel–Straight conjecture, disproved) and FC
`erdos_762.variants.steiner` (`∃ G` on `Fin n` with `ω(G) = 4`, `ζ(G) = 4`, `χ(G) = 7`).

The witness `G` has `19` vertices. It was found by a computer search with the shape of Steiner's
construction, then shrunk greedily:
* `0–3`, `4–7` and `8–11` are three `K₄`s. Two vertices of different blocks are adjacent unless the
  pair is in `experiments/erdos762/gen_cnf.py`'s `HBAR`, a triangle-free tripartite graph.
* `12–18` are pairwise non-adjacent, and each is joined to a `K₄`-free subset of `0–11`.

So `ζ(G) ≤ 4` (the independent set `12–18` and the three `K₄`s), and `col7` is a proper
`7`-colouring. The two lower bounds are kernel-checked SAT refutations. `ErdosSwarm/Erdos762/col6.cnf`
says "`G` has a proper `6`-colouring" and `cocol3.cnf` says "`G` has a `3`-cocolouring".
`gen_cnf.py` writes both, and CaDiCaL's LRAT refutations `col6.lrat` and `cocol3.lrat` are
replayed by `lrat_fmla_proof` from `ErdosSwarm.Erdos895` (Mathlib's `lrat_proof` machinery, no
native evaluation). `CliqueFree 5` is a pruned nested `∀` checked by `decide +kernel`.

Every fact is proved for `G.comap e` for any `e : V ≃ Fin 19`. `steiner` takes `e = Equiv.refl`,
and `erdos_762` takes `ULift (Fin 19)` (FC's statement quantifies over `V : Type*`).
-/

namespace ErdosSwarm.Erdos762

open Sat SimpleGraph Finset

/-- The `93` edges `(a, b)`, `a < b < 19`, of the witness graph. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 11), (1, 2), (1, 3), (1, 4), (1, 7), (1, 9),
    (1, 10), (1, 11), (1, 12), (1, 13), (1, 14), (1, 15), (1, 16), (1, 18), (2, 3), (2, 6), (2, 8),
    (2, 9), (2, 11), (2, 12), (2, 14), (2, 17), (3, 4), (3, 5), (3, 6), (3, 8), (3, 9), (3, 12),
    (3, 13), (3, 14), (3, 15), (3, 16), (3, 18), (4, 5), (4, 6), (4, 7), (4, 10), (4, 12), (4, 13),
    (4, 14), (4, 15), (4, 16), (4, 17), (4, 18), (5, 6), (5, 7), (5, 8), (5, 9), (5, 10), (5, 12),
    (5, 15), (5, 18), (6, 7), (6, 8), (6, 13), (6, 14), (6, 16), (6, 17), (7, 10), (7, 11), (7, 13),
    (7, 15), (7, 17), (8, 9), (8, 10), (8, 11), (8, 12), (8, 13), (8, 16), (8, 17), (9, 10), (9, 11),
    (9, 13), (9, 15), (9, 16), (9, 18), (10, 11), (10, 12), (10, 14), (10, 16), (10, 17), (10, 18),
    (11, 12), (11, 13), (11, 14), (11, 15), (11, 17)]

/-- Adjacency in the witness graph. -/
def adjB (a b : ℕ) : Bool := edges.contains (min a b, max a b)

theorem adjB_symm (a b : ℕ) : adjB a b = adjB b a := by
  rw [adjB, adjB, min_comm, max_comm]

theorem adjB_irrefl : ∀ a < 19, adjB a a = false := by decide +kernel

theorem edges_lt : ∀ p ∈ edges, p.1 < p.2 ∧ p.2 < 19 := by decide +kernel

/-- The witness graph on `Fin 19`. -/
def G : SimpleGraph (Fin 19) where
  Adj a b := adjB a b = true
  symm := ⟨fun a b h => (adjB_symm b a).trans h⟩
  loopless := ⟨fun a h => by rw [adjB_irrefl a a.2] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G.Adj := fun a b => inferInstanceAs (Decidable (adjB a b = true))

theorem adjB_of_mem {a b : ℕ} (h : (a, b) ∈ edges) : adjB a b = true := by
  have hab := (edges_lt _ h).1
  rw [adjB, min_eq_left hab.le, max_eq_right hab.le]
  exact List.contains_iff_mem.2 h

/- Helpers: induced subgraphs that are empty or complete. -/

theorem induce_cases {V : Type*} {H : SimpleGraph V} {s : Set V}
    (h : H.induce s = ⊥ ∨ H.induce s = ⊤) :
    (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) ∨ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y) := by
  rcases h with h | h
  · left
    intro x hx y hy hxy
    have h' : (H.induce s).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    rw [h] at h'
    exact h'
  · right
    intro x hx y hy hne
    have h' : (⊤ : SimpleGraph s).Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun he => hne (congrArg Subtype.val he)
    rw [← h] at h'
    exact h'

theorem induce_eq_bot {V : Type*} {H : SimpleGraph V} {s : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) : H.induce s = ⊥ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  exact iff_of_false (h x hx y hy) id

theorem induce_eq_top {V : Type*} {H : SimpleGraph V} {s : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → H.Adj x y) : H.induce s = ⊤ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun h' => (H.induce s).ne_of_adj h', fun hne => h x hx y hy ?_⟩
  exact fun he => hne (Subtype.ext he)

/-- Cocolourability is monotone in the number of colours. -/
theorem cocolorable_mono {V : Type*} {H : SimpleGraph V} {n m : ℕ} (h : H.Cocolorable n)
    (hnm : n ≤ m) : H.Cocolorable m := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun v => Fin.castLE hnm (c v), fun i => ?_⟩
  by_cases hi : (i : ℕ) < n
  · have hs : {v | Fin.castLE hnm (c v) = i} = {v | c v = ⟨i, hi⟩} := by
      ext v
      simp only [Set.mem_ofPred_eq, Fin.ext_iff, Fin.val_castLE]
    rw [hs]
    exact hc _
  · left
    refine induce_eq_bot fun x hx _ _ _ => hi ?_
    rw [← show ((Fin.castLE hnm (c x) : Fin m) : ℕ) = i from congrArg Fin.val hx]
    exact (c x).2

variable {V : Type*} (e : V ≃ Fin 19)

theorem comap_adj_iff {x y : V} : (G.comap e).Adj x y ↔ adjB (e x) (e y) = true := Iff.rfl

/- `ω = 4`. -/

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 0 in
/-- No `5` vertices are pairwise adjacent (a pruned search). -/
theorem no_five : ∀ a < 19, ∀ b < 19, adjB a b = true → ∀ c < 19, adjB a c = true →
    adjB b c = true → ∀ d < 19, adjB a d = true → adjB b d = true → adjB c d = true →
    ∀ f < 19, adjB a f = true → adjB b f = true → adjB c f = true → adjB d f = false := by
  decide +kernel

theorem cliqueFree : (G.comap e).CliqueFree 5 := by
  rw [cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  have h : ∀ i j : Fin 5, i ≠ j → adjB (e (f i)) (e (f j)) = true :=
    fun i j hij => f.toHom.map_adj (by simpa using hij)
  have := no_five _ (e (f 0)).2 _ (e (f 1)).2 (h 0 1 (by decide)) _ (e (f 2)).2 (h 0 2 (by decide))
    (h 1 2 (by decide)) _ (e (f 3)).2 (h 0 3 (by decide)) (h 1 3 (by decide)) (h 2 3 (by decide))
    _ (e (f 4)).2 (h 0 4 (by decide)) (h 1 4 (by decide)) (h 2 4 (by decide))
  rw [h 3 4 (by decide)] at this
  exact absurd this (by decide)

theorem block_adj : ∀ i < 4, ∀ j < 4, i ≠ j → adjB i j = true := by decide +kernel

theorem four_le_cliqueNum [Finite V] : 4 ≤ (G.comap e).cliqueNum := by
  let f : Fin 4 ↪ V := (Fin.castLEEmb (by norm_num)).trans e.symm.toEmbedding
  have hc : (G.comap e).IsClique ((univ.map f : Finset V) : Set V) := by
    intro x hx y hy hxy
    simp only [coe_map, coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    show adjB (e (e.symm _)) (e (e.symm _)) = true
    simp only [Equiv.apply_symm_apply]
    exact block_adj _ i.2 _ j.2 fun h => hij (Fin.ext h)
  have := IsClique.card_le_cliqueNum (tc := hc)
  simpa using this

theorem cliqueNum_eq [Finite V] : (G.comap e).cliqueNum = 4 := by
  refine le_antisymm ?_ (four_le_cliqueNum e)
  by_contra h
  obtain ⟨s, hs⟩ := (G.comap e).exists_isNClique_cliqueNum
  exact (cliqueFree e).mono (by omega) s hs

/- `χ = 7`. -/

/-- One clause per vertex: it has one of the colours `0, …, 5`. -/
def colAlo : List (List Literal) :=
  (List.range 19).map fun v => (List.range 6).map fun c => Literal.pos (6 * v + c)

/-- One clause per edge and colour `c`: not both ends have colour `c`. -/
def colEdge : List (List Literal) :=
  edges.flatMap fun p => (List.range 6).map fun c => [Literal.neg (6 * p.1 + c), Literal.neg (6 * p.2 + c)]

/-- The CNF "`G` has a proper `6`-colouring" (`col6.cnf`). -/
def Fcol : List (List Literal) := colAlo ++ colEdge

/- `col6Fmla` is the CNF of `col6.cnf`, and `col6` its refutation. -/
lrat_fmla_proof col6Fmla col6 (include_str "Erdos762/col6.cnf") (include_str "Erdos762/col6.lrat")

theorem col6Fmla_eq : @Eq (List (List Literal)) col6Fmla Fcol :=
  Erdos895.listBeq_eq (Erdos895.listBeq_eq Erdos895.litBeq_eq) (by decide +kernel)

theorem Fcol_unsat : Fmla.proof Fcol [] := col6Fmla_eq ▸ col6

/-- A clause is satisfied once one of its literals is true. -/
theorem satisfies_of_mem {v : Valuation} : ∀ {c : List Literal} {l : Literal}, l ∈ c →
    ¬ v.neg l → v.satisfies c
  | _ :: _, _, .head _, hl => fun h => absurd h hl
  | _ :: _, _, .tail _ hm, hl => fun _ => satisfies_of_mem hm hl

theorem not_colorable : ¬ (G.comap e).Colorable 6 := by
  rintro ⟨C⟩
  let f : ℕ → Fin 6 := fun i => if h : i < 19 then C (e.symm ⟨i, h⟩) else 0
  let v : Valuation := fun n => (f (n / 6) : ℕ) = n % 6
  have hv : ∀ i c, c < 6 → (v (6 * i + c) ↔ (f i : ℕ) = c) := by
    intro i c hc
    have h1 : (6 * i + c) / 6 = i := by omega
    have h2 : (6 * i + c) % 6 = c := by omega
    simp only [v, h1, h2]
  refine Fcol_unsat v ⟨fun cl hcl => ?_⟩
  rcases List.mem_append.1 hcl with hcl | hcl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hcl
    have hc := (f i).2
    refine satisfies_of_mem (l := Literal.pos (6 * i + (f i : ℕ)))
      (List.mem_map.2 ⟨_, List.mem_range.2 hc, rfl⟩) ?_
    exact fun h => h ((hv i _ hc).2 rfl)
  · obtain ⟨⟨a, b⟩, hp, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
    rw [List.mem_range] at hc
    show v (6 * a + c) → v (6 * b + c) → False
    rw [hv a c hc, hv b c hc]
    intro ha hb
    obtain ⟨hab, hb19⟩ := edges_lt _ hp
    have ha19 : a < 19 := by simp only at hab hb19; omega
    have hadj : (G.comap e).Adj (e.symm ⟨a, ha19⟩) (e.symm ⟨b, hb19⟩) := by
      rw [comap_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact adjB_of_mem hp
    refine C.valid hadj (Fin.ext ?_)
    simp only [f, dif_pos ha19, dif_pos hb19] at ha hb
    exact ha.trans hb.symm

/-- A proper `7`-colouring of `G` (vertex `i` gets `col7[i]`). -/
def col7 : List (Fin 7) := [0, 6, 5, 2, 4, 5, 1, 3, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0]

theorem col7_valid : ∀ a < 19, ∀ b < 19, adjB a b = true → col7.getD a 0 ≠ col7.getD b 0 := by
  decide +kernel

theorem colorable_seven : (G.comap e).Colorable 7 :=
  ⟨Coloring.mk (fun x => col7.getD (e x) 0) fun {_ _} h => col7_valid _ (e _).2 _ (e _).2 h⟩

theorem chromaticNumber_eq : (G.comap e).chromaticNumber = 7 :=
  le_antisymm (chromaticNumber_le_iff_colorable.2 (colorable_seven e))
    (Order.add_one_le_of_lt (lt_chromaticNumber_iff_not_colorable.2 (not_colorable e)))

/- `ζ = 4`. -/

/-- One clause per vertex: it is in one of the classes `0, 1, 2`. -/
def cocolAlo : List (List Literal) :=
  (List.range 19).map fun v => (List.range 3).map fun p => Literal.pos (3 * v + p)

/-- One clause per pair `u < v` and class `p`: if both are in class `p`, then class `p` is a clique
(variable `57 + p`) when they are adjacent, and independent when they are not. -/
def cocolPair : List (List Literal) :=
  (List.range 19).flatMap fun u => (List.range' (u + 1) (18 - u)).flatMap fun v =>
    (List.range 3).map fun p => [Literal.neg (3 * u + p), Literal.neg (3 * v + p),
      if adjB u v then Literal.pos (57 + p) else Literal.neg (57 + p)]

/-- The CNF "`G` has a `3`-cocolouring" (`cocol3.cnf`). -/
def Fcocol : List (List Literal) := cocolAlo ++ cocolPair

/- `cocol3Fmla` is the CNF of `cocol3.cnf`, and `cocol3` its refutation. -/
lrat_fmla_proof cocol3Fmla cocol3 (include_str "Erdos762/cocol3.cnf")
  (include_str "Erdos762/cocol3.lrat")

theorem cocol3Fmla_eq : @Eq (List (List Literal)) cocol3Fmla Fcocol :=
  Erdos895.listBeq_eq (Erdos895.listBeq_eq Erdos895.litBeq_eq) (by decide +kernel)

theorem Fcocol_unsat : Fmla.proof Fcocol [] := cocol3Fmla_eq ▸ cocol3

theorem not_cocolorable : ¬ (G.comap e).Cocolorable 3 := by
  rintro ⟨c, hc⟩
  let f : ℕ → Fin 3 := fun i => if h : i < 19 then c (e.symm ⟨i, h⟩) else 0
  -- `57 + p`: class `p` is a clique.
  let t : ℕ → Prop := fun p => ∀ x y : V, (c x : ℕ) = p → (c y : ℕ) = p → x ≠ y →
    (G.comap e).Adj x y
  let v : Valuation := fun n => if n < 57 then (f (n / 3) : ℕ) = n % 3 else t (n - 57)
  have hv : ∀ i p, i < 19 → p < 3 → (v (3 * i + p) ↔ (f i : ℕ) = p) := by
    intro i p hi hp
    have h0 : 3 * i + p < 57 := by omega
    have h1 : (3 * i + p) / 3 = i := by omega
    have h2 : (3 * i + p) % 3 = p := by omega
    simp only [v, if_pos h0, h1, h2]
  have ht : ∀ p, v (57 + p) ↔ t p := by
    intro p
    simp only [v, if_neg (show ¬ 57 + p < 57 by omega), Nat.add_sub_cancel_left]
  -- Each class is independent or a clique.
  have hcls : ∀ p : Fin 3, (∀ x y : V, c x = p → c y = p → ¬ (G.comap e).Adj x y) ∨ t p := by
    intro p
    rcases induce_cases (hc p) with h | h
    · exact Or.inl fun x y hx hy => h x hx y hy
    · exact Or.inr fun x y hx hy => h x (Fin.ext hx) y (Fin.ext hy)
  refine Fcocol_unsat v ⟨fun cl hcl => ?_⟩
  rcases List.mem_append.1 hcl with hcl | hcl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hcl
    rw [List.mem_range] at hi
    have hp := (f i).2
    refine satisfies_of_mem (l := Literal.pos (3 * i + (f i : ℕ)))
      (List.mem_map.2 ⟨_, List.mem_range.2 hp, rfl⟩) ?_
    exact fun h => h ((hv i _ hi hp).2 rfl)
  · obtain ⟨a, ha, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨b, hb, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hcl
    rw [List.mem_range] at ha hp
    rw [List.mem_range'_1] at hb
    have hb19 : b < 19 := by omega
    have hab : a ≠ b := by omega
    have hx : e.symm ⟨a, ha⟩ ≠ e.symm ⟨b, hb19⟩ := fun h =>
      hab (congrArg Fin.val (e.symm.injective h))
    have hfa : f a = c (e.symm ⟨a, ha⟩) := dif_pos ha
    have hfb : f b = c (e.symm ⟨b, hb19⟩) := dif_pos hb19
    have hadj : (G.comap e).Adj (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb19⟩) ↔ adjB a b = true := by
      rw [comap_adj_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    by_cases hab' : adjB a b = true
    · rw [if_pos hab']
      show v (3 * a + p) → v (3 * b + p) → ¬ v (57 + p) → False
      rw [hv a p ha hp, hv b p hb19 hp, ht, hfa, hfb]
      intro h1 h2 h3
      rcases hcls ⟨p, hp⟩ with h | h
      · exact h _ _ (Fin.ext h1) (Fin.ext h2) (hadj.2 hab')
      · exact h3 h
    · rw [if_neg hab']
      show v (3 * a + p) → v (3 * b + p) → v (57 + p) → False
      rw [hv a p ha hp, hv b p hb19 hp, ht, hfa, hfb]
      intro h1 h2 h3
      exact hab' (hadj.1 (h3 _ _ h1 h2 hx))

/-- The cocolouring: `12–18` form class `0`, and the blocks `0–3`, `4–7`, `8–11` classes `1–3`. -/
def cls (a : ℕ) : Fin 4 := if a < 4 then 1 else if a < 8 then 2 else if a < 12 then 3 else 0

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem cls_valid : ∀ a < 19, ∀ b < 19, cls a = cls b →
    (cls a = 0 → adjB a b = false) ∧ (cls a ≠ 0 → a ≠ b → adjB a b = true) := by
  decide +kernel

theorem cocolorable_four : (G.comap e).Cocolorable 4 := by
  refine ⟨fun x => cls (e x), fun i => ?_⟩
  by_cases hi : i = 0
  · left
    refine induce_eq_bot fun x hx y hy hxy => ?_
    have hx' : cls (e x) = i := hx
    have hy' : cls (e y) = i := hy
    have := (cls_valid _ (e x).2 _ (e y).2 (hx'.trans hy'.symm)).1 (hx'.trans hi)
    rw [comap_adj_iff, this] at hxy
    exact Bool.false_ne_true hxy
  · right
    refine induce_eq_top fun x hx y hy hxy => ?_
    have hx' : cls (e x) = i := hx
    have hy' : cls (e y) = i := hy
    refine (cls_valid _ (e x).2 _ (e y).2 (hx'.trans hy'.symm)).2 (hx' ▸ hi) fun h => hxy ?_
    exact e.injective (Fin.ext h)

theorem cochromaticNumber_eq : (G.comap e).cochromaticNumber = 4 := by
  refine le_antisymm (iInf₂_le 4 (cocolorable_four e)) (le_iInf₂ fun n hn => ?_)
  by_contra h
  have hn3 : n ≤ 3 := by
    have h4 : (n : ℕ∞) < 4 := lt_of_not_ge h
    have : n < 4 := by exact_mod_cast h4
    omega
  exact not_cocolorable e (cocolorable_mono hn hn3)

/- The FC statements. -/

/-- FC `erdos_762.variants.steiner`: a graph with `ω = 4`, `ζ = 4` and `χ = 7`. -/
theorem steiner : type_of% @Erdos762.erdos_762.variants.steiner :=
  ⟨19, G.comap (Equiv.refl _), cliqueNum_eq _, cochromaticNumber_eq _, chromaticNumber_eq _⟩

/-- FC `erdos_762`: the Erdős–Gimbel–Straight conjecture fails. -/
theorem erdos_762 : type_of% @Erdos762.erdos_762 := by
  intro h
  have := h (ULift (Fin 19)) (G.comap Equiv.ulift) (cliqueFree _)
    (cochromaticNumber_eq _).ge
  rw [chromaticNumber_eq, cochromaticNumber_eq] at this
  exact absurd this (by decide)

end ErdosSwarm.Erdos762
