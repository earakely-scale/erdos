import FormalConjectures.ErdosProblems.«895»
import Mathlib.Tactic.Sat.FromLRAT

/-!
# Erdős Problem 895: independent `a, b, a + b` in triangle-free graphs on `{1, …, n}`

FC `erdos_895.variants.eighteen` (Barber, by SAT solver): for `n ≥ 18`, every triangle-free graph
on `{1, …, n}` has three independent vertices `a ≠ b` and `a + b`. FC `erdos_895` is the eventual
form. Both are proved here.

* `F18` is the CNF on the edge variables of `K₁₈` (variable `idx i j` for the edge `{i, j}`):
  one clause "not all three edges" per triangle `i < j < k` (`triClauses`), and one clause
  "some edge" per triple `a < b`, `a + b ≤ 18` (`schurClauses`).
* `ErdosSwarm/Erdos895/sat18.cnf` is the same CNF in DIMACS form (DIMACS variable `idx i j + 1`,
  clauses in the same order; `experiments/erdos895/gen_cnf.py` writes it), and
  `ErdosSwarm/Erdos895/sat18.lrat` is CaDiCaL's LRAT refutation of it (2,307 addition steps).
  Mathlib's `lrat_proof` replays the refutation as an ordinary proof term that the kernel checks,
  so no native evaluation is used. `sat18Fmla_eq` checks (`decide +kernel`) that the CNF it read is `F18`.
* `key`: any relation `R` on `ℕ` with no triangle inside `{1, …, 18}` has
  `1 ≤ a < b`, `a + b ≤ 18` with none of `R a b`, `R a (a + b)`, `R b (a + b)`. Otherwise the
  valuation `idx i j ↦ R i j` would satisfy `F18`.
* `eighteen` restricts the graph to `{1, …, 18}` and applies `key`.

`not_seventeen`: `18` is the least such `n`. The graph `edges17` (CaDiCaL's model of the `n = 17`
CNF) is triangle-free on `{1, …, 17}` and has no independent `{a, b, a + b}` (`decide +kernel`).
-/

namespace ErdosSwarm.Erdos895

open Sat

/-- The variable of the edge `{i, j}` (`1 ≤ i < j ≤ 18`) of `K₁₈`. -/
def idx (i j : ℕ) : ℕ := 18 * (i - 1) + (j - 1)

/-- One clause per triangle `i < j < k` of `K₁₈`: not all three of its edges are present. -/
def triClauses : List (List Literal) :=
  (List.range' 1 18).flatMap fun i =>
    (List.range' (i + 1) (18 - i)).flatMap fun j =>
      (List.range' (j + 1) (18 - j)).map fun k =>
        [Literal.neg (idx i j), Literal.neg (idx i k), Literal.neg (idx j k)]

/-- One clause per `1 ≤ a < b` with `a + b ≤ 18`: one of the edges of `{a, b, a + b}` is present. -/
def schurClauses : List (List Literal) :=
  (List.range' 1 18).flatMap fun a =>
    (List.range' (a + 1) (18 - 2 * a)).map fun b =>
      [Literal.pos (idx a b), Literal.pos (idx a (a + b)), Literal.pos (idx b (a + b))]

/-- The CNF: triangle-freeness and no independent `{a, b, a + b}` in `{1, …, 18}`. -/
def F18 : List (List Literal) := triClauses ++ schurClauses

open Lean Elab Command Term in
/-- `lrat_fmla_proof F h cnf lrat` reads a DIMACS CNF and an LRAT refutation of it with the
machinery of Mathlib's `lrat_proof` (`Mathlib.Tactic.Sat.fromLRATAux`, which builds an ordinary
proof term for the kernel to check). It adds `F : Sat.Fmla`, the CNF as `lrat_proof` reads it, and
`h : Sat.Fmla.proof F []`. (`lrat_proof` itself only exports the reified propositional statement.) -/
elab "lrat_fmla_proof " f:ident ppSpace h:ident ppSpace cnf:term:max ppSpace lrat:term:max :
    command => do
  let ns ← getCurrNamespace
  let fName := ns ++ f.getId
  let hName := ns ++ h.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    let (_, _, ctx', proof) ← Mathlib.Tactic.Sat.fromLRATAux cnf lrat hName
    addDecl <| Declaration.defnDecl {
      name := fName, levelParams := [], type := mkConst ``Sat.Fmla, value := ctx',
      hints := ReducibilityHints.regular 0, safety := DefinitionSafety.safe }
    addDecl <| Declaration.thmDecl {
      name := hName, levelParams := [],
      type := mkApp2 (mkConst ``Sat.Fmla.proof) (mkConst fName) (mkConst ``Sat.Clause.nil),
      value := proof }

/- `sat18Fmla` is the CNF of `sat18.cnf`, and `sat18` its refutation. -/
lrat_fmla_proof sat18Fmla sat18 (include_str "Erdos895/sat18.cnf")
  (include_str "Erdos895/sat18.lrat")

/-- Boolean equality of literals. -/
def litBeq : Literal → Literal → Bool
  | .pos m, .pos n => m == n
  | .neg m, .neg n => m == n
  | _, _ => false

theorem litBeq_eq : ∀ {a b : Literal}, litBeq a b = true → a = b
  | .pos _, .pos _, h => by simp only [litBeq, beq_iff_eq] at h; rw [h]
  | .neg _, .neg _, h => by simp only [litBeq, beq_iff_eq] at h; rw [h]
  | .pos _, .neg _, h => nomatch h
  | .neg _, .pos _, h => nomatch h

/-- Boolean equality of lists, given one of their entries. -/
def listBeq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && listBeq f as bs
  | _, _ => false

theorem listBeq_eq {α : Type} {f : α → α → Bool} (hf : ∀ {a b}, f a b = true → a = b) :
    ∀ {l l' : List α}, listBeq f l l' = true → l = l'
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    rw [listBeq, Bool.and_eq_true] at h
    rw [hf h.1, listBeq_eq hf h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- The CNF read from `sat18.cnf` is `F18` (compared clause by clause by the kernel). -/
theorem sat18Fmla_eq : @Eq (List (List Literal)) sat18Fmla F18 :=
  listBeq_eq (listBeq_eq litBeq_eq) (by decide +kernel)

/-- `F18` is unsatisfiable. -/
theorem F18_unsat : Fmla.proof F18 [] := sat18Fmla_eq ▸ sat18

/-- If `R` has no triangle inside `{1, …, 18}`, then some `1 ≤ a < b` with `a + b ≤ 18` has none of
`R a b`, `R a (a + b)`, `R b (a + b)`. -/
theorem key (R : ℕ → ℕ → Prop)
    (htri : ∀ i j k, 1 ≤ i → i < j → j < k → k ≤ 18 → R i j → R i k → R j k → False) :
    ∃ a b, 1 ≤ a ∧ a < b ∧ a + b ≤ 18 ∧ ¬ R a b ∧ ¬ R a (a + b) ∧ ¬ R b (a + b) := by
  by_contra hno
  let v : Valuation := fun n => R (n / 18 + 1) (n % 18 + 1)
  have hv : ∀ i j, 1 ≤ i → i < j → j ≤ 18 → (v (idx i j) ↔ R i j) := by
    intro i j hi hij hj
    have h1 : (18 * (i - 1) + (j - 1)) / 18 + 1 = i := by omega
    have h2 : (18 * (i - 1) + (j - 1)) % 18 + 1 = j := by omega
    simp only [v, idx, h1, h2]
  have hsat : v.satisfies_fmla F18 := by
    refine ⟨fun c hc => ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, hi, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨j, hj, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range'_1] at hi hj hk
      show v (idx i j) → v (idx i k) → v (idx j k) → False
      rw [hv i j (by omega) (by omega) (by omega), hv i k (by omega) (by omega) (by omega),
        hv j k (by omega) (by omega) (by omega)]
      exact htri i j k (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨a, ha, hc⟩ := List.mem_flatMap.1 hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
      rw [List.mem_range'_1] at ha hb
      show ¬ v (idx a b) → ¬ v (idx a (a + b)) → ¬ v (idx b (a + b)) → False
      rw [hv a b (by omega) (by omega) (by omega), hv a (a + b) (by omega) (by omega) (by omega),
        hv b (a + b) (by omega) (by omega) (by omega)]
      exact fun h1 h2 h3 => hno ⟨a, b, by omega, by omega, by omega, h1, h2, h3⟩
  exact F18_unsat v hsat

/-- FC `erdos_895.variants.eighteen`: for `n ≥ 18`, every triangle-free graph on `{1, …, n}` has
independent vertices `a ≠ b` and `a + b`. -/
theorem eighteen : type_of% @Erdos895.erdos_895.variants.eighteen := by
  intro n hn G hG
  let R : ℕ → ℕ → Prop := fun a b =>
    ∃ (ha : a ∈ Set.Icc 1 n) (hb : b ∈ Set.Icc 1 n), G.Adj ⟨a, ha⟩ ⟨b, hb⟩
  have hR : ∀ (x y : Set.Icc 1 n), G.Adj x y → R x y ∧ R y x :=
    fun x y h => ⟨⟨x.2, y.2, h⟩, ⟨y.2, x.2, h.symm⟩⟩
  obtain ⟨a, b, ha, hab, hb, h1, h2, h3⟩ := key R (by
    rintro i j k - - - - ⟨hi, hj, hij⟩ ⟨hi', hk, hik⟩ ⟨hj', hk', hjk⟩
    exact hG {⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩} (SimpleGraph.is3Clique_triple_iff.2 ⟨hij, hik, hjk⟩))
  refine ⟨⟨a, ⟨ha, by omega⟩⟩, ⟨b, ⟨by omega, by omega⟩⟩, ⟨a + b, ⟨by omega, by omega⟩⟩,
    fun h => (by omega : a ≠ b) (congrArg Subtype.val h), rfl, ?_⟩
  intro x hx y hy hxy hadj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact hxy rfl
    | exact h1 (hR _ _ hadj).1 | exact h1 (hR _ _ hadj).2
    | exact h2 (hR _ _ hadj).1 | exact h2 (hR _ _ hadj).2
    | exact h3 (hR _ _ hadj).1 | exact h3 (hR _ _ hadj).2

/-- FC `erdos_895`: the eventual form of `eighteen`. -/
theorem erdos_895 : type_of% @Erdos895.erdos_895 :=
  Filter.eventually_atTop.2 ⟨18, fun n hn => eighteen n hn⟩

/- Sharpness: `n = 17` fails. -/

/-- The edges `(i, j)`, `i < j`, of a triangle-free graph on `{1, …, 17}` with no independent
`{a, b, a + b}` (CaDiCaL's model of the `n = 17` CNF, `gen_cnf.py 17`). -/
def edges17 : List (ℕ × ℕ) :=
    [(1, 3), (1, 5), (1, 7), (1, 11), (1, 13), (1, 15), (2, 5), (2, 6), (2, 10), (2, 13), (3, 6),
    (3, 8), (3, 10), (3, 12), (3, 17), (4, 7), (4, 10), (4, 11), (4, 12), (4, 13), (5, 9), (5, 12),
    (5, 16), (6, 7), (6, 11), (6, 15), (7, 9), (7, 17), (8, 9), (8, 13), (8, 14), (8, 15), (9, 10),
    (9, 11), (10, 15), (10, 16), (11, 14), (12, 14), (13, 16), (14, 16), (15, 17), (16, 17)]

/-- Adjacency in `edges17`, symmetric by construction. -/
def adj17 (a b : ℕ) : Bool := edges17.contains (min a b, max a b)

theorem adj17_symm (a b : ℕ) : adj17 a b = adj17 b a := by
  simp only [adj17, min_comm, max_comm]

theorem adj17_irrefl : ∀ a < 18, adj17 a a = false := by decide +kernel

theorem adj17_triangleFree :
    ∀ i < 18, ∀ j < 18, ∀ k < 18, adj17 i j = true → adj17 i k = true → adj17 j k = false := by
  decide +kernel

theorem adj17_schur :
    ∀ a < 18, ∀ b < 18, (1 ≤ a ∧ 1 ≤ b ∧ a ≠ b ∧ a + b ≤ 17) →
      (adj17 a b || adj17 a (a + b) || adj17 b (a + b)) = true := by
  decide +kernel

/-- The graph `edges17` on `{1, …, 17}`. -/
def G17 : SimpleGraph (Set.Icc 1 17) where
  Adj x y := adj17 x y = true
  symm := ⟨fun x y h => (adj17_symm y x).trans h⟩
  loopless := ⟨fun x h => by
    rw [adj17_irrefl x (by have := x.2.2; omega)] at h
    exact Bool.false_ne_true h⟩

/-- `18` in `variants.eighteen` can't be lowered: the statement fails for `n = 17`. -/
theorem not_seventeen : ¬ ∀ G : SimpleGraph (Set.Icc 1 17), G.CliqueFree 3 →
    ∃ a b c : Set.Icc 1 17, a ≠ b ∧ (a : ℕ) + (b : ℕ) = c ∧ G.IsIndepSet {a, b, c} := by
  intro h
  obtain ⟨a, b, c, hab, habc, hind⟩ := h G17 (by
    intro s hs
    obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    have hx := x.2.2; have hy := y.2.2; have hz := z.2.2
    have := adj17_triangleFree x (by omega) y (by omega) z (by omega) hxy hxz
    exact Bool.false_ne_true (this.symm.trans hyz))
  have ha := a.2; have hb := b.2
  have hab' : (a : ℕ) ≠ b := fun h => hab (Subtype.ext h)
  have hca : c ≠ a := fun h => by have := congrArg Subtype.val h; simp only [Set.mem_Icc] at hb; omega
  have hcb : c ≠ b := fun h => by have := congrArg Subtype.val h; simp only [Set.mem_Icc] at ha; omega
  have hs := adj17_schur a (by simp only [Set.mem_Icc] at ha; omega) b
    (by simp only [Set.mem_Icc] at hb; omega) ⟨ha.1, hb.1, hab', by have := c.2.2; omega⟩
  rw [habc] at hs
  simp only [Bool.or_eq_true] at hs
  rcases hs with (h1 | h2) | h3
  · exact hind (by simp) (by simp) hab h1
  · exact hind (by simp) (by simp) hca.symm h2
  · exact hind (by simp) (by simp) hcb.symm h3

end ErdosSwarm.Erdos895
