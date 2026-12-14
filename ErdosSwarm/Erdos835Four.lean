import FormalConjectures.ErdosProblems.«835»
import Mathlib.Tactic.Sat.FromLRAT
import ErdosSwarm.Erdos835Johnson

/-!
# Erdős Problem 835: `J(8, 4)` is not `5`-colourable

FC's `johnsonGraph_2k_k_chromaticNumber_known_cases` (`k + 1 < χ(J(2k, k))` for `3 ≤ k ≤ 8`) is
`sorry` upstream. `ErdosSwarm.Erdos835.johnson_chromaticNumber_odd` (Johnson's bound) covers odd
`k`; Johnson's bound only gives `5 ≤ χ(J(8, 4))` (`70 / 14`). Here `four` proves the case
`k = 4`, `5 < χ(J(8, 4))`, by a kernel-checked SAT refutation, and `of_six_eight` reduces the
FC statement to the cases `k = 6` and `k = 8`.

* `verts` lists the `70` vertices of `J(8, 4)` (the `4`-subsets of `Fin 8`, in lexicographic
  order). `F84` is the CNF on the variables `5 * i + c` ("vertex `i` has colour `c`"): one
  clause "some colour" per vertex (`aloClauses`), then for each adjacent pair `i < j` and each
  colour `c` one clause "not both colour `c`" (`edgeClauses`).
* `ErdosSwarm/Erdos835/j84.cnf` is the same CNF in DIMACS form (DIMACS variable `5 * i + c + 1`,
  clauses in the same order; `experiments/erdos835/even/gen_cnf.py 8 4 5` writes it), and
  `ErdosSwarm/Erdos835/j84.lrat` is CaDiCaL's LRAT refutation of it. Mathlib's `lrat_proof`
  machinery replays the refutation as an ordinary proof term that the kernel checks, so no native
  evaluation is used. `j84Fmla_eq` checks (`decide +kernel`) that the CNF it read is `F84`.
* `not_colorable`: a `5`-colouring `C` of `J(8, 4)` gives the valuation
  `n ↦ C (vert (n / 5)) = n % 5`, which would satisfy `F84`.

`chromaticNumber_eq`: the bound is sharp, `χ(J(8, 4)) = 6`. `col6` (CaDiCaL's model of
`gen_cnf.py 8 4 6`) is a proper `6`-colouring by index (`col6_valid`, `decide +kernel`), and every
`4`-subset of `Fin 8` is some `S i` (`exists_index`).
-/

namespace ErdosSwarm.Erdos835.Four

open Sat Finset SimpleGraph

/-- The `4`-subsets of `Fin 8` in lexicographic order. -/
def verts : List (List (Fin 8)) :=
  [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 2, 7], [0, 1, 3, 4],
    [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 3, 7], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 4, 7],
    [0, 1, 5, 6], [0, 1, 5, 7], [0, 1, 6, 7], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6],
    [0, 2, 3, 7], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 4, 7], [0, 2, 5, 6], [0, 2, 5, 7],
    [0, 2, 6, 7], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 4, 7], [0, 3, 5, 6], [0, 3, 5, 7],
    [0, 3, 6, 7], [0, 4, 5, 6], [0, 4, 5, 7], [0, 4, 6, 7], [0, 5, 6, 7], [1, 2, 3, 4],
    [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 3, 7], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 4, 7],
    [1, 2, 5, 6], [1, 2, 5, 7], [1, 2, 6, 7], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 4, 7],
    [1, 3, 5, 6], [1, 3, 5, 7], [1, 3, 6, 7], [1, 4, 5, 6], [1, 4, 5, 7], [1, 4, 6, 7],
    [1, 5, 6, 7], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3, 4, 7], [2, 3, 5, 6], [2, 3, 5, 7],
    [2, 3, 6, 7], [2, 4, 5, 6], [2, 4, 5, 7], [2, 4, 6, 7], [2, 5, 6, 7], [3, 4, 5, 6],
    [3, 4, 5, 7], [3, 4, 6, 7], [3, 5, 6, 7], [4, 5, 6, 7]]

/-- The `i`-th vertex as a finset (`{0, 1, 2, 3}` for `i ≥ 70`). -/
def S (i : ℕ) : Finset (Fin 8) := (verts.getD i [0, 1, 2, 3]).toFinset

theorem card_S_lt : ∀ i < 70, #(S i) = 4 := by decide +kernel

theorem card_S (i : ℕ) : #(S i) = 4 := by
  by_cases h : i < 70
  · exact card_S_lt i h
  · rw [S, List.getD_eq_default _ _ (by simp only [verts, List.length_cons, List.length_nil]; omega)]
    decide

/-- The `i`-th vertex of `J(8, 4)`. -/
def vert (i : ℕ) : {s : Finset (Fin (2 * 4)) // #s = 4} := ⟨S i, card_S i⟩

/-- Adjacency of the `i`-th and `j`-th vertices in `J(8, 4)`. -/
def adjB (i j : ℕ) : Bool := decide (#(S i ∩ S j) + 1 = 4)

/-- One clause per vertex: it has one of the colours `0, …, 4`. -/
def aloClauses : List (List Literal) :=
  (List.range 70).map fun i => (List.range 5).map fun c => Literal.pos (5 * i + c)

/-- One clause per adjacent pair `i < j` and colour `c`: not both have colour `c`. -/
def edgeClauses : List (List Literal) :=
  (List.range 70).flatMap fun i =>
    (List.range' (i + 1) (69 - i)).flatMap fun j =>
      if adjB i j then (List.range 5).map fun c => [Literal.neg (5 * i + c), Literal.neg (5 * j + c)]
      else []

/-- The CNF "`J(8, 4)` has a proper `5`-colouring". -/
def F84 : List (List Literal) := aloClauses ++ edgeClauses

open Lean Elab Command Term in
/-- `lrat_fmla_proof F h cnf lrat` reads a DIMACS CNF and an LRAT refutation of it with the
machinery of Mathlib's `lrat_proof` (`Mathlib.Tactic.Sat.fromLRATAux`, which builds an ordinary
proof term for the kernel to check). It adds `F : Sat.Fmla`, the CNF as `lrat_proof` reads it, and
`h : Sat.Fmla.proof F []`. (`lrat_proof` itself only exports the reified propositional statement.)
Same command as in `ErdosSwarm.Erdos895`. -/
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

/- `j84Fmla` is the CNF of `j84.cnf`, and `j84` its refutation. -/
lrat_fmla_proof j84Fmla j84 (include_str "Erdos835/j84.cnf") (include_str "Erdos835/j84.lrat")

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

/-- The CNF read from `j84.cnf` is `F84` (compared clause by clause by the kernel). -/
theorem j84Fmla_eq : @Eq (List (List Literal)) j84Fmla F84 :=
  listBeq_eq (listBeq_eq litBeq_eq) (by decide +kernel)

/-- `F84` is unsatisfiable. -/
theorem F84_unsat : Fmla.proof F84 [] := j84Fmla_eq ▸ j84

/-- A clause is satisfied once one of its literals is true. -/
theorem satisfies_of_mem {v : Valuation} : ∀ {c : List Literal} {l : Literal}, l ∈ c →
    ¬ v.neg l → v.satisfies c
  | _ :: _, _, .head _, hl => fun h => absurd h hl
  | _ :: _, _, .tail _ hm, hl => fun _ => satisfies_of_mem hm hl

/-- `J(8, 4)` has no proper `5`-colouring. -/
theorem not_colorable : ¬ J(2 * 4, 4).Colorable 5 := by
  rintro ⟨C⟩
  let v : Valuation := fun n => (C (vert (n / 5)) : ℕ) = n % 5
  have hv : ∀ i c, c < 5 → (v (5 * i + c) ↔ (C (vert i) : ℕ) = c) := by
    intro i c hc
    have h1 : (5 * i + c) / 5 = i := by omega
    have h2 : (5 * i + c) % 5 = c := by omega
    simp only [v, h1, h2]
  refine F84_unsat v ⟨fun cl hcl => ?_⟩
  rcases List.mem_append.1 hcl with hcl | hcl
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hcl
    have hc := (C (vert i)).2
    refine satisfies_of_mem (l := Literal.pos (5 * i + (C (vert i) : ℕ)))
      (List.mem_map.2 ⟨_, List.mem_range.2 hc, rfl⟩) ?_
    exact fun h => h ((hv i _ hc).2 rfl)
  · obtain ⟨i, -, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨j, -, hcl⟩ := List.mem_flatMap.1 hcl
    by_cases hij : adjB i j = true
    · rw [if_pos hij] at hcl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
      rw [List.mem_range] at hc
      show v (5 * i + c) → v (5 * j + c) → False
      rw [hv i c hc, hv j c hc]
      intro hi hj
      have h' : #(S i ∩ S j) + 1 = 4 := of_decide_eq_true hij
      have hadj : J(2 * 4, 4).Adj (vert i) (vert j) := h'
      exact C.valid hadj (Fin.ext (hi.trans hj.symm))
    · rw [if_neg hij] at hcl
      exact absurd hcl List.not_mem_nil

/-- `k = 4` in FC's `johnsonGraph_2k_k_chromaticNumber_known_cases`: `χ(J(8, 4)) > 5`. -/
theorem four : J(2 * 4, 4).chromaticNumber > 4 + 1 :=
  lt_of_not_ge fun h => not_colorable (chromaticNumber_le_iff_colorable.1 h)

/-- FC's `johnsonGraph_2k_k_chromaticNumber_known_cases` follows from its cases `k = 6` and
`k = 8`: `k = 3, 5, 7` are `ErdosSwarm.Erdos835.johnson_chromaticNumber_odd`, and `k = 4` is
`four`. -/
theorem of_six_eight (h6 : J(2 * 6, 6).chromaticNumber > 6 + 1)
    (h8 : J(2 * 8, 8).chromaticNumber > 8 + 1) :
    type_of% @Erdos835.johnsonGraph_2k_k_chromaticNumber_known_cases := by
  intro k hk hk'
  interval_cases k
  · exact_mod_cast ErdosSwarm.Erdos835.johnson_chromaticNumber_odd 3 (by norm_num) (by decide)
  · exact four
  · exact_mod_cast ErdosSwarm.Erdos835.johnson_chromaticNumber_odd 5 (by norm_num) (by decide)
  · exact h6
  · exact_mod_cast ErdosSwarm.Erdos835.johnson_chromaticNumber_odd 7 (by norm_num) (by decide)
  · exact h8

/- Sharpness: `J(8, 4)` is `6`-colourable. -/

/-- A proper `6`-colouring of `J(8, 4)`: vertex `i` of `verts` gets colour `col6[i]` (CaDiCaL's
model of `gen_cnf.py 8 4 6`). -/
def col6 : List (Fin 6) :=
  [4, 0, 1, 3, 2, 2, 3, 0, 1, 5, 4, 3, 2, 0, 5, 3, 2, 1, 0, 4, 2, 1, 5, 3, 4, 0, 5, 4, 4, 5, 2, 3,
    2, 0, 1, 1, 0, 2, 3, 3, 5, 4, 4, 5, 0, 4, 3, 0, 5, 2, 4, 0, 1, 2, 3, 5, 4, 2, 3, 1, 5, 1, 0, 3,
    2, 2, 3, 1, 0, 4]

theorem col6_valid :
    ∀ i < 70, ∀ j < 70, adjB i j = true → col6.getD i 0 ≠ col6.getD j 0 := by
  decide +kernel

/-- Every `4`-subset of `Fin 8` is in `verts`. -/
theorem exists_index : ∀ s : Finset (Fin 8), #s = 4 → ∃ i < 70, S i = s := by
  decide +kernel

/-- `J(8, 4)` is `6`-colourable. -/
theorem colorable_six : J(2 * 4, 4).Colorable 6 := by
  have h : ∀ s : {s : Finset (Fin (2 * 4)) // #s = 4}, ∃ i < 70, S i = s.1 :=
    fun s => exists_index s.1 s.2
  choose idx hidx hS using h
  refine ⟨Coloring.mk (fun s => col6.getD (idx s) 0) fun {s t} hst => ?_⟩
  refine col6_valid _ (hidx s) _ (hidx t) (decide_eq_true ?_)
  rw [hS s, hS t]
  exact hst

/-- `χ(J(8, 4)) = 6`: `four` is sharp. -/
theorem chromaticNumber_eq : J(2 * 4, 4).chromaticNumber = 6 :=
  le_antisymm (chromaticNumber_le_iff_colorable.2 colorable_six) (Order.add_one_le_of_lt four)

end ErdosSwarm.Erdos835.Four
