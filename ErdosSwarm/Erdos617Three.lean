import FormalConjectures.ErdosProblems.«617»
import Mathlib.Tactic.Sat.FromLRAT
import ErdosSwarm.Erdos895

/-!
# Erdős Problem 617, `r = 3`: no balanced `3`-colouring of `K₁₀`

FC `erdos_617.variants.r_eq_3` (Erdős–Gyárfás): every `3`-colouring of the edges of `K₁₀` has
`4` vertices on which some colour is missing. It is proved here by a kernel-checked SAT
refutation.

* `F` is the CNF on the variables `var i j c = 3 * (10 * i + j) + c` ("the edge `{i, j}`,
  `i < j < 10`, has colour `c`"): at least one colour per edge (`aloClauses`), at most one
  (`amoClauses`), every colour on every `4`-set `a < b < c < d` (`balClauses`), and the colours
  along the star of vertex `0` nondecreasing, `colour(0, j) ≤ colour(0, j + 1)` for
  `1 ≤ j ≤ 8` (`monoClauses`).
* `ErdosSwarm/Erdos617/r3.cnf` is the same CNF in DIMACS form (DIMACS variable `var i j c + 1`,
  clauses in the same order; `experiments/erdos617/gen_cnf.py` writes it), and
  `ErdosSwarm/Erdos617/r3.lrat` is CaDiCaL's LRAT refutation of it. The command
  `lrat_fmla_proof` from `ErdosSwarm.Erdos895` (Mathlib's `lrat_proof` machinery) replays it as an
  ordinary proof term that the kernel checks, so no native evaluation is used. `r3Fmla_eq` checks
  (`decide +kernel`) that the CNF it read is `F`.
* `key`: a colouring `col` of the pairs of `{0, …, 9}` by `{0, 1, 2}` that is nondecreasing along
  the star of `0` has a `4`-set missing some colour. Otherwise `n ↦ col (n / 30) (n / 3 % 10) = n % 3`
  would satisfy `F`.
* `of_injective`: the same for a colouring of `Sym2 V` and an injective `g : Fin 10 → V` along
  whose star at `g 0` the colours are nondecreasing.
* `r_eq_3`: label `V` by `Fin 10` and sort the other `9` vertices by the colour of their edge to
  vertex `0` (`Tuple.sort`). Relabelling vertices needs no symmetry-breaking argument.

`not_nine`: the bound is sharp. `K₉` has a balanced `3`-colouring, `col9` (CaDiCaL's model of
`gen_cnf.py 9`), checked by `decide +kernel`.
-/

namespace ErdosSwarm.Erdos617.Three

open Sat

/-- The variable "the edge `{i, j}` (`i < j < 10`) has colour `c` (`c < 3`)". -/
def var (i j c : ℕ) : ℕ := 3 * (10 * i + j) + c

/-- At least one colour per edge `{i, j}`, `i < j < 10`. -/
def aloClauses : List (List Literal) :=
  (List.range 10).flatMap fun i => (List.range' (i + 1) (9 - i)).map fun j =>
    [Literal.pos (var i j 0), Literal.pos (var i j 1), Literal.pos (var i j 2)]

/-- At most one colour per edge `{i, j}`, `i < j < 10`. -/
def amoClauses : List (List Literal) :=
  (List.range 10).flatMap fun i => (List.range' (i + 1) (9 - i)).flatMap fun j =>
    [[Literal.neg (var i j 0), Literal.neg (var i j 1)],
      [Literal.neg (var i j 0), Literal.neg (var i j 2)],
      [Literal.neg (var i j 1), Literal.neg (var i j 2)]]

/-- Every colour `k` on every `4`-set `a < b < c < d < 10`. -/
def balClauses : List (List Literal) :=
  (List.range 10).flatMap fun a => (List.range' (a + 1) (9 - a)).flatMap fun b =>
    (List.range' (b + 1) (9 - b)).flatMap fun c => (List.range' (c + 1) (9 - c)).flatMap fun d =>
      (List.range 3).map fun k =>
        [Literal.pos (var a b k), Literal.pos (var a c k), Literal.pos (var a d k),
          Literal.pos (var b c k), Literal.pos (var b d k), Literal.pos (var c d k)]

/-- `colour(0, j) ≤ colour(0, j + 1)` for `1 ≤ j ≤ 8`. -/
def monoClauses : List (List Literal) :=
  (List.range' 1 8).flatMap fun j =>
    [[Literal.neg (var 0 j 1), Literal.neg (var 0 (j + 1) 0)],
      [Literal.neg (var 0 j 2), Literal.neg (var 0 (j + 1) 0)],
      [Literal.neg (var 0 j 2), Literal.neg (var 0 (j + 1) 1)]]

/-- The CNF: a balanced `3`-colouring of `K₁₀`, nondecreasing along the star of `0`. -/
def F : List (List Literal) := aloClauses ++ amoClauses ++ balClauses ++ monoClauses

/- `r3Fmla` is the CNF of `r3.cnf`, and `r3` its refutation. -/
lrat_fmla_proof r3Fmla r3 (include_str "Erdos617/r3.cnf")
  (include_str "Erdos617/r3.lrat")

/-- The CNF read from `r3.cnf` is `F` (compared clause by clause by the kernel). -/
theorem r3Fmla_eq : @Eq (List (List Literal)) r3Fmla F :=
  Erdos895.listBeq_eq (Erdos895.listBeq_eq Erdos895.litBeq_eq) (by decide +kernel)

/-- `F` is unsatisfiable. -/
theorem F_unsat : Fmla.proof F [] := r3Fmla_eq ▸ r3

theorem mem_three {α : Type} {x a b c : α} (h : x ∈ [a, b, c]) : x = a ∨ x = b ∨ x = c := by
  simpa using h

/-- A colouring `col` of the pairs `i < j` of `{0, …, 9}` by `{0, 1, 2}`, nondecreasing along the
star of `0`, has a `4`-set `a < b < c < d` with no edge of some colour `k < 3`. -/
theorem key (col : ℕ → ℕ → ℕ) (hlt : ∀ i j, col i j < 3)
    (hmono : ∀ j, 1 ≤ j → j ≤ 8 → col 0 j ≤ col 0 (j + 1)) :
    ∃ a b c d k, a < b ∧ b < c ∧ c < d ∧ d < 10 ∧ k < 3 ∧ col a b ≠ k ∧ col a c ≠ k ∧
      col a d ≠ k ∧ col b c ≠ k ∧ col b d ≠ k ∧ col c d ≠ k := by
  by_contra hno
  let v : Valuation := fun n => col (n / 30) (n / 3 % 10) = n % 3
  have hv : ∀ i j c, i < 10 → j < 10 → c < 3 → (v (var i j c) ↔ col i j = c) := by
    intro i j c hi hj hc
    have h1 : (3 * (10 * i + j) + c) / 30 = i := by omega
    have h2 : (3 * (10 * i + j) + c) / 3 % 10 = j := by omega
    have h3 : (3 * (10 * i + j) + c) % 3 = c := by omega
    simp only [v, var, h1, h2, h3]
  have hsat : v.satisfies_fmla F := by
    refine ⟨fun cl hcl => ?_⟩
    have hcl : cl ∈ aloClauses ++ amoClauses ++ balClauses ++ monoClauses := hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    · obtain ⟨i, hi, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hcl
      rw [List.mem_range] at hi
      rw [List.mem_range'_1] at hj
      show ¬ v (var i j 0) → ¬ v (var i j 1) → ¬ v (var i j 2) → False
      rw [hv i j 0 hi (by omega) (by omega), hv i j 1 hi (by omega) (by omega),
        hv i j 2 hi (by omega) (by omega)]
      have := hlt i j
      omega
    · obtain ⟨i, hi, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.1 hcl
      rw [List.mem_range] at hi
      rw [List.mem_range'_1] at hj
      rcases mem_three hcl with rfl | rfl | rfl
      · show v (var i j 0) → v (var i j 1) → False
        rw [hv i j 0 hi (by omega) (by omega), hv i j 1 hi (by omega) (by omega)]
        omega
      · show v (var i j 0) → v (var i j 2) → False
        rw [hv i j 0 hi (by omega) (by omega), hv i j 2 hi (by omega) (by omega)]
        omega
      · show v (var i j 1) → v (var i j 2) → False
        rw [hv i j 1 hi (by omega) (by omega), hv i j 2 hi (by omega) (by omega)]
        omega
    · obtain ⟨a, ha, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨b, hb, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨c, hc, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨d, hd, hcl⟩ := List.mem_flatMap.1 hcl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hcl
      rw [List.mem_range] at ha hk
      rw [List.mem_range'_1] at hb hc hd
      show ¬ v (var a b k) → ¬ v (var a c k) → ¬ v (var a d k) → ¬ v (var b c k) →
        ¬ v (var b d k) → ¬ v (var c d k) → False
      rw [hv a b k (by omega) (by omega) hk, hv a c k (by omega) (by omega) hk,
        hv a d k (by omega) (by omega) hk, hv b c k (by omega) (by omega) hk,
        hv b d k (by omega) (by omega) hk, hv c d k (by omega) (by omega) hk]
      exact fun h1 h2 h3 h4 h5 h6 =>
        hno ⟨a, b, c, d, k, by omega, by omega, by omega, by omega, hk, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨j, hj, hcl⟩ := List.mem_flatMap.1 hcl
      rw [List.mem_range'_1] at hj
      have hm := hmono j (by omega) (by omega)
      rcases mem_three hcl with rfl | rfl | rfl
      · show v (var 0 j 1) → v (var 0 (j + 1) 0) → False
        rw [hv 0 j 1 (by omega) (by omega) (by omega), hv 0 (j + 1) 0 (by omega) (by omega) (by omega)]
        omega
      · show v (var 0 j 2) → v (var 0 (j + 1) 0) → False
        rw [hv 0 j 2 (by omega) (by omega) (by omega), hv 0 (j + 1) 0 (by omega) (by omega) (by omega)]
        omega
      · show v (var 0 j 2) → v (var 0 (j + 1) 1) → False
        rw [hv 0 j 2 (by omega) (by omega) (by omega), hv 0 (j + 1) 1 (by omega) (by omega) (by omega)]
        omega
  exact F_unsat v hsat

/-- A colouring of `Sym2 V` by `Fin 3` and an injective `g : Fin 10 → V` along whose star at `g 0`
the colours are nondecreasing: some `4` vertices miss a colour. -/
theorem of_injective {V : Type} [DecidableEq V] (coloring : Sym2 V → Fin 3) (g : Fin 10 → V)
    (hg : Function.Injective g)
    (hmono : ∀ j (h1 : 1 ≤ j) (h8 : j ≤ 8),
      coloring s(g 0, g ⟨j, by omega⟩) ≤ coloring s(g 0, g ⟨j + 1, by omega⟩)) :
    ∃ (S : Finset V) (k : Fin 3), S.card = 4 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring s(u, v) ≠ k := by
  let col : ℕ → ℕ → ℕ := fun a b =>
    if h : a < 10 ∧ b < 10 then (coloring s(g ⟨a, h.1⟩, g ⟨b, h.2⟩)).val else 0
  have hcol : ∀ x y : Fin 10, col x y = (coloring s(g x, g y)).val := fun x y => by
    simp only [col, dif_pos (And.intro x.isLt y.isLt)]
  obtain ⟨a, b, c, d, k, hab, hbc, hcd, hd, hk, h1, h2, h3, h4, h5, h6⟩ := key col
    (fun i j => by simp only [col]; split <;> omega)
    (fun j h1 h8 => by
      have := hmono j h1 h8
      simp only [col, dif_pos (And.intro (by omega : 0 < 10) (by omega : j < 10)),
        dif_pos (And.intro (by omega : 0 < 10) (by omega : j + 1 < 10))]
      exact this)
  let a' : Fin 10 := ⟨a, by omega⟩
  let b' : Fin 10 := ⟨b, by omega⟩
  let c' : Fin 10 := ⟨c, by omega⟩
  let d' : Fin 10 := ⟨d, by omega⟩
  have hne : ∀ x y : Fin 10, col x y ≠ k → ∀ u v, (u = g x ∧ v = g y ∨ u = g y ∧ v = g x) →
      coloring s(u, v) ≠ ⟨k, hk⟩ := by
    rintro x y hxy u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h
    · exact hxy (by rw [hcol, h])
    · exact hxy (by rw [hcol, Sym2.eq_swap, h])
  refine ⟨{g a', g b', g c', g d'}, ⟨k, hk⟩, ?_, ?_⟩
  · have hg' : ∀ x y : Fin 10, x.val ≠ y.val → g x ≠ g y := fun x y h e =>
      h (congrArg Fin.val (hg e))
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact hg' c' d' (by simp only [c', d']; omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hg' b' c' (by simp only [b', c']; omega), hg' b' d' (by simp only [b', d']; omega)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hg' a' b' (by simp only [a', b']; omega), hg' a' c' (by simp only [a', c']; omega),
        hg' a' d' (by simp only [a', d']; omega)⟩
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | exact hne a' b' h1 _ _ (.inl ⟨rfl, rfl⟩) | exact hne a' b' h1 _ _ (.inr ⟨rfl, rfl⟩)
      | exact hne a' c' h2 _ _ (.inl ⟨rfl, rfl⟩) | exact hne a' c' h2 _ _ (.inr ⟨rfl, rfl⟩)
      | exact hne a' d' h3 _ _ (.inl ⟨rfl, rfl⟩) | exact hne a' d' h3 _ _ (.inr ⟨rfl, rfl⟩)
      | exact hne b' c' h4 _ _ (.inl ⟨rfl, rfl⟩) | exact hne b' c' h4 _ _ (.inr ⟨rfl, rfl⟩)
      | exact hne b' d' h5 _ _ (.inl ⟨rfl, rfl⟩) | exact hne b' d' h5 _ _ (.inr ⟨rfl, rfl⟩)
      | exact hne c' d' h6 _ _ (.inl ⟨rfl, rfl⟩) | exact hne c' d' h6 _ _ (.inr ⟨rfl, rfl⟩)

/-- FC `erdos_617.variants.r_eq_3`: every `3`-colouring of the edges of `K₁₀` has `4` vertices on
which some colour is missing. -/
theorem r_eq_3 : type_of% @Erdos617.erdos_617.variants.r_eq_3 := by
  intro r hr V _ _ hV coloring
  let e : V ≃ Fin 10 := Fintype.equivFinOfCardEq hV
  let f : Fin 9 → Fin 3 := fun j => coloring s(e.symm 0, e.symm j.succ)
  let σ := Tuple.sort f
  have hσ : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let h : Fin 10 → Fin 10 := fun x =>
    if hx : x.val = 0 then 0 else (σ ⟨x.val - 1, by omega⟩).succ
  have hh0 : h 0 = 0 := rfl
  have hhs : ∀ j (hj : 1 ≤ j) (hj' : j < 10), h ⟨j, hj'⟩ = (σ ⟨j - 1, by omega⟩).succ := by
    intro j hj hj'
    simp only [h, dif_neg (by omega : j ≠ 0)]
  have hinj : Function.Injective h := by
    intro x y hxy
    rcases x with ⟨x, hx⟩
    rcases y with ⟨y, hy⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx0 <;> rcases Nat.eq_zero_or_pos y with rfl | hy0
    · rfl
    · rw [hhs y hy0 hy] at hxy
      exact absurd hxy.symm (Fin.succ_ne_zero _)
    · rw [hhs x hx0 hx] at hxy
      exact absurd hxy (Fin.succ_ne_zero _)
    · rw [hhs x hx0 hx, hhs y hy0 hy] at hxy
      have := congrArg Fin.val (σ.injective (Fin.succ_injective _ hxy))
      simp only at this
      exact Fin.ext (by simp only; omega)
  obtain ⟨S, k, hS, hk⟩ := of_injective coloring (fun x => e.symm (h x))
    (e.symm.injective.comp hinj) (fun j h1 h8 => by
      simp only [hh0, hhs j h1 (by omega), hhs (j + 1) (by omega) (by omega)]
      exact hσ (show (⟨j - 1, by omega⟩ : Fin 9) ≤ ⟨j + 1 - 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega)))
  exact ⟨S, k, hS, hk⟩

/- Sharpness: `K₉` has a balanced `3`-colouring. -/

/-- A balanced `3`-colouring of `K₉` (CaDiCaL's model of `gen_cnf.py 9`), as a symmetric matrix. -/
def col9 : Fin 9 → Fin 9 → Fin 3 :=
  ![![0, 1, 0, 2, 2, 0, 0, 0, 1],
    ![1, 0, 2, 1, 0, 2, 0, 2, 1],
    ![0, 2, 0, 0, 1, 2, 0, 1, 0],
    ![2, 1, 0, 0, 2, 1, 1, 0, 0],
    ![2, 0, 1, 2, 0, 1, 0, 1, 2],
    ![0, 2, 2, 1, 1, 0, 1, 0, 2],
    ![0, 0, 0, 1, 0, 1, 0, 2, 2],
    ![0, 2, 1, 0, 1, 0, 2, 0, 2],
    ![1, 1, 0, 0, 2, 2, 2, 2, 0]]

theorem col9_symm : ∀ a b, col9 a b = col9 b a := by decide

theorem col9_balanced : ∀ S : Finset (Fin 9), S.card = 4 → ∀ k : Fin 3,
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ col9 u v = k := by
  decide +kernel

/-- `r = 3` is in FC's `erdos_617.variants.r2` set: `K₉` (`3 ^ 2` vertices) has a `3`-colouring in
which every `4` vertices see all three colours, so `r ^ 2 + 1` in `r_eq_3` is sharp. -/
theorem not_nine : 3 ∈ {r : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V),
    Fintype.card V = r ^ 2 ∧ ∃ (coloring : Sym2 V → Fin r),
      ∀ (S : Finset V), S.card = r + 1 →
        ∀ (k : Fin r), ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ coloring s(u, v) = k} :=
  ⟨Fin 9, inferInstance, inferInstance, by simp, Sym2.lift ⟨col9, col9_symm⟩, fun S hS k => by
    obtain ⟨u, hu, v, hv, huv, h⟩ := col9_balanced S hS k
    exact ⟨u, hu, v, hv, huv, by rw [Sym2.lift_mk]; exact h⟩⟩

end ErdosSwarm.Erdos617.Three
