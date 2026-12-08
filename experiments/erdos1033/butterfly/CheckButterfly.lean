import ErdosSwarm

/-!
# Check: Erdős #1033, `erdos_1033` (butterfly blow-up)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1033/butterfly/CheckButterfly.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1033.erdos_1033 :=
  ErdosSwarm.Results.erdos_1033

-- The same statement, written out token for token as in FC 1033.lean.
section Literal

open Filter Finset

namespace Erdos1033

example :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ^ 2 < 4 * #G.edgeFinset →
        ∃ t, G.IsNClique 3 t ∧
          (2 * (Real.sqrt 3 - 1) - ε) * n ≤ ∑ v ∈ t, (G.degree v : ℝ) :=
  ErdosSwarm.Results.erdos_1033

end Erdos1033

end Literal

section Pattern

open Finset ErdosSwarm.Erdos1033.Butterfly

-- The two butterfly triangles `c a b` and `c x y` share `c` (types `0, 1`). Matched parts:
-- `c₀ ~ b₀` (`0 ~ 3`), `c₁ ~ b₁` (`1 ~ 4`), `xᵢ ~ yᵢ` (`5 ~ 9`, …, `8 ~ 12`); unmatched parts
-- of `c`/`b` and of `x`/`y` are not adjacent, nor are parts of the same class.
example : K.Adj 0 2 ∧ K.Adj 0 3 ∧ K.Adj 2 3 ∧ K.Adj 1 4 ∧ K.Adj 0 5 ∧ K.Adj 5 9 := by decide
example : ¬ K.Adj 0 4 ∧ ¬ K.Adj 1 3 ∧ ¬ K.Adj 5 10 ∧ ¬ K.Adj 0 1 ∧ ¬ K.Adj 5 6 := by decide
example : ¬ K.Adj 2 5 ∧ ¬ K.Adj 3 9 ∧ ¬ K.Adj 3 4 := by decide

-- Weights `423, 433, 67, 72` and weighted degrees `1076` (c), `980` (a), `856` (b), `918` (x, y).
example : w 0 = 423 ∧ w 2 = 433 ∧ w 3 = 67 ∧ w 5 = 72 ∧ w 12 = 72 := by decide
example : wdeg K w 0 = 1076 ∧ wdeg K w 2 = 980 ∧ wdeg K w 3 = 856 ∧ wdeg K w 5 = 918 ∧
    wdeg K w 12 = 918 := by decide

-- `1989` vertices per unit, `1978108` edge ends, `1989² = 3956121 < 3956216 = 2 · 1978108`.
example : ∑ i, w i = 1989 := sum_w
example : ∑ s, w s * wdeg K w s = 1978108 := sum_w_wdeg
example : 1989 ^ 2 < 2 * 1978108 := by norm_num

-- The triangles `{c₀, a, b₀}` and `{c₁, x₀, y₀}` attain the bound `2912`.
example : K.Adj 0 2 ∧ K.Adj 0 3 ∧ K.Adj 2 3 ∧
    wdeg K w 0 + wdeg K w 2 + wdeg K w 3 = 2912 := by decide
example : K.Adj 1 5 ∧ K.Adj 1 9 ∧ K.Adj 5 9 ∧
    wdeg K w 1 + wdeg K w 5 + wdeg K w 9 = 2912 := by decide
example : ∀ s t u : Fin 13, K.Adj s t → K.Adj s u → K.Adj t u →
    wdeg K w s + wdeg K w t + wdeg K w u ≤ 2912 := tri_bound

end Pattern

section BlowUp

open Finset ErdosSwarm.Erdos1033.Butterfly

-- `G m` has `1989 m` vertices and `4 |E| = 3956216 m² > (1989 m)²`.
example (m : ℕ) : ∑ s, cs m s = 1989 * m := card_vert m
example (m : ℕ) : 4 * #(G m).edgeFinset = 3956216 * (m * m) := four_mul_card_edgeFinset m
example : (∑ s, cs 2 s) ^ 2 < 4 * #(G 2).edgeFinset := by
  rw [four_mul_card_edgeFinset, card_vert]; norm_num

-- A vertex of type `s` in `G m` has degree `m · wdeg s`; e.g. type `c` has degree `1076 m`.
example (m : ℕ) (v : Fin (∑ s, cs m s)) :
    (G m).degree v = m * wdeg K w (sigmaType (cs m) v) :=
  degree_blow K (sigmaType (cs m)) w m (card_sigmaType (cs m)) v

-- Every triangle of `G m` has degree sum at most `2912 m`.
example (m : ℕ) (t : Finset (Fin (∑ s, cs m s))) (ht : (G m).IsNClique 3 t) :
    ∑ v ∈ t, (G m).degree v ≤ m * 2912 :=
  sum_degree_G_le m t ht

-- `2912 / 1989 < 2(√3 - 1) - 10⁻⁵`, the margin used with `ε = 10⁻⁵`.
example : (2912 : ℝ) < (2 * (Real.sqrt 3 - 1) - 1 / 100000) * 1989 := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end BlowUp

#print axioms ErdosSwarm.Results.erdos_1033
