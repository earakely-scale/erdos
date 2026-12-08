import ErdosSwarm

/-!
# Check: Erdős #1033, `erdos_1033.variants.erdos_laskar` (butterfly blow-up plus isolated vertices)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1033/erdos_laskar/CheckErdosLaskar.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1033.erdos_1033.variants.erdos_laskar :=
  ErdosSwarm.Results.erdos_1033_variants_erdos_laskar

-- The same statement, written out token for token as in FC 1033.lean.
section Literal

open Filter Finset

namespace Erdos1033

open scoped Classical in
example :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ G : SimpleGraph (Fin n), n ^ 2 < 4 * #G.edgeFinset ∧
      ∀ t, G.IsNClique 3 t → ∑ v ∈ t, (G.degree v : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * n + C :=
  ErdosSwarm.Results.erdos_1033_variants_erdos_laskar

end Erdos1033

end Literal

section Pattern

open Finset ErdosSwarm.Erdos1033.Butterfly ErdosSwarm.Erdos1033.Laskar

-- `K14` is the butterfly pattern on types `0–12` plus the isolated type `13`.
example : K14.Adj 0 2 ∧ K14.Adj 0 3 ∧ K14.Adj 2 3 ∧ K14.Adj 1 4 ∧ K14.Adj 0 5 ∧
    K14.Adj 5 9 ∧ K14.Adj 0 12 := by decide
example : ∀ s : Fin 14, ¬ K14.Adj s 13 ∧ ¬ K14.Adj 13 s := by decide

-- Weights `423, 433, 67, 72` on the pattern types and `0` on type `13`, with `Σ w = 1989`.
example : w14 0 = 423 ∧ w14 2 = 433 ∧ w14 3 = 67 ∧ w14 5 = 72 ∧ w14 12 = 72 ∧ w14 13 = 0 := by
  decide
example : ∑ i, w14 i = 1989 := sum_w14

-- Weighted degrees `1076` (c), `980` (a), `856` (b), `918` (x, y) and `0` (isolated type);
-- `1978108` edge ends per unit.
example : wdeg K14 w14 0 = 1076 ∧ wdeg K14 w14 2 = 980 ∧ wdeg K14 w14 3 = 856 ∧
    wdeg K14 w14 5 = 918 ∧ wdeg K14 w14 13 = 0 := by decide
example : ∑ s, w14 s * wdeg K14 w14 s = 1978108 := sum_w14_wdeg

-- Every triangle has weighted degree sum at most `2912`, and `{c₀, a, b₀}` attains it.
example : ∀ s t u : Fin 14, K14.Adj s t → K14.Adj s u → K14.Adj t u →
    wdeg K14 w14 s + wdeg K14 w14 t + wdeg K14 w14 u ≤ 2912 := tri_bound14
example : wdeg K14 w14 0 + wdeg K14 w14 2 + wdeg K14 w14 3 = 2912 := by decide

end Pattern

section BlowUp

open Finset ErdosSwarm.Erdos1033.Butterfly ErdosSwarm.Erdos1033.Laskar

-- Class sizes `w s * m` and `r` add up to `n = 1989 m + r`.
example (m r : ℕ) : ∑ s, cs m r s = 1989 * m + r := sum_cs m r
example (m r : ℕ) : cs m r 13 = r ∧ cs m r 0 = 423 * m := by simp [ErdosSwarm.Erdos1033.Laskar.cs, w14]

-- The isolated class leaves degrees unchanged: `4 |E| = 3956216 m²` for every `r`.
example (m r : ℕ) : 4 * #(blow K14 (τ m r)).edgeFinset = 3956216 * (m * m) :=
  four_mul_card_edgeFinset m r

-- Every triangle has degree sum at most `2912 m`.
example (m r : ℕ) (t : Finset (Fin (1989 * m + r))) (ht : (blow K14 (τ m r)).IsNClique 3 t) :
    ∑ v ∈ t, (blow K14 (τ m r)).degree v ≤ 2912 * m :=
  sum_degree_le m r t ht

-- The edge inequality at the extreme `m = 100000`, `r = 1988`, and in general.
example : (1989 * 100000 + 1988) ^ 2 < 3956216 * (100000 * 100000) := by norm_num
example (m r : ℕ) (hm : 100000 ≤ m) (hr : r < 1989) :
    (1989 * m + r) ^ 2 < 3956216 * (m * m) := edge_count_lt m r hm hr

-- `2912 ≤ 2(√3 - 1) · 1989`, the margin used with `C = 0`.
example : (2912 : ℝ) ≤ 2 * (Real.sqrt 3 - 1) * 1989 := by
  have hs3 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end BlowUp

#print axioms ErdosSwarm.Results.erdos_1033_variants_erdos_laskar
