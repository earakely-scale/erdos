import ErdosSwarm.Erdos712TetrahedronLimit
import ErdosSwarm.Erdos712CyclicTriples

/-!
# Erdős Problem 712: the tetrahedron-free triple density is at least `5/9`

FC's `Erdos712.erdos_712` asks for the limit `π` of `ex_3(n, K_4^3) / C(n, 3)` (Turán's tetrahedron
problem; Turán conjectured `π = 5/9`). The accepted `limit_three_four_le_two_thirds` gives
`π ∈ [0, 2/3]`. Here the lower end becomes `5/9`, both at every `n` and in the limit.

The input is the accepted balanced cyclic construction `cyclic_triples_le_cliqueExtremalNumber`:
on three classes of size `m`, all transverse triples and all triples with two vertices in one
class and the third in the next class are tetrahedron-free, so
`m³ + 3 · C(m, 2) · m ≤ ex_3(3m, K_4^3)`. Its density `m(5m - 3) / ((3m - 1)(3m - 2))` is at
least `5/9` for `m ≥ 1`, since
`9(m³ + 3 · C(m, 2) · m) - 5 · C(3m, 3) = m(9m - 5)`. The accepted `ratio_succ_le` makes the ratio
antitone from `n = 3` on, so for `n ≥ 3` the ratio at `n` is at least the ratio at `3n`, hence at
least `5/9`. That gives `5 · C(n, 3) ≤ 9 · ex_3(n, K_4^3)` for every `n` (for `n < 3` the left
side is `0`), and the limit lies in `[5/9, 2/3]`.

* `ratio_le_of_le`: the antitone ratio, `ex(N)/C(N, r) ≤ ex(n)/C(n, r)` for `r ≤ n ≤ N`.
* `five_mul_choose_le_cyclic`: `5 · C(3m, 3) ≤ 9(m³ + 3 · C(m, 2) · m)` for `m ≥ 1`.
* `ratio_three_four_ge_of_cyclic`, `five_mul_choose_three_le_of_cyclic`,
  `limit_three_four_mem_Icc_of_cyclic`: the deduction, from the construction taken as a hypothesis.
* `ratio_three_four_ge`, `five_mul_choose_three_le_cliqueExtremalNumber`,
  `limit_three_four_mem_Icc`: the same results with the construction plugged in.

Results.lean is unchanged: the exact density is open.
-/

namespace ErdosSwarm.Erdos712

open Filter Topology

/-- From `n = r` on, the ratio is antitone: `ex(N) / C(N, r) ≤ ex(n) / C(n, r)` for
`r ≤ n ≤ N`. -/
theorem ratio_le_of_le {n N r : ℕ} (k : ℕ) (hr : r ≤ n) (hN : n ≤ N) :
    (Hypergraph.cliqueExtremalNumber N r k : ℝ) / N.choose r ≤
      (Hypergraph.cliqueExtremalNumber n r k : ℝ) / n.choose r := by
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hnN ih => exact (ratio_succ_le k (hr.trans hnN)).trans ih

/-- The balanced cyclic family has at least `5/9` of all triples:
`5 · C(3m, 3) ≤ 9(m³ + 3 · C(m, 2) · m)` for `m ≥ 1`. -/
lemma five_mul_choose_le_cyclic {m : ℕ} (hm : 1 ≤ m) :
    5 * ((3 * m).choose 3 : ℝ) ≤ 9 * ((m ^ 3 + 3 * m.choose 2 * m : ℕ) : ℝ) := by
  have h3 := choose_three_mul_three_real (n := 3 * m) (by omega)
  rw [Nat.cast_choose_two] at h3
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hc : ((3 * m).choose 3 : ℝ) = 3 * m * (3 * m - 1) * (3 * m - 2) / 6 := by
    push_cast at h3
    linarith
  rw [hc]
  push_cast [Nat.cast_choose_two]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m) (by linarith : (0 : ℝ) ≤ 9 * m - 5)]

/-- For `n ≥ 3`, the cyclic construction at `3n` and the antitone ratio give
`5/9 ≤ ex_3(n, K_4^3) / C(n, 3)`. -/
theorem ratio_three_four_ge_of_cyclic
    (hcyc : ∀ m : ℕ, m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3 * m) 3 4)
    {n : ℕ} (hn : 3 ≤ n) :
    5 / 9 ≤ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 := by
  have hc : (0 : ℝ) < ((3 * n).choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  refine le_trans ?_ (ratio_le_of_le 4 hn (by omega : n ≤ 3 * n))
  rw [le_div_iff₀ hc]
  have h1 := five_mul_choose_le_cyclic (m := n) (by omega)
  have h2 : ((n ^ 3 + 3 * n.choose 2 * n : ℕ) : ℝ) ≤
      Hypergraph.cliqueExtremalNumber (3 * n) 3 4 := by
    exact_mod_cast hcyc n
  linarith

/-- `5 · C(n, 3) ≤ 9 · ex_3(n, K_4^3)` for every `n`, from the cyclic construction. -/
theorem five_mul_choose_three_le_of_cyclic
    (hcyc : ∀ m : ℕ, m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3 * m) 3 4)
    (n : ℕ) : 5 * n.choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  rcases lt_or_ge n 3 with hn | hn
  · simp [Nat.choose_eq_zero_of_lt hn]
  · have hc : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
    have h := ratio_three_four_ge_of_cyclic hcyc hn
    rw [le_div_iff₀ hc] at h
    have h' : ((5 * n.choose 3 : ℕ) : ℝ) ≤
        ((9 * Hypergraph.cliqueExtremalNumber n 3 4 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h'

/-- The limit of `ex_3(n, K_4^3) / C(n, 3)` exists and lies in `[5/9, 2/3]`, from the cyclic
construction. -/
theorem limit_three_four_mem_Icc_of_cyclic
    (hcyc : ∀ m : ℕ, m ^ 3 + 3 * m.choose 2 * m ≤ Hypergraph.cliqueExtremalNumber (3 * m) 3 4) :
    ∃ π ∈ Set.Icc (5 / 9 : ℝ) (2 / 3),
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        atTop (𝓝 π) := by
  obtain ⟨π, hπ, ht⟩ := limit_three_four_le_two_thirds
  refine ⟨π, ⟨?_, hπ.2⟩, ht⟩
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact ratio_three_four_ge_of_cyclic hcyc hn

/-- `5/9 ≤ ex_3(n, K_4^3) / C(n, 3)` for every `n ≥ 3`. -/
theorem ratio_three_four_ge {n : ℕ} (hn : 3 ≤ n) :
    5 / 9 ≤ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 :=
  ratio_three_four_ge_of_cyclic cyclic_triples_le_cliqueExtremalNumber hn

/-- `5 · C(n, 3) ≤ 9 · ex_3(n, K_4^3)` for every `n`. -/
theorem five_mul_choose_three_le_cliqueExtremalNumber (n : ℕ) :
    5 * n.choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber n 3 4 :=
  five_mul_choose_three_le_of_cyclic cyclic_triples_le_cliqueExtremalNumber n

/-- The limit of `ex_3(n, K_4^3) / C(n, 3)` exists and lies in `[5/9, 2/3]`. -/
theorem limit_three_four_mem_Icc :
    ∃ π ∈ Set.Icc (5 / 9 : ℝ) (2 / 3),
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        atTop (𝓝 π) :=
  limit_three_four_mem_Icc_of_cyclic cyclic_triples_le_cliqueExtremalNumber

end ErdosSwarm.Erdos712
