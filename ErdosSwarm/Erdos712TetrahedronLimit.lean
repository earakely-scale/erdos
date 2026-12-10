import ErdosSwarm.Erdos712Limit
import ErdosSwarm.Erdos712Tetrahedron

/-!
# Erdős Problem 712: the tetrahedron-free triple density has a limit at most `2/3`

The first open case of FC's `Erdos712.erdos_712` is uniformity `r = 3` and clique size `k = 4`
(Turán's tetrahedron problem). The accepted `limit_exists` gives a limit `π ∈ [0, 1]` of
`ex_3(n, K_4^3) / C(n, 3)`. Here we show `π ≤ 2/3`.

The input is a finite counting bound of de Caen type,
`ex_3(n, K_4^3) · 9 ≤ C(n, 2) · (2n - 3)` for every `n`. With `3 · C(n, 3) = (n - 2) · C(n, 2)` it
gives the pointwise ratio bound
`ex_3(n, K_4^3) / C(n, 3) ≤ (2n - 3) / (3(n - 2)) = 2/3 + 1 / (3(n - 2))` for `n ≥ 3`. The right
side tends to `2/3`, so the limit is at most `2/3`.

* `ratio_three_four_le_of_mul_nine_le`, `limit_three_four_le_of_mul_nine_le`: the deduction, from
  the finite bound taken as a hypothesis.
* `ratio_three_four_le`, `limit_three_four_le_two_thirds`: the same with the finite bound
  `cliqueExtremalNumber_three_four_mul_nine_le` proved in `ErdosSwarm.Erdos712Tetrahedron`.

Results.lean is unchanged: FC's main problem asks for the exact density, which is open.
-/

namespace ErdosSwarm.Erdos712

open Filter Topology

/-- `3 · C(n, 3) = (n - 2) · C(n, 2)`, cast to `ℝ`, for `2 ≤ n`. -/
lemma choose_three_mul_three_real {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 3 : ℝ) * 3 = n.choose 2 * ((n : ℝ) - 2) := by
  have h := Nat.choose_succ_right_eq n 2
  have hc : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [← hc]
  exact_mod_cast h

/-- The pointwise ratio bound `ex_3(n, K_4^3) / C(n, 3) ≤ (2n - 3) / (3(n - 2))` for `3 ≤ n`, from
the finite bound `ex_3(n, K_4^3) · 9 ≤ C(n, 2) · (2n - 3)` at `n`. -/
theorem ratio_three_four_le_of_mul_nine_le {n : ℕ} (hn : 3 ≤ n)
    (h : Hypergraph.cliqueExtremalNumber n 3 4 * 9 ≤ n.choose 2 * (2 * n - 3)) :
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 ≤
      (2 * (n : ℝ) - 3) / (3 * ((n : ℝ) - 2)) := by
  set x : ℝ := (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) with hx
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc3 : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have hid := choose_three_mul_three_real (n := n) (by omega)
  have hr : x * 9 ≤ (n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) := by
    have hcast : ((2 * n - 3 : ℕ) : ℝ) = 2 * (n : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hcast, hx]
    exact_mod_cast h
  rw [div_le_div_iff₀ hc3 (by linarith)]
  have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
  calc x * (3 * ((n : ℝ) - 2)) = x * 9 * ((n : ℝ) - 2) / 3 := by ring
    _ ≤ (n.choose 2 : ℝ) * (2 * (n : ℝ) - 3) * ((n : ℝ) - 2) / 3 := by gcongr
    _ = (2 * (n : ℝ) - 3) * ((n.choose 2 : ℝ) * ((n : ℝ) - 2)) / 3 := by ring
    _ = (2 * (n : ℝ) - 3) * (n.choose 3 : ℝ) := by rw [← hid]; ring

/-- `(2n - 3) / (3(n - 2)) → 2/3`. -/
lemma tendsto_two_mul_sub_three_div : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) - 3) / (3 * ((n : ℝ) - 2)))
    atTop (𝓝 (2 / 3)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 3 * ((n : ℝ) - 2)) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ (-2) tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ ↦ 2 / 3 + (3 * ((n : ℝ) - 2))⁻¹) atTop (𝓝 (2 / 3)) := by
    simpa using (tendsto_inv_atTop_zero.comp h1).const_add (2 / 3 : ℝ)
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 2 ≠ 0 := by
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith
    exact this.ne'
  have hne3 : 3 * ((n : ℝ) - 2) ≠ 0 := mul_ne_zero (by norm_num) hne
  rw [eq_div_iff hne3, add_mul, inv_mul_cancel₀ hne3]
  ring

/-- The limit of `ex_3(n, K_4^3) / C(n, 3)` exists and lies in `[0, 2/3]`, from the finite bound
`ex_3(n, K_4^3) · 9 ≤ C(n, 2) · (2n - 3)` for every `n`. -/
theorem limit_three_four_le_of_mul_nine_le
    (h : ∀ n : ℕ, Hypergraph.cliqueExtremalNumber n 3 4 * 9 ≤ n.choose 2 * (2 * n - 3)) :
    ∃ π ∈ Set.Icc (0 : ℝ) (2 / 3),
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        atTop (𝓝 π) := by
  obtain ⟨π, hπ, ht⟩ := limit_exists 3 4
  refine ⟨π, ⟨hπ.1, ?_⟩, ht⟩
  refine le_of_tendsto_of_tendsto ht tendsto_two_mul_sub_three_div ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact ratio_three_four_le_of_mul_nine_le hn (h n)

/-- The pointwise ratio bound `ex_3(n, K_4^3) / C(n, 3) ≤ (2n - 3) / (3(n - 2))` for `3 ≤ n`. -/
theorem ratio_three_four_le {n : ℕ} (hn : 3 ≤ n) :
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 ≤
      (2 * (n : ℝ) - 3) / (3 * ((n : ℝ) - 2)) :=
  ratio_three_four_le_of_mul_nine_le hn (cliqueExtremalNumber_three_four_mul_nine_le n)

/-- The tetrahedron-free triple density: `ex_3(n, K_4^3) / C(n, 3)` tends to a limit in
`[0, 2/3]`. -/
theorem limit_three_four_le_two_thirds :
    ∃ π ∈ Set.Icc (0 : ℝ) (2 / 3),
      Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
        atTop (𝓝 π) :=
  limit_three_four_le_of_mul_nine_le cliqueExtremalNumber_three_four_mul_nine_le

end ErdosSwarm.Erdos712
