import ErdosSwarm.Erdos530Gap96.Energy

/-!
# The charge inequality (9) from (10) for the 24/25 plan (brief W5b of `Erdos530Gap96/PLAN.md`)

`upper-deletion-sharper/NOTES.md` §4, proof of Lemma 4. On the mesh `1/12` the kernel is
`w_d = W(d/12) = [(72 − |d|)₊ + 1728·[d = 0]]/576` (`gridW_eq`). The broad tent counts the
common rows of two integer windows of length `72` (`box96_gram`), and the narrow tent is the
diagonal, so the matrix `G_{jk} = w_{j−k}` on the nodes `0 ≤ j, k ≤ n` is positive
semidefinite for every `n` (`gridForm_self_nonneg`).

For a centre `i` and charges `c` with `(Gc)_j + (25/4) w_{j−i} ≥ 1` at every node, expanding
`(u − c)ᵀ G (u − c) ≥ 0` for a nonnegative mass vector `u` gives

`uᵀGu + (25/2) Σ_j w_{j−i} u_j ≥ 2 Σ_j u_j − cᵀGc`              (`charge_inequality`),

and with `cᵀGc ≤ n/12 − 2 − 1/50` this is the grid form of (9) (`charge_inequality_of_energy`).
The certificate that supplies `c`, the rounding (W5a) and cut stretching (W5e) are separate briefs.
-/

namespace ErdosSwarm.Erdos530Gap96

open Finset

/- ## The grid kernel -/

/-- The number of common rows of two integer windows of length `m` whose starts differ by
`d`. -/
noncomputable def box96 (m : ℕ) (d : ℤ) : ℝ := max 0 ((m : ℝ) - |(d : ℝ)|)

/-- The grid weight `w_d = W(d/12)`. -/
noncomputable def gridW (d : ℤ) : ℝ := W96 ((d : ℝ) / 12)

/-- The grid form `Σ_{0 ≤ j, k ≤ n} x_j y_k w_{j−k}`. -/
noncomputable def gridForm (n : ℕ) (x y : ℤ → ℝ) : ℝ :=
  ∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n, x j * y k * gridW (j - k)

/-- The potential `(Gc)_j = Σ_{0 ≤ k ≤ n} w_{j−k} c_k`. -/
noncomputable def gridPot (n : ℕ) (c : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ Icc (0 : ℤ) n, gridW (j - k) * c k

/-- `576 w_d = (72 − |d|)₊ + 1728·[d = 0]`. -/
theorem gridW_eq (d : ℤ) : 576 * gridW d = box96 72 d + if d = 0 then 1728 else 0 := by
  unfold gridW W96 tent box96
  rw [Nat.cast_ofNat, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have e1 : |(d : ℝ)| / 12 / (1 / 12) = |(d : ℝ)| := by field_simp
  have e2 : |(d : ℝ)| / 12 / 6 = |(d : ℝ)| / 72 := by field_simp; ring
  rw [e1, e2]
  by_cases hd : d = 0
  · subst hd
    norm_num
  · have h1 : 1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
    rw [if_neg hd, max_eq_left (by linarith : 1 - |(d : ℝ)| ≤ 0)]
    rcases le_total |(d : ℝ)| 72 with h | h
    · have h2 : |(d : ℝ)| / 72 ≤ 1 := (div_le_one (by norm_num)).mpr h
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - |(d : ℝ)| / 72),
        max_eq_right (by linarith : (0 : ℝ) ≤ 72 - |(d : ℝ)|)]
      ring
    · have h2 : 1 ≤ |(d : ℝ)| / 72 := (one_le_div (by norm_num)).mpr h
      rw [max_eq_left (by linarith : 1 - |(d : ℝ)| / 72 ≤ 0),
        max_eq_left (by linarith : 72 - |(d : ℝ)| ≤ 0)]
      ring

theorem gridW_neg (d : ℤ) : gridW (-d) = gridW d := by
  unfold gridW
  rw [Int.cast_neg, neg_div, W96_neg]

/- ## Positive semidefiniteness -/

/-- A broad tent is the Gram matrix of the windows of its length, on the nodes `0, …, n`. -/
theorem box96_gram (n m : ℕ) (x : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n, x j * x k * box96 m (j - k) =
      ∑ r ∈ Icc (0 : ℤ) (n + m),
        (∑ j ∈ Icc (0 : ℤ) n, if j ≤ r ∧ r < j + m then x j else 0) ^ 2 := by
  symm
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hset : (Icc (0 : ℤ) (n + m)).filter
      (fun r => (j ≤ r ∧ r < j + m) ∧ (k ≤ r ∧ r < k + m)) = Ico (max j k) (min j k + m) := by
    ext r
    simp only [mem_filter, mem_Icc, mem_Ico]
    have := mem_Icc.mp hj
    have := mem_Icc.mp hk
    omega
  have hcast : (((min j k + m - max j k).toNat : ℕ) : ℝ) = box96 m (j - k) := by
    have h : (((min j k + m - max j k).toNat : ℕ) : ℤ) = max 0 ((m : ℤ) - |j - k|) := by
      rcases le_total j k with h | h
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    unfold box96
    exact_mod_cast h
  calc ∑ r ∈ Icc (0 : ℤ) (n + m),
        (if j ≤ r ∧ r < j + m then x j else 0) * (if k ≤ r ∧ r < k + m then x k else 0)
      = ∑ r ∈ Icc (0 : ℤ) (n + m),
          if (j ≤ r ∧ r < j + m) ∧ (k ≤ r ∧ r < k + m) then x j * x k else 0 := by
        refine sum_congr rfl fun r _ => ?_
        by_cases h1 : j ≤ r ∧ r < j + m <;> by_cases h2 : k ≤ r ∧ r < k + m <;> simp [h1, h2]
    _ = _ := by
        rw [← sum_filter, sum_const, hset, Int.card_Ico, nsmul_eq_mul, hcast]
        ring

/-- `G` is positive semidefinite: `576 G` is the window Gram matrix plus `1728` times the
identity. -/
theorem gridForm_self_nonneg (n : ℕ) (x : ℤ → ℝ) : 0 ≤ gridForm n x x := by
  have hB : 0 ≤ ∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n, x j * x k * box96 72 (j - k) := by
    rw [box96_gram]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hD : ∀ j ∈ Icc (0 : ℤ) n,
      ∑ k ∈ Icc (0 : ℤ) n, x j * x k * (if j - k = 0 then (1728 : ℝ) else 0) = 1728 * x j ^ 2 := by
    intro j hj
    simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, if_pos hj]
    ring
  have key : 576 * gridForm n x x =
      (∑ j ∈ Icc (0 : ℤ) n, ∑ k ∈ Icc (0 : ℤ) n, x j * x k * box96 72 (j - k)) +
        ∑ j ∈ Icc (0 : ℤ) n, 1728 * x j ^ 2 := by
    rw [← sum_congr rfl hD, ← sum_add_distrib]
    unfold gridForm
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    linear_combination x j * x k * gridW_eq (j - k)
  have hsq : 0 ≤ ∑ j ∈ Icc (0 : ℤ) n, 1728 * x j ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  linarith

/- ## The charge inequality -/

/-- **W5b.** The charge inequality: for a centre `i` and charges `c` with
`(Gc)_j + (25/4) w_{j−i} ≥ 1` at every node `0 ≤ j ≤ n`, every nonnegative mass vector `u`
satisfies `uᵀGu + (25/2) Σ_j w_{j−i} u_j ≥ 2 Σ_j u_j − cᵀGc`. -/
theorem charge_inequality (n : ℕ) (i : ℤ) (c u : ℤ → ℝ)
    (hu : ∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j)
    (hpot : ∀ j ∈ Icc (0 : ℤ) n, 1 ≤ gridPot n c j + 25 / 4 * gridW (j - i)) :
    2 * ∑ j ∈ Icc (0 : ℤ) n, u j - gridForm n c c ≤
      gridForm n u u + 25 / 2 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j := by
  set J := Icc (0 : ℤ) n with hJ
  have hpsd := gridForm_self_nonneg n (fun j => u j - c j)
  have huc : gridForm n u c = ∑ j ∈ J, u j * gridPot n c j := by
    unfold gridForm
    refine sum_congr rfl fun j _ => ?_
    unfold gridPot
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hcu : gridForm n c u = gridForm n u c := by
    unfold gridForm
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [← gridW_neg (j - k), neg_sub]
    ring
  have hexp : gridForm n (fun j => u j - c j) (fun j => u j - c j) =
      gridForm n u u - gridForm n u c - gridForm n c u + gridForm n c c := by
    unfold gridForm
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have hpt : ∑ j ∈ J, (u j - 25 / 4 * (gridW (j - i) * u j)) ≤ ∑ j ∈ J, u j * gridPot n c j := by
    refine sum_le_sum fun j hj => ?_
    have := mul_le_mul_of_nonneg_left (hpot j hj) (hu j hj)
    linarith
  rw [sum_sub_distrib, ← mul_sum] at hpt
  rw [hexp, hcu, huc] at hpsd
  linarith

/-- The grid form of (9): with `cᵀGc ≤ n/12 − 2 − 1/50` (the second inequality of (10)),
`uᵀGu + (25/2) Σ_j w_{j−i} u_j ≥ 2 Σ_j u_j − n/12 + 2 + 1/50`. -/
theorem charge_inequality_of_energy (n : ℕ) (i : ℤ) (c u : ℤ → ℝ)
    (hu : ∀ j ∈ Icc (0 : ℤ) n, 0 ≤ u j)
    (hpot : ∀ j ∈ Icc (0 : ℤ) n, 1 ≤ gridPot n c j + 25 / 4 * gridW (j - i))
    (henergy : gridForm n c c ≤ n / 12 - 2 - 1 / 50) :
    2 * ∑ j ∈ Icc (0 : ℤ) n, u j - n / 12 + 2 + 1 / 50 ≤
      gridForm n u u + 25 / 2 * ∑ j ∈ Icc (0 : ℤ) n, gridW (j - i) * u j := by
  have := charge_inequality n i c u hu hpot
  linarith

end ErdosSwarm.Erdos530Gap96
