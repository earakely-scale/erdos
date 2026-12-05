import ErdosSwarm.Erdos530Gap75.SeedLower
import ErdosSwarm.Erdos530Gap78.GridBox

/-!
# The seven-box witness inequality for the 74/75 grid (brief A3b-3, real side)

On the mesh `1/16` the kernel (1) of the note is `4` on the diagonal (the narrow tent) plus
seven broad tents, and the broad tent of width `16h` counts the common rows of two integer
windows of length `16h`. So the broad part `M = G − 4·Id` of the grid matrix is positive
semidefinite (`broad_gram_nonneg`), and for every vector `v` on the nodes, every level `λ ≥ 0`
and every nonnegative mass `u` of total at least `A`

`uᵀGu + 2Zᵀu ≥ 2Aλ − vᵀMv − (1/4) Σ_j (λ − (Mv)_j − Z_j)₊²`    (`witness_lower`).

This is inequality (1) of `experiments/erdos530/grid-certificate-75/NOTES.md`.
`grid_lower_of_witness_test` is its form in the integer units of the certificate
(`U = 65536` for potentials), for an arbitrary real witness `v` and linear term `Z`.

`numberedLower_of_int_test` specialises it to a witness with masses in units of `1/4096`:
with the integer kernel `gridK = D·W` (`D = 282240000`) and the integer broad potential
`conv`, every hypothesis is a comparison of natural numbers except the lower bound `hm` for
the share. Its conclusion `NumberedLower P l i` is the grid inequality in the overlap
numbering, and `gridLower_of_numbered` gives `GridLower P` from it at every `0 ≤ i ≤ l ≤ 512`
(reflection for an overlap at the right end, the average of both numberings at `l = 512`).
Nothing here depends on the format of the data or on the allocation table.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset
open ErdosSwarm.Erdos530Gap103 (iso)

noncomputable section

/- ## The kernel on the grid -/

/-- The number of common rows of two integer windows of length `m` whose starts differ by
`n`. -/
def boxOverlap (m : ℕ) (n : ℤ) : ℝ := max 0 ((m : ℝ) - |(n : ℝ)|)

/-- The broad part of the grid kernel: the grid weight without the diagonal `4` of the narrow
tent. -/
def broadWeight (n : ℤ) : ℝ := gridWeight n - if n = 0 then 4 else 0

theorem tent_grid {h : ℝ} (hh : 0 < h) (m : ℕ) (hm : (m : ℝ) = 16 * h) (n : ℤ) :
    tent h ((n : ℝ) / 16) = boxOverlap m n / (16 * h ^ 2) := by
  unfold tent boxOverlap
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), hm]
  rcases le_total (16 * h) |(n : ℝ)| with hle | hle
  · have h1 : 1 - |(n : ℝ)| / 16 / h ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hh]
      linarith
    rw [max_eq_left h1, max_eq_left (by linarith)]
    simp
  · have h1 : 0 ≤ 1 - |(n : ℝ)| / 16 / h := by
      rw [sub_nonneg, div_le_iff₀ hh]
      linarith
    rw [max_eq_right h1, max_eq_right (by linarith)]
    field_simp

theorem tent_narrow (n : ℤ) : tent (1 / 16) ((n : ℝ) / 16) / 4 = if n = 0 then 4 else 0 := by
  rw [tent_grid (by norm_num) 1 (by norm_num)]
  unfold boxOverlap
  by_cases hn : n = 0
  · subst hn
    norm_num
  · have hgap : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    rw [if_neg hn, max_eq_left (by push_cast; linarith)]
    simp

/-- The broad kernel in the integer units of the certificate
(`D = 1600·lcm(1², …, 7²) = 282240000`; the coefficients are `COEFS` of `verify.py`). -/
theorem broadWeight_eq (n : ℤ) :
    282240000 * broadWeight n =
      705600 * boxOverlap 16 n + 88200 * boxOverlap 32 n + 137200 * boxOverlap 48 n +
        110250 * boxOverlap 64 n + 35280 * boxOverlap 80 n + 181300 * boxOverlap 96 n +
        36000 * boxOverlap 112 n := by
  unfold broadWeight gridWeight kernel
  rw [tent_narrow, tent_grid one_pos 16 (by norm_num), tent_grid two_pos 32 (by norm_num),
    tent_grid (by norm_num : (0 : ℝ) < 3) 48 (by norm_num),
    tent_grid (by norm_num : (0 : ℝ) < 4) 64 (by norm_num),
    tent_grid (by norm_num : (0 : ℝ) < 5) 80 (by norm_num),
    tent_grid (by norm_num : (0 : ℝ) < 6) 96 (by norm_num),
    tent_grid (by norm_num : (0 : ℝ) < 7) 112 (by norm_num)]
  ring

theorem broadWeight_neg (n : ℤ) : broadWeight (-n) = broadWeight n := by
  unfold broadWeight gridWeight
  rw [Int.cast_neg, neg_div, kernel_neg]
  simp

/-- The integer kernel `K_t = D·W(t/16)` of `verify.py`. -/
theorem gridWeight_eq (n : ℤ) :
    282240000 * gridWeight n =
      (if n = 0 then 1128960000 else 0) +
        (705600 * boxOverlap 16 n + 88200 * boxOverlap 32 n + 137200 * boxOverlap 48 n +
          110250 * boxOverlap 64 n + 35280 * boxOverlap 80 n + 181300 * boxOverlap 96 n +
          36000 * boxOverlap 112 n) := by
  rw [← broadWeight_eq]
  unfold broadWeight
  split_ifs <;> ring

/- ## The broad part is a sum of Gram matrices -/

/-- A broad tent is the Gram matrix of the windows of its length. -/
theorem boxOverlap_gram (m : ℕ) (x : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap m (j - k) =
      ∑ r ∈ Icc (0 : ℤ) (511 + m),
        (∑ j ∈ Icc (0 : ℤ) 512, if j ≤ r ∧ r < j + m then x j else 0) ^ 2 := by
  symm
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have hset : (Icc (0 : ℤ) (511 + m)).filter
      (fun r => (j ≤ r ∧ r < j + m) ∧ (k ≤ r ∧ r < k + m)) = Ico (max j k) (min j k + m) := by
    ext r
    simp only [mem_filter, mem_Icc, mem_Ico]
    have := mem_Icc.mp hj
    have := mem_Icc.mp hk
    omega
  have hcast : (((min j k + m - max j k).toNat : ℕ) : ℝ) = boxOverlap m (j - k) := by
    have h : (((min j k + m - max j k).toNat : ℕ) : ℤ) = max 0 ((m : ℤ) - |j - k|) := by
      rcases le_total j k with h | h
      · rw [abs_of_nonpos (by omega)]
        omega
      · rw [abs_of_nonneg (by omega)]
        omega
    unfold boxOverlap
    exact_mod_cast h
  calc ∑ r ∈ Icc (0 : ℤ) (511 + m),
        (if j ≤ r ∧ r < j + m then x j else 0) * (if k ≤ r ∧ r < k + m then x k else 0)
      = ∑ r ∈ Icc (0 : ℤ) (511 + m),
          if (j ≤ r ∧ r < j + m) ∧ (k ≤ r ∧ r < k + m) then x j * x k else 0 := by
        refine sum_congr rfl fun r _ => ?_
        by_cases h1 : j ≤ r ∧ r < j + m <;> by_cases h2 : k ≤ r ∧ r < k + m <;> simp [h1, h2]
    _ = _ := by
        rw [← sum_filter, sum_const, hset, Int.card_Ico, nsmul_eq_mul, hcast]
        ring

/-- The broad part `M = G − 4·Id` of the grid matrix is positive semidefinite. -/
theorem broad_gram_nonneg (x : ℤ → ℝ) :
    0 ≤ ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * broadWeight (j - k) := by
  have hB (m : ℕ) :
      0 ≤ ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap m (j - k) := by
    rw [boxOverlap_gram]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have key : 282240000 *
      ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * broadWeight (j - k) =
      705600 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 16 (j - k)) +
      88200 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 32 (j - k)) +
      137200 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 48 (j - k)) +
      110250 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 64 (j - k)) +
      35280 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 80 (j - k)) +
      181300 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 96 (j - k)) +
      36000 * (∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, x j * x k * boxOverlap 112 (j - k)) := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    linear_combination x j * x k * broadWeight_eq (j - k)
  linarith only [key, hB 16, hB 32, hB 48, hB 64, hB 80, hB 96, hB 112]

/- ## The witness inequality -/

/-- The broad potential `(Mv)_j` of a witness `v`. -/
def potential (v : ℤ → ℝ) (j : ℤ) : ℝ := ∑ k ∈ Icc (0 : ℤ) 512, broadWeight (j - k) * v k

/-- The cost `vᵀMv` of a witness. -/
def witnessCost (v : ℤ → ℝ) : ℝ := ∑ j ∈ Icc (0 : ℤ) 512, v j * potential v j

/-- **Inequality (1) of the certificate.** For a nonnegative mass `u` of total at least `A`,
any witness `v`, any level `lam ≥ 0` and any linear term `Z`. -/
theorem witness_lower (u v Z : ℤ → ℝ) {A lam : ℝ} (hu : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u j)
    (hlam : 0 ≤ lam) (hmass : A ≤ ∑ j ∈ Icc (0 : ℤ) 512, u j) :
    2 * A * lam - witnessCost v -
        (∑ j ∈ Icc (0 : ℤ) 512, max 0 (lam - potential v j - Z j) ^ 2) / 4 ≤
      ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, u j * u k * gridWeight (j - k) +
        2 * ∑ j ∈ Icc (0 : ℤ) 512, u j * Z j := by
  set J := Icc (0 : ℤ) 512 with hJ
  -- the Gram form at `u − v`
  have hpsd := broad_gram_nonneg (fun j => u j - v j)
  rw [← hJ] at hpsd
  have huv : ∑ j ∈ J, ∑ k ∈ J, u j * v k * broadWeight (j - k) = ∑ j ∈ J, u j * potential v j := by
    refine sum_congr rfl fun j _ => ?_
    unfold potential
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hvu : ∑ j ∈ J, ∑ k ∈ J, v j * u k * broadWeight (j - k) = ∑ j ∈ J, u j * potential v j := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    unfold potential
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← broadWeight_neg (k - j), neg_sub]
    ring
  have hvv : ∑ j ∈ J, ∑ k ∈ J, v j * v k * broadWeight (j - k) = witnessCost v := by
    unfold witnessCost
    refine sum_congr rfl fun j _ => ?_
    unfold potential
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hexp : ∑ j ∈ J, ∑ k ∈ J, (u j - v j) * (u k - v k) * broadWeight (j - k) =
      (∑ j ∈ J, ∑ k ∈ J, u j * u k * broadWeight (j - k)) -
        (∑ j ∈ J, ∑ k ∈ J, u j * v k * broadWeight (j - k)) -
        (∑ j ∈ J, ∑ k ∈ J, v j * u k * broadWeight (j - k)) +
        ∑ j ∈ J, ∑ k ∈ J, v j * v k * broadWeight (j - k) := by
    simp only [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  -- the diagonal
  have hG : ∑ j ∈ J, ∑ k ∈ J, u j * u k * gridWeight (j - k) =
      (∑ j ∈ J, ∑ k ∈ J, u j * u k * broadWeight (j - k)) + 4 * ∑ j ∈ J, u j ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hd : ∑ k ∈ J, u j * u k * (if j - k = 0 then (4 : ℝ) else 0) = 4 * u j ^ 2 := by
      simp only [sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, if_pos hj]
      ring
    rw [← hd, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold broadWeight
    ring
  -- one node
  have hpt : ∑ j ∈ J, (2 * lam * u j - max 0 (lam - potential v j - Z j) ^ 2 / 4) ≤
      ∑ j ∈ J, (4 * u j ^ 2 + 2 * (u j * potential v j) + 2 * (u j * Z j)) := by
    refine sum_le_sum fun j hj => ?_
    have h0 : 0 ≤ max 0 (lam - potential v j - Z j) := le_max_left _ _
    have ht : lam - potential v j - Z j ≤ max 0 (lam - potential v j - Z j) := le_max_right _ _
    nlinarith only [sq_nonneg (2 * u j - max 0 (lam - potential v j - Z j) / 2),
      mul_nonneg (hu j hj) (sub_nonneg.mpr ht)]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div] at hpt
  have hlevel : lam * A ≤ lam * ∑ j ∈ J, u j := mul_le_mul_of_nonneg_left hmass hlam
  rw [hexp, huv, hvu, hvv] at hpsd
  rw [hG]
  linarith only [hpsd, hpt, hlevel]

/- ## The integer test of one block -/

/-- Saving at the offsets of a block gives a bound for the whole grid: nodes that are not
the image of an offset are dropped from the saving. -/
theorem residual_le {ι : Type*} (offsets : Finset ι) (node : ι → ℤ)
    (hinj : Set.InjOn node ↑offsets) (hmem : ∀ t ∈ offsets, node t ∈ Icc (0 : ℤ) 512)
    (X Z : ℤ → ℝ) (Y z : ι → ℝ) (hX : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ X j)
    (hZ : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ Z j)
    (hY : ∀ t ∈ offsets, 0 ≤ Y t ∧ Y t ≤ X (node t))
    (hz : ∀ t ∈ offsets, 0 ≤ z t ∧ z t ≤ Z (node t)) :
    (∑ j ∈ Icc (0 : ℤ) 512, max 0 (X j - Z j) ^ 2) + (∑ t ∈ offsets, Y t ^ 2) ≤
      (∑ j ∈ Icc (0 : ℤ) 512, X j ^ 2) + ∑ t ∈ offsets, max 0 (Y t - z t) ^ 2 := by
  classical
  let saving j := X j ^ 2 - max 0 (X j - Z j) ^ 2
  have h : ∑ t ∈ offsets, (Y t ^ 2 - max 0 (Y t - z t) ^ 2) ≤
      ∑ j ∈ Icc (0 : ℤ) 512, saving j := by
    calc _ ≤ ∑ t ∈ offsets, saving (node t) := sum_le_sum fun t ht =>
               Erdos530Gap78.box_saving_mono78 (hY t ht).1 (hY t ht).2 (hz t ht).1 (hz t ht).2
      _ = ∑ j ∈ offsets.image node, saving j := (sum_image hinj).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · simpa only [image_subset_iff] using hmem
        · intro j hj _
          have hle : max 0 (X j - Z j) ≤ X j := max_le (hX j hj) (by linarith only [hZ j hj])
          exact sub_nonneg.mpr (pow_le_pow_left₀ (le_max_left 0 _) hle 2)
  simp only [saving, sum_sub_distrib] at h
  linarith only [h]

/-- **Soundness of the comparison of `verify.py` for one block and one placement.**
`v` is the witness, `L` its level in units of `1/65536`, `Q` an upper bound for its cost in
units of `1/(4·65536²)`, `X` bounds the positive parts before scoring, and `Y`, `z` are lower
bounds for `X` and for the scaled linear term `65536·Z` at the offsets of the block. All
quantities of the final test are natural numbers, including the truncated subtraction. -/
theorem grid_lower_of_witness_test {ι : Type*} (offsets : Finset ι) (node : ι → ℤ)
    (hinj : Set.InjOn node ↑offsets) (hmem : ∀ t ∈ offsets, node t ∈ Icc (0 : ℤ) 512)
    (u v Z : ℤ → ℝ) (hu : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 512, u j)
    (hZ : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ Z j)
    (L Q : ℕ) (X : ℤ → ℕ) (Y z : ι → ℕ)
    (hQ : 4 * 65536 ^ 2 * witnessCost v ≤ Q)
    (hX : ∀ j ∈ Icc (0 : ℤ) 512, (L : ℝ) ≤ 65536 * potential v j + X j)
    (hY : ∀ t ∈ offsets, Y t ≤ X (node t))
    (hz : ∀ t ∈ offsets, (z t : ℝ) ≤ 65536 * Z (node t))
    (htest : 32002 * (400 * 65536 ^ 2) +
        100000 * (Q + (∑ j ∈ Icc (0 : ℤ) 512, X j ^ 2) + ∑ t ∈ offsets, (Y t - z t) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2) :
    32 + 2 / 1000 <
      ∑ j ∈ Icc (0 : ℤ) 512, ∑ k ∈ Icc (0 : ℤ) 512, u j * u k * gridWeight (j - k) +
        2 * ∑ j ∈ Icc (0 : ℤ) 512, u j * Z j := by
  have hw := witness_lower u v Z (A := 31 - 1 / 10 ^ 5) (lam := (L : ℝ) / 65536) hu
    (div_nonneg (Nat.cast_nonneg L) (by norm_num)) hmass
  -- the residuals in the units of the checker
  have hres : 65536 ^ 2 *
      (∑ j ∈ Icc (0 : ℤ) 512, max 0 ((L : ℝ) / 65536 - potential v j - Z j) ^ 2) ≤
      ∑ j ∈ Icc (0 : ℤ) 512, max 0 ((X j : ℝ) - 65536 * Z j) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h1 : 65536 * max 0 ((L : ℝ) / 65536 - potential v j - Z j) ≤
        max 0 ((X j : ℝ) - 65536 * Z j) := by
      rcases le_total 0 ((L : ℝ) / 65536 - potential v j - Z j) with h | h
      · rw [max_eq_right h]
        exact le_max_of_le_right (by linarith only [hX j hj])
      · rw [max_eq_left h, mul_zero]
        exact le_max_left _ _
    have h2 := pow_le_pow_left₀
      (mul_nonneg (by norm_num) (le_max_left (0 : ℝ) ((L : ℝ) / 65536 - potential v j - Z j)))
      h1 2
    linarith only [h2, mul_pow (65536 : ℝ) (max 0 ((L : ℝ) / 65536 - potential v j - Z j)) 2]
  have hsave := residual_le offsets node hinj hmem (fun j => (X j : ℝ)) (fun j => 65536 * Z j)
    (fun t => (Y t : ℝ)) (fun t => (z t : ℝ)) (fun j _ => Nat.cast_nonneg _)
    (fun j hj => mul_nonneg (by norm_num) (hZ j hj))
    (fun t ht => ⟨Nat.cast_nonneg _, by exact_mod_cast hY t ht⟩)
    (fun t ht => ⟨Nat.cast_nonneg _, hz t ht⟩)
  simp only [← Erdos530Gap78.cast_box_sub78] at hsave
  have hnum : (32002 : ℝ) * (400 * 65536 ^ 2) +
      100000 * (Q + (∑ j ∈ Icc (0 : ℤ) 512, (X j : ℝ) ^ 2) +
        ∑ t ∈ offsets, ((Y t - z t : ℕ) : ℝ) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, (Y t : ℝ) ^ 2 := by
    exact_mod_cast htest
  linarith only [hw, hres, hsave, hnum, hQ]

/- ## The integer units of the certificate -/

/-- The integer broad kernel `D·(W(n/16) − 4·1_{n = 0})`, `D = 282240000`. -/
def broadK (n : ℤ) : ℕ :=
  705600 * (16 - n.natAbs) + 88200 * (32 - n.natAbs) + 137200 * (48 - n.natAbs) +
    110250 * (64 - n.natAbs) + 35280 * (80 - n.natAbs) + 181300 * (96 - n.natAbs) +
    36000 * (112 - n.natAbs)

/-- The integer kernel `K_n = D·W(n/16)` of `verify.py`. -/
def gridK (n : ℤ) : ℕ := broadK n + if n = 0 then 1128960000 else 0

theorem cast_boxOverlap (m : ℕ) (n : ℤ) : ((m - n.natAbs : ℕ) : ℝ) = boxOverlap m n := by
  rw [Erdos530Gap78.cast_box_sub78, Nat.cast_natAbs, Int.cast_abs]
  rfl

theorem cast_broadK (n : ℤ) : (broadK n : ℝ) = 282240000 * broadWeight n := by
  rw [broadWeight_eq]
  simp only [broadK, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, cast_boxOverlap]

theorem cast_gridK (n : ℤ) : (gridK n : ℝ) = 282240000 * gridWeight n := by
  rw [gridWeight_eq, ← broadWeight_eq, ← cast_broadK]
  unfold gridK
  split_ifs <;> push_cast <;> ring

/-- The integer broad potential of the masses `b`, which are in units of `1/4096`:
`conv b j = 4096·D·(Mv)_j` for `v = b/4096`. -/
def conv (b : ℤ → ℕ) (j : ℤ) : ℕ := ∑ k ∈ Icc (0 : ℤ) 512, broadK (j - k) * b k

theorem potential_binned (b : ℤ → ℕ) (j : ℤ) :
    282240000 * 4096 * potential (fun k => (b k : ℝ) / 4096) j = (conv b j : ℝ) := by
  unfold potential conv
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Nat.cast_mul, cast_broadK]
  ring

theorem witnessCost_binned (b : ℤ → ℕ) :
    282240000 * 4096 ^ 2 * witnessCost (fun k => (b k : ℝ) / 4096) =
      ((∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j : ℕ) : ℝ) := by
  unfold witnessCost
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul, ← potential_binned]
  ring

/- ## The overlap numbering -/

/-- The grid inequality in the overlap numbering, for the overlap `l` and the outsider node
`i`: the linear term is `s·w_{j−i}·shareNum P l i j`. At `l = 512` this is one of the two
numberings that `share` averages. -/
def NumberedLower (P : Allocation) (l i : ℤ) : Prop :=
  ∀ u : ℤ → ℝ, (∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u j) →
    31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 512, u j →
    32 + 2 / 1000 <
      ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j') +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 512, u j * (gridWeight (j - i) * shareNum P l i j)

/-- **The integer test of one placement.** For the overlap `l` and the outsider `i` in the
overlap numbering: `b` are the masses of the witness in units of `1/4096`, `L` its level,
`Q ≥ ⌈4U²vᵀMv⌉`, `X j ≥ (L − ⌊U(Mv)_j⌋)₊`, `Y ≤ X` at the offsets, `m t` a lower bound for
the numerator `2H·shareNum` (`H = 16384`) and `z t ≤ ⌊2·6997·K_t·m_t/(1000D)⌋`. Every
hypothesis except `hm` is a comparison of natural numbers; `hm` is the only one that sees the
allocation table. -/
theorem numberedLower_of_int_test {P : Allocation} {l i : ℤ}
    (offsets : Finset ℤ) (hmem : ∀ t ∈ offsets, i + t ∈ Icc (0 : ℤ) 512)
    (b : ℤ → ℕ) (L Q : ℕ) (X : ℤ → ℕ) (Y z m : ℤ → ℕ)
    (hQ : 1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j ≤ Q * 282240000)
    (hX : ∀ j ∈ Icc (0 : ℤ) 512, L * 282240000 ≤ 16 * conv b j + X j * 282240000)
    (hY : ∀ t ∈ offsets, Y t ≤ X (i + t))
    (hm : ∀ t ∈ offsets, (m t : ℝ) ≤ 32768 * shareNum P l i (i + t))
    (hz : ∀ t ∈ offsets, z t * (1000 * 282240000) ≤ 2 * 6997 * gridK t * m t)
    (htest : 32002 * (400 * 65536 ^ 2) +
        100000 * (Q + (∑ j ∈ Icc (0 : ℤ) 512, X j ^ 2) + ∑ t ∈ offsets, (Y t - z t) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2) :
    NumberedLower P l i := by
  intro u hu hmass
  have hQ' : 4 * 65536 ^ 2 * witnessCost (fun k => (b k : ℝ) / 4096) ≤ Q := by
    have e := witnessCost_binned b
    have c : (1024 : ℝ) * ((∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j : ℕ) : ℝ) ≤
        Q * 282240000 := by exact_mod_cast hQ
    linarith only [e, c]
  have hX' : ∀ j ∈ Icc (0 : ℤ) 512,
      (L : ℝ) ≤ 65536 * potential (fun k => (b k : ℝ) / 4096) j + X j := by
    intro j hj
    have e := potential_binned b j
    have c : (L : ℝ) * 282240000 ≤ 16 * (conv b j : ℝ) + X j * 282240000 := by
      exact_mod_cast hX j hj
    linarith only [e, c]
  have hz' : ∀ t ∈ offsets, (z t : ℝ) ≤
      65536 * (sCoef * (gridWeight (i + t - i) * shareNum P l i (i + t))) := by
    intro t ht
    have c : (z t : ℝ) * (1000 * 282240000) ≤ 2 * 6997 * (gridK t : ℝ) * m t := by
      exact_mod_cast hz t ht
    rw [cast_gridK] at c
    have p := mul_le_mul_of_nonneg_left (hm t ht) (gridWeight_nonneg t)
    rw [add_sub_cancel_left]
    unfold sCoef
    linarith only [c, p]
  have h := grid_lower_of_witness_test offsets (fun t => i + t)
    (fun a _ c _ hac => by simpa using hac) hmem u (fun k => (b k : ℝ) / 4096)
    (fun j => sCoef * (gridWeight (j - i) * shareNum P l i j)) hu hmass
    (fun j _ => mul_nonneg (by norm_num [sCoef])
      (mul_nonneg (gridWeight_nonneg _) (shareNum_mem P l i j).1))
    L Q X Y z hQ' hX' hY hz' htest
  have he : ∑ j ∈ Icc (0 : ℤ) 512, u j * (sCoef * (gridWeight (j - i) * shareNum P l i j)) =
      sCoef * ∑ j ∈ Icc (0 : ℤ) 512, u j * (gridWeight (j - i) * shareNum P l i j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at h
  linarith only [h]

theorem gridWeight_reflect (n : ℤ) : gridWeight (-n) = gridWeight n := by
  unfold gridWeight
  rw [Int.cast_neg, neg_div, kernel_neg]

theorem sum_reflect (f : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) 512, f (512 - j) = ∑ j ∈ Icc (0 : ℤ) 512, f j := by
  refine sum_nbij' (fun j => 512 - j) (fun j => 512 - j) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_Icc] at ha ⊢
    omega
  · intro a ha
    rw [mem_Icc] at ha ⊢
    omega
  · intro a _
    exact sub_sub_cancel _ _
  · intro a _
    exact sub_sub_cancel _ _
  · intro a _
    rfl

/-- Reflecting the mass and the outsider node reflects the linear term. -/
theorem lower_reflect (u c : ℤ → ℝ) (i : ℤ) :
    ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512,
        u (512 - j) * u (512 - j') * gridWeight (j - j') +
      2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 512, u (512 - j) * (gridWeight (j - (512 - i)) * c j) =
    ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j') +
      2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 512, u j * (gridWeight (j - i) * c (512 - j)) := by
  have h1 : ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512,
        u (512 - j) * u (512 - j') * gridWeight (j - j') =
      ∑ j ∈ Icc (0 : ℤ) 512, ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j') := by
    rw [← sum_reflect (fun j => ∑ j' ∈ Icc (0 : ℤ) 512, u j * u j' * gridWeight (j - j'))]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_reflect (fun j' => u (512 - j) * u j' * gridWeight (512 - j - j'))]
    refine sum_congr rfl fun j' _ => ?_
    rw [← gridWeight_reflect (512 - j - (512 - j'))]
    congr 2
    ring
  have h2 : ∑ j ∈ Icc (0 : ℤ) 512, u (512 - j) * (gridWeight (j - (512 - i)) * c j) =
      ∑ j ∈ Icc (0 : ℤ) 512, u j * (gridWeight (j - i) * c (512 - j)) := by
    rw [← sum_reflect (fun j => u j * (gridWeight (j - i) * c (512 - j)))]
    refine sum_congr rfl fun j _ => ?_
    show u (512 - j) * (gridWeight (j - (512 - i)) * c j) =
      u (512 - j) * (gridWeight (512 - j - i) * c (512 - (512 - j)))
    rw [show (512 : ℤ) - (512 - j) = j by ring, show j - (512 - i) = -(512 - j - i) by ring,
      gridWeight_reflect]
  rw [h1, h2]

/-- **From the overlap numbering to `GridLower`.** The numbered inequality at every overlap
`0 ≤ l ≤ 512` and every node `0 ≤ i ≤ l` of the overlap gives the grid inequality for every
isometry: an overlap at the right end is reflected, and at full overlap the two numberings
are averaged. -/
theorem gridLower_of_numbered {P : Allocation}
    (h : ∀ l ∈ Icc (0 : ℤ) 512, ∀ i ∈ Icc (0 : ℤ) l, NumberedLower P l i) : GridLower P := by
  intro u hu hmass i hi g hgi
  have hi' := mem_Icc.mp hi
  have hgi' := mem_Icc.mp hgi
  have hu' : ∀ j ∈ Icc (0 : ℤ) 512, 0 ≤ u (512 - j) := fun j hj =>
    hu _ (by rw [mem_Icc] at hj ⊢; omega)
  have hmass' : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 512, u (512 - j) := by
    rw [sum_reflect]
    exact hmass
  by_cases hfull : overlap g = 512
  · have h1 := h 512 (by simp) i hi u hu hmass
    have h2 := h 512 (by simp) (512 - i) (by rw [mem_Icc]; omega) (fun j => u (512 - j))
      hu' hmass'
    rw [lower_reflect u (shareNum P 512 (512 - i)) i] at h2
    have he : ∑ j ∈ Icc (0 : ℤ) 512, u j * nodeScore P i g j =
        (∑ j ∈ Icc (0 : ℤ) 512, u j * (gridWeight (j - i) * shareNum P 512 i j) +
          ∑ j ∈ Icc (0 : ℤ) 512,
            u j * (gridWeight (j - i) * shareNum P 512 (512 - i) (512 - j))) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun j _ => ?_
      unfold nodeScore share
      rw [if_pos hfull]
      ring
    rw [he]
    linarith only [h1, h2]
  · have hshare : ∀ j, nodeScore P i g j =
        gridWeight (j - i) * shareNum P (overlap g) (num g i) (num g j) := by
      intro j
      unfold nodeScore share
      rw [if_neg hfull]
    have key : (0 ≤ overlap g ∧ overlap g ≤ 512) ∧ 0 ≤ num g i ∧ num g i ≤ overlap g := by
      obtain ⟨b, c⟩ := g
      cases b
      · have e1 : iso (false, c) i = i + c := by simp [iso]
        rw [e1] at hgi'
        rcases lt_or_ge c 0 with hc | hc
        · have e2 : overlap (false, c) = 512 + c := by simp [overlap, abs_of_neg hc]
          have e3 : num (false, c) i = 512 - i := by simp [num, flipped, hc]
          rw [e2, e3]
          omega
        · have e2 : overlap (false, c) = 512 - c := by simp [overlap, abs_of_nonneg hc]
          have e3 : num (false, c) i = i := by simp [num, flipped, not_lt.mpr hc]
          rw [e2, e3]
          omega
      · have e1 : iso (true, c) i = -i + c := by simp [iso]
        rw [e1] at hgi'
        rcases le_or_gt c 512 with hc | hc
        · have e2 : overlap (true, c) = c := by simp [overlap, hc]
          have e3 : num (true, c) i = i := by simp [num, flipped, not_lt.mpr hc]
          rw [e2, e3]
          omega
        · have e2 : overlap (true, c) = 1024 - c := by simp [overlap, not_le.mpr hc]
          have e3 : num (true, c) i = 512 - i := by simp [num, flipped, hc]
          rw [e2, e3]
          omega
    obtain ⟨⟨hl0, hl1⟩, hn0, hn1⟩ := key
    have hN := h (overlap g) (mem_Icc.mpr ⟨hl0, hl1⟩) (num g i) (mem_Icc.mpr ⟨hn0, hn1⟩)
    simp only [hshare]
    by_cases hfl : flipped g
    · have hnum : ∀ j, num g j = 512 - j := fun j => by simp [num, hfl]
      have h2 := hN (fun j => u (512 - j)) hu' hmass'
      rw [hnum i, lower_reflect u (shareNum P (overlap g) (512 - i)) i] at h2
      simpa only [hnum] using h2
    · have hnum : ∀ j, num g j = j := fun j => by simp [num, hfl]
      simpa only [hnum] using hN u hu hmass

end

end ErdosSwarm.Erdos530Gap75
