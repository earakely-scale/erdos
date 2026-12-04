import ErdosSwarm.Erdos530Gap103.Rounding

/-!
# The quadratic bound behind the grid certificate of Erdős #530 (102/103 plan, brief 7b)

§4 of `experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`, after the rounding of
`Rounding.lean`: on the 769 nodes `0, …, 768` (coordinate `j/24`) a nonnegative mass vector `u`
of total mass at least `31 − 10⁻⁵` has

`uᵀGu + 2 s ∑ u_j (z_j − h_j) + 2 c s² ψ(i/24) > 32 + 2 c s² + 14/1000`,

where `G_{jj'} = W((j − j')/24)`, `z_j = z((j − i)/24)` and `h_j` is the grid ordinate times a
translated, oriented envelope. This file has the part with no data:

* `quadratic_lower`: for a matrix `G ⪰ β·Id`, any charge vector `a` and any level
  `0 ≤ l ≤ min_j (Z_j + (Ga)_j)`,
  `uᵀGu + 2 (Z − σh)ᵀu ≥ 2 A l − aᵀGa − 2σ hᵀa − σ² ∑ h_j² / β`.
* `kernel_grid_psd`: the grid matrix is at least `(192/25)·Id` (the narrow tent is exactly the
  diagonal, the broad tent is an overlap count).
* `sum_sq_charge_envelope_le`: `∑ h_j² ≤ c² ∑ₙ envelope(n)²`.
* `grid_lower_of_certificate`: the statement `grid_lower` of the plan follows from
  `GridCertificate`, the finite statement that at each of the 385 centres `i ≤ 384` some charge
  vector and level make the lower bound of `quadratic_lower` exceed the target for every
  orientation and translate. The centres `i > 384` follow by the reflection `j ↦ 768 − j`.

`GridCertificate` itself (exact rational data) is not proved here.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset

/-- The quadratic lower bound: if `G ⪰ β·Id` on `s`, `u ≥ 0` has mass at least `A`, and
`0 ≤ l ≤ Z_j + (Ga)_j` at every node, then
`uᵀGu + 2 (Z − σh)ᵀu ≥ 2 A l − aᵀGa − 2σ hᵀa − σ² ∑ h_j² / β`. -/
theorem quadratic_lower {ι : Type*} (s : Finset ι) (G : ι → ι → ℝ) {β : ℝ} (hβ : 0 < β)
    (hsymm : ∀ j j', G j j' = G j' j)
    (hG : ∀ x : ι → ℝ, β * ∑ j ∈ s, x j ^ 2 ≤ ∑ j ∈ s, ∑ j' ∈ s, x j * x j' * G j j')
    {u a : ι → ℝ} (Z h : ι → ℝ) (hu : ∀ j ∈ s, 0 ≤ u j) {A l : ℝ} (hl : 0 ≤ l)
    (hA : A ≤ ∑ j ∈ s, u j)
    (hlev : ∀ j ∈ s, l ≤ Z j + ∑ j' ∈ s, G j j' * a j') (σ : ℝ) :
    2 * A * l - ∑ j ∈ s, ∑ j' ∈ s, a j * a j' * G j j' - 2 * σ * ∑ j ∈ s, h j * a j -
        σ ^ 2 * (∑ j ∈ s, h j ^ 2) / β ≤
      ∑ j ∈ s, ∑ j' ∈ s, u j * u j' * G j j' + 2 * ∑ j ∈ s, u j * (Z j - σ * h j) := by
  have e1 : ∑ j ∈ s, ∑ j' ∈ s, (u j - a j) * (u j' - a j') * G j j' =
      ∑ j ∈ s, ∑ j' ∈ s, u j * u j' * G j j' - 2 * ∑ j ∈ s, u j * ∑ j' ∈ s, G j j' * a j' +
        ∑ j ∈ s, ∑ j' ∈ s, a j * a j' * G j j' := by
    have hc : ∑ j ∈ s, ∑ j' ∈ s, a j * u j' * G j j' =
        ∑ j ∈ s, ∑ j' ∈ s, u j * a j' * G j j' := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by rw [hsymm j' j]; ring
    have hd : ∑ j ∈ s, u j * ∑ j' ∈ s, G j j' * a j' =
        ∑ j ∈ s, ∑ j' ∈ s, u j * a j' * G j j' :=
      sum_congr rfl fun j _ => by
        rw [mul_sum]
        exact sum_congr rfl fun j' _ => by ring
    have hx : ∑ j ∈ s, ∑ j' ∈ s, (u j - a j) * (u j' - a j') * G j j' =
        ∑ j ∈ s, ∑ j' ∈ s, u j * u j' * G j j' - ∑ j ∈ s, ∑ j' ∈ s, u j * a j' * G j j' -
          ∑ j ∈ s, ∑ j' ∈ s, a j * u j' * G j j' + ∑ j ∈ s, ∑ j' ∈ s, a j * a j' * G j j' := by
      simp only [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => sum_congr rfl fun j' _ => by ring
    rw [hx, hc, hd]
    ring
  have e2 : l * A ≤ ∑ j ∈ s, u j * Z j + ∑ j ∈ s, u j * ∑ j' ∈ s, G j j' * a j' := by
    rw [← sum_add_distrib]
    calc l * A ≤ l * ∑ j ∈ s, u j := mul_le_mul_of_nonneg_left hA hl
      _ = ∑ j ∈ s, u j * l := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => mul_comm _ _
      _ ≤ _ := sum_le_sum fun j hj => by
          have := mul_le_mul_of_nonneg_left (hlev j hj) (hu j hj)
          linarith only [this]
  have e3 : 0 ≤ β * ∑ j ∈ s, (u j - a j) ^ 2 + σ ^ 2 * (∑ j ∈ s, h j ^ 2) / β -
      2 * σ * ∑ j ∈ s, u j * h j + 2 * σ * ∑ j ∈ s, h j * a j := by
    have key : ∀ j, (β * (u j - a j) - σ * h j) ^ 2 / β =
        β * (u j - a j) ^ 2 + σ ^ 2 * (h j ^ 2 / β) - 2 * σ * (u j * h j) +
          2 * σ * (h j * a j) := by
      intro j
      field_simp
      ring
    have hs : ∑ j ∈ s, (β * (u j - a j) - σ * h j) ^ 2 / β =
        β * ∑ j ∈ s, (u j - a j) ^ 2 + σ ^ 2 * (∑ j ∈ s, h j ^ 2) / β -
          2 * σ * ∑ j ∈ s, u j * h j + 2 * σ * ∑ j ∈ s, h j * a j := by
      simp only [key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div]
      ring
    rw [← hs]
    exact sum_nonneg fun j _ => div_nonneg (sq_nonneg _) hβ.le
  have e4 := hG fun j => u j - a j
  have e5 : ∑ j ∈ s, u j * (Z j - σ * h j) = ∑ j ∈ s, u j * Z j - σ * ∑ j ∈ s, u j * h j := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e5]
  linarith only [e1, e2, e3, e4]

/-- The kernel at the grid point `d/24`: the broad tent `max(0, 168 − |d|)` and, for the narrow
tent, the diagonal. -/
theorem kernel_int (d : ℤ) : kernel ((d : ℝ) / 24) =
    17 / 25 / 7 / 168 * max 0 (168 - |(d : ℝ)|) + 192 / 25 * (if d = 0 then 1 else 0) := by
  unfold kernel
  have h24 : |(d : ℝ) / 24| = |(d : ℝ)| / 24 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  rw [h24]
  have h1 : max (0 : ℝ) (1 - |(d : ℝ)| / 24 / 7) = max 0 (168 - |(d : ℝ)|) / 168 := by
    rcases le_total |(d : ℝ)| 168 with h | h
    · rw [max_eq_right (by linarith only [h]), max_eq_right (by linarith only [h])]
      ring
    · rw [max_eq_left (by linarith only [h]), max_eq_left (by linarith only [h])]
      simp
  have h2 : max (0 : ℝ) (1 - 24 * (|(d : ℝ)| / 24)) = if d = 0 then 1 else 0 := by
    by_cases hd : d = 0
    · simp [hd]
    · rw [if_neg hd]
      have : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
      exact max_eq_left (by linarith only [this])
  rw [h1, h2]
  ring

/-- The broad tent counts the common points of two windows of 168 consecutive integers. -/
theorem tent_count {j j' : ℤ} (hj : j ∈ Icc (0 : ℤ) 768) (hj' : j' ∈ Icc (0 : ℤ) 768) :
    max (0 : ℝ) (168 - |((j - j' : ℤ) : ℝ)|) =
      ∑ t ∈ Icc (0 : ℤ) 935, (if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
        (if j' ≤ t ∧ t < j' + 168 then 1 else 0) := by
  rw [mem_Icc] at hj hj'
  have e : ∀ t ∈ Icc (0 : ℤ) 935, (if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
      (if j' ≤ t ∧ t < j' + 168 then 1 else 0) =
        if t ∈ Ico (max j j') (min j j' + 168) then 1 else 0 := by
    intro t _
    rw [ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    rw [mem_Ico]
    omega
  have hI : Icc (0 : ℤ) 935 ∩ Ico (max j j') (min j j' + 168) =
      Ico (max j j') (min j j' + 168) := by
    ext t
    simp only [mem_inter, mem_Icc, mem_Ico]
    omega
  rw [sum_congr rfl e, sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hI, Int.card_Ico]
  have h1 : ((min j j' + 168 - max j j').toNat : ℤ) = max 0 (168 - |j - j'|) := by
    rcases le_total j j' with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by omega)]
      omega
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by omega)]
      omega
  have h2 := congrArg (Int.cast : ℤ → ℝ) h1
  push_cast at h2 ⊢
  exact h2.symm

/-- The grid matrix `W((j − j')/24)` is at least `(192/25)·Id`. -/
theorem kernel_grid_psd (x : ℤ → ℝ) :
    192 / 25 * ∑ j ∈ Icc (0 : ℤ) 768, x j ^ 2 ≤
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
        x j * x j' * kernel (((j - j' : ℤ) : ℝ) / 24) := by
  have e1 : ∀ j ∈ Icc (0 : ℤ) 768, ∀ j' ∈ Icc (0 : ℤ) 768,
      x j * x j' * kernel (((j - j' : ℤ) : ℝ) / 24) =
        17 / 25 / 7 / 168 * ∑ t ∈ Icc (0 : ℤ) 935,
            (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
              (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0) +
          192 / 25 * (if j = j' then x j * x j' else 0) := by
    intro j hj j' hj'
    have hT : ∑ t ∈ Icc (0 : ℤ) 935, (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
        (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0) =
          x j * x j' * max (0 : ℝ) (168 - |((j - j' : ℤ) : ℝ)|) := by
      rw [tent_count hj hj', mul_sum]
      exact sum_congr rfl fun t _ => by ring
    have hδ : (if j = j' then x j * x j' else 0) =
        x j * x j' * (if j - j' = 0 then (1 : ℝ) else 0) := by
      simp [sub_eq_zero]
    rw [kernel_int, hT, hδ]
    ring
  have e2 : ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
      x j * x j' * kernel (((j - j' : ℤ) : ℝ) / 24) =
        17 / 25 / 7 / 168 * ∑ t ∈ Icc (0 : ℤ) 935,
            (∑ j ∈ Icc (0 : ℤ) 768, x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) ^ 2 +
          192 / 25 * ∑ j ∈ Icc (0 : ℤ) 768, x j ^ 2 := by
    have hA : ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768, ∑ t ∈ Icc (0 : ℤ) 935,
        (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
          (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0) =
        ∑ t ∈ Icc (0 : ℤ) 935,
          (∑ j ∈ Icc (0 : ℤ) 768, x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) ^ 2 :=
      calc ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768, ∑ t ∈ Icc (0 : ℤ) 935,
            (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
              (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0)
          = ∑ j ∈ Icc (0 : ℤ) 768, ∑ t ∈ Icc (0 : ℤ) 935, ∑ j' ∈ Icc (0 : ℤ) 768,
            (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
              (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0) :=
            sum_congr rfl fun j _ => sum_comm
        _ = ∑ t ∈ Icc (0 : ℤ) 935, ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
            (x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) *
              (x j' * if j' ≤ t ∧ t < j' + 168 then (1 : ℝ) else 0) := sum_comm
        _ = _ := sum_congr rfl fun t _ => by rw [sq, sum_mul_sum]
    have hB : ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
        (if j = j' then x j * x j' else 0) = ∑ j ∈ Icc (0 : ℤ) 768, x j ^ 2 :=
      sum_congr rfl fun j hj => by rw [sum_ite_eq, if_pos hj, sq]
    rw [sum_congr rfl fun j hj => sum_congr rfl fun j' hj' => e1 j hj j' hj']
    simp only [sum_add_distrib, ← mul_sum]
    rw [hA, hB]
  rw [e2]
  have h0 : 0 ≤ ∑ t ∈ Icc (0 : ℤ) 935,
      (∑ j ∈ Icc (0 : ℤ) 768, x j * if j ≤ t ∧ t < j + 168 then (1 : ℝ) else 0) ^ 2 :=
    sum_nonneg fun t _ => sq_nonneg _
  linarith only [h0]

/-- The grid ordinate is at most the cap `c`. -/
theorem vGrid_le (n : ℤ) : vGrid n ≤ cCharge := min_le_left _ _

/-- The grid envelope vanishes outside the offsets `0, …, 109`. -/
theorem envelope_eq_zero {n : ℤ} (hn : n ∉ Icc (0 : ℤ) 109) : envelope n = 0 := by
  unfold envelope
  split_ifs with h
  · rfl
  · have h110 : (108 : ℤ) ≤ max 0 (n - 2) := by
      rw [mem_Icc] at hn
      omega
    have h108 : (108 : ℝ) ≤ ((max 0 (n - 2) : ℤ) : ℝ) := by exact_mod_cast h110
    exact profile_far (by linarith only [h108])

/-- Along an injective reindexing, the squares of the envelope sum to at most the full sum. -/
theorem sum_sq_envelope_comp_le (s : Finset ℤ) {m : ℤ → ℤ} (hm : Function.Injective m) :
    ∑ j ∈ s, envelope (m j) ^ 2 ≤ ∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2 := by
  calc ∑ j ∈ s, envelope (m j) ^ 2
      = ∑ j ∈ s.filter (fun j => m j ∈ Icc (0 : ℤ) 109), envelope (m j) ^ 2 := by
        rw [sum_filter]
        refine sum_congr rfl fun j _ => ?_
        split_ifs with h
        · rfl
        · rw [envelope_eq_zero h]
          norm_num
    _ = ∑ n ∈ (s.filter (fun j => m j ∈ Icc (0 : ℤ) 109)).image m, envelope n ^ 2 :=
        (sum_image (f := fun n => envelope n ^ 2) fun a _ b _ h => hm h).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
        exact (mem_filter.mp hj).2) fun _ _ _ => sq_nonneg _

/-- `∑ h_j² ≤ c² ∑ₙ envelope(n)²` for the subtracted ordinates
`h_j = vGrid(j − i)·envelope(±(j − k))`. -/
theorem sum_sq_charge_envelope_le (i : ℤ) (right : Bool) (k : ℤ) :
    ∑ j ∈ Icc (0 : ℤ) 768, (vGrid (j - i) * envelope (if right then j - k else k - j)) ^ 2 ≤
      cCharge ^ 2 * ∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2 := by
  have hinj : Function.Injective fun j : ℤ => if right then j - k else k - j := by
    intro j j' h
    cases right <;> simp at h <;> omega
  calc ∑ j ∈ Icc (0 : ℤ) 768, (vGrid (j - i) * envelope (if right then j - k else k - j)) ^ 2
      ≤ ∑ j ∈ Icc (0 : ℤ) 768, cCharge ^ 2 * envelope (if right then j - k else k - j) ^ 2 :=
        sum_le_sum fun j _ => by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (vGrid_nonneg _) (vGrid_le _) 2) (sq_nonneg _)
    _ = cCharge ^ 2 * ∑ j ∈ Icc (0 : ℤ) 768, envelope (if right then j - k else k - j) ^ 2 := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_envelope_comp_le _ hinj) (sq_nonneg _)

/-- The kernel is even. -/
theorem kernel_even (y : ℝ) : kernel (-y) = kernel y := by
  unfold kernel
  rw [abs_neg]

/-- The score is even. -/
theorem zScore_even (y : ℝ) : zScore (-y) = zScore y := by
  unfold zScore vCharge
  rw [kernel_even]

/-- The grid ordinate is even. -/
theorem vGrid_even (n : ℤ) : vGrid (-n) = vGrid n := by
  unfold vGrid
  rw [abs_neg]

/-- The endpoint weight is symmetric about `16`. -/
theorem psi_reflect (y : ℝ) : psi (32 - y) = psi y := by
  unfold psi
  by_cases h : 0 ≤ y ∧ y ≤ 32
  · rw [if_pos h, if_pos ⟨by linarith only [h.2], by linarith only [h.1]⟩, sub_sub_cancel,
      add_comm]
  · rw [if_neg h, if_neg fun h' => h ⟨by linarith only [h'.2], by linarith only [h'.1]⟩]

/-- Reindexing a sum over the nodes by the reflection `j ↦ 768 − j`. -/
theorem sum_Icc_reflect (f : ℤ → ℝ) :
    ∑ j ∈ Icc (0 : ℤ) 768, f (768 - j) = ∑ j ∈ Icc (0 : ℤ) 768, f j :=
  sum_nbij' (fun j => 768 - j) (fun j => 768 - j)
    (fun j hj => by rw [mem_Icc] at hj ⊢; omega) (fun j hj => by rw [mem_Icc] at hj ⊢; omega)
    (fun j _ => by ring) (fun j _ => by ring) fun j _ => rfl

/-- The finite statement behind `grid_lower`: at each centre `i ≤ 384` there are a charge
vector `a` and a level `0 ≤ l ≤ min_j (s·z_j + (Ga)_j)` for which the lower bound of
`quadratic_lower`, with `∑ h_j²` replaced by `c² ∑ₙ envelope(n)²`, exceeds the target at every
orientation and translate of the envelope. `upper-new-cover/check.py` (row `R = 32`) verifies
it in exact arithmetic with margin above `4/1000`. -/
def GridCertificate : Prop :=
  ∀ i ∈ Icc (0 : ℤ) 384, ∃ (a : ℤ → ℝ) (l : ℝ), 0 ≤ l ∧
    (∀ j ∈ Icc (0 : ℤ) 768, l ≤ sCoef * zScore (((j - i : ℤ) : ℝ) / 24) +
      ∑ j' ∈ Icc (0 : ℤ) 768, kernel (((j - j' : ℤ) : ℝ) / 24) * a j') ∧
    ∀ (right : Bool) (k : ℤ),
      32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 +
          ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
            a j * a j' * kernel (((j - j' : ℤ) : ℝ) / 24) +
          2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
            a j * (vGrid (j - i) * envelope (if right then j - k else k - j)) +
          sCoef ^ 2 * cCharge ^ 2 * (∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2) / (192 / 25) <
        2 * (31 - 1 / 10 ^ 5) * l + 2 * cCharge * sCoef ^ 2 * psi ((i : ℝ) / 24)

/-- `grid_lower` at the centres `i ≤ 384`, from the certificate. -/
theorem grid_lower_half (hc : GridCertificate) {u : ℤ → ℝ}
    (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    {i : ℤ} (hi : i ∈ Icc (0 : ℤ) 384) (right : Bool) (k : ℤ) :
    32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 <
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
          u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
          u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
            vGrid (j - i) * envelope (if right then j - k else k - j)) +
        2 * cCharge * sCoef ^ 2 * psi ((i : ℝ) / 24) := by
  obtain ⟨a, l, hl, hlev, hfin⟩ := hc i hi
  have hsymm : ∀ j j' : ℤ, kernel (((j - j' : ℤ) : ℝ) / 24) =
      kernel (((j' - j : ℤ) : ℝ) / 24) := by
    intro j j'
    have e : ((j' - j : ℤ) : ℝ) / 24 = -(((j - j' : ℤ) : ℝ) / 24) := by
      push_cast
      ring
    rw [e, kernel_even]
  have q := quadratic_lower (Icc (0 : ℤ) 768) (fun j j' => kernel (((j - j' : ℤ) : ℝ) / 24))
    (β := 192 / 25) (by norm_num) hsymm kernel_grid_psd
    (fun j => sCoef * zScore (((j - i : ℤ) : ℝ) / 24))
    (fun j => vGrid (j - i) * envelope (if right then j - k else k - j)) hu hl hmass hlev sCoef
  have hn : sCoef ^ 2 * (∑ j ∈ Icc (0 : ℤ) 768,
      (vGrid (j - i) * envelope (if right then j - k else k - j)) ^ 2) / (192 / 25) ≤
        sCoef ^ 2 * cCharge ^ 2 * (∑ n ∈ Icc (0 : ℤ) 109, envelope n ^ 2) / (192 / 25) := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_sq_charge_envelope_le i right k) (sq_nonneg _))
      (by norm_num)
  have ha : ∑ j ∈ Icc (0 : ℤ) 768,
      vGrid (j - i) * envelope (if right then j - k else k - j) * a j =
        ∑ j ∈ Icc (0 : ℤ) 768,
          a j * (vGrid (j - i) * envelope (if right then j - k else k - j)) :=
    sum_congr rfl fun j _ => mul_comm _ _
  have hz : ∑ j ∈ Icc (0 : ℤ) 768, u j * (sCoef * zScore (((j - i : ℤ) : ℝ) / 24) -
      sCoef * (vGrid (j - i) * envelope (if right then j - k else k - j))) =
        sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
          vGrid (j - i) * envelope (if right then j - k else k - j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have f := hfin right k
  rw [ha, hz] at q
  linarith only [q, hn, f]

/-- The plan's `grid_lower` (the `R = 32` grid inequality on 769 nodes) follows from the
finite certificate: `quadratic_lower` at the centres `i ≤ 384`, the reflection `j ↦ 768 − j`
(which swaps the orientation and sends `k` to `768 − k`) at the others. -/
theorem grid_lower_of_certificate (hc : GridCertificate) {u : ℤ → ℝ}
    (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    {i : ℤ} (hi : i ∈ Icc (0 : ℤ) 768) (right : Bool) (k : ℤ) :
    32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 <
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
          u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768,
          u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
            vGrid (j - i) * envelope (if right then j - k else k - j)) +
        2 * cCharge * sCoef ^ 2 * psi ((i : ℝ) / 24) := by
  rw [mem_Icc] at hi
  rcases le_or_gt i 384 with h | h
  · exact grid_lower_half hc hu hmass (mem_Icc.mpr ⟨hi.1, h⟩) right k
  · have key := grid_lower_half hc (u := fun j => u (768 - j))
      (fun j hj => hu _ (by rw [mem_Icc] at hj ⊢; omega))
      (hmass.trans (sum_Icc_reflect u).symm.le) (i := 768 - i)
      (mem_Icc.mpr ⟨by omega, by omega⟩) (!right) (768 - k)
    have h1 : ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
        u (768 - j) * u (768 - j') * kernel (((j - j' : ℤ) : ℝ) / 24) =
          ∑ j ∈ Icc (0 : ℤ) 768, ∑ j' ∈ Icc (0 : ℤ) 768,
            u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24) := by
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_Icc_reflect fun j =>
        ∑ j' ∈ Icc (0 : ℤ) 768, u j * u j' * kernel (((j - j' : ℤ) : ℝ) / 24))
      refine Eq.trans (sum_congr rfl fun j' _ => ?_) (sum_Icc_reflect fun j' =>
        u (768 - j) * u j' * kernel (((768 - j - j' : ℤ) : ℝ) / 24))
      show _ = u (768 - j) * u (768 - j') * kernel (((768 - j - (768 - j') : ℤ) : ℝ) / 24)
      have e : ((768 - j - (768 - j') : ℤ) : ℝ) / 24 = -(((j - j' : ℤ) : ℝ) / 24) := by
        push_cast
        ring
      rw [e, kernel_even]
    have h2 : ∑ j ∈ Icc (0 : ℤ) 768, u (768 - j) *
        (zScore (((j - (768 - i) : ℤ) : ℝ) / 24) - vGrid (j - (768 - i)) *
          envelope (if (!right) = true then j - (768 - k) else 768 - k - j)) =
        ∑ j ∈ Icc (0 : ℤ) 768, u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
          vGrid (j - i) * envelope (if right then j - k else k - j)) := by
      refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_Icc_reflect fun j =>
        u j * (zScore (((j - i : ℤ) : ℝ) / 24) -
          vGrid (j - i) * envelope (if right then j - k else k - j)))
      show _ = u (768 - j) * (zScore (((768 - j - i : ℤ) : ℝ) / 24) -
          vGrid (768 - j - i) * envelope (if right then 768 - j - k else k - (768 - j)))
      have hz : zScore (((j - (768 - i) : ℤ) : ℝ) / 24) =
          zScore (((768 - j - i : ℤ) : ℝ) / 24) := by
        have e : ((j - (768 - i) : ℤ) : ℝ) / 24 = -(((768 - j - i : ℤ) : ℝ) / 24) := by
          push_cast
          ring
        rw [e, zScore_even]
      have hv : vGrid (j - (768 - i)) = vGrid (768 - j - i) := by
        have e : j - (768 - i) = -(768 - j - i) := by ring
        rw [e, vGrid_even]
      have he : (if (!right) = true then j - (768 - k) else 768 - k - j) =
          if right then 768 - j - k else k - (768 - j) := by
        cases right <;> simp <;> ring
      rw [hz, hv, he]
    have h3 : psi (((768 - i : ℤ) : ℝ) / 24) = psi ((i : ℝ) / 24) := by
      have e : ((768 - i : ℤ) : ℝ) / 24 = 32 - (i : ℝ) / 24 := by
        push_cast
        ring
      rw [e, psi_reflect]
    rw [h1, h2, h3] at key
    exact key

end ErdosSwarm.Erdos530Gap103
