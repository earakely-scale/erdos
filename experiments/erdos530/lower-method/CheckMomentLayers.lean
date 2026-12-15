import ErdosSwarm

/-!
# Check: Erdős #530, the layered two-moment occupation bound and its `2/(3√3)` ceiling

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos530/lower-method/CheckMomentLayers.lean`

Formula (2) of `experiments/erdos530/lower-method/NOTES.md`.
-/

open Finset ErdosSwarm.Erdos530MomentLayers

-- 1. The pointwise layer inequality, for integer `r ≥ 1`.
example (k r : ℕ) (hr : 0 < r) : 2 * k * r ≤ k * (k + 1) + r * (r - 1) :=
  two_mul_le_layer k r hr

-- 2. The weighted form: `E[2kR − R(R−1)] ≤ k(k+1)·Pr(R > 0)`.
example {Ω : Type*} (W : Finset Ω) (w : Ω → ℝ) (hw : ∀ ω ∈ W, 0 ≤ w ω) (R : Ω → ℕ) (k : ℕ) :
    ∑ ω ∈ W, w ω * (2 * k * (R ω : ℝ) - (R ω : ℝ) * ((R ω : ℝ) - 1)) ≤
      (k * (k + 1) : ℝ) * ∑ ω ∈ W.filter (fun ω => 0 < R ω), w ω :=
  layer_expect_le W w hw R k

-- The counting form for the nonempty fibres of a map on a finite set.
example {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (k : ℕ) :
    2 * k * A.card ≤ k * (k + 1) * (A.image f).card +
      ∑ b ∈ A.image f, (A.filter fun a => f a = b).card * ((A.filter fun a => f a = b).card - 1) :=
  two_mul_card_le_layer A f k

-- 3. Each layer's squared coefficient is at most `8/27`.
example {k μ : ℝ} (hk : 1 ≤ k) (hμ0 : 0 ≤ μ) (hμk : μ ≤ k) :
    μ * (2 * k - μ) ^ 2 / (k * (k + 1)) ^ 2 ≤ 8 / 27 :=
  layer_coeff_sq_le hk hμ0 hμk

-- Equality at `k = 1`, `μ = 2/3`, so `8/27` is the exact maximum.
example : (2 / 3 : ℝ) * (2 * 1 - 2 / 3) ^ 2 / (1 * (1 + 1)) ^ 2 = 8 / 27 := by norm_num

-- With `δ = 1/2` the best coefficient is `√((1/2)·(8/27)) = 2/(3√3) = c₀`.
example : Real.sqrt ((1 / 2) * (8 / 27)) = 2 / (3 * Real.sqrt 3) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  rw [show (1 / 2 : ℝ) * (8 / 27) = (2 / (3 * Real.sqrt 3)) ^ 2 by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  exact Real.sqrt_sq (by positivity)

-- A small law on `Fin 3`: R = 0, 1, 2 with weights 1/2, 1/3, 1/6, at k = 1.
-- E[2R − R(R−1)] = 2/3 + 2/6 = 1 and 2·Pr(R > 0) = 1: equality, since all positive mass
-- sits at k and k + 1.
example : ∑ ω ∈ (univ : Finset (Fin 3)),
      (![1/2, 1/3, 1/6] : Fin 3 → ℝ) ω * (2 * (1 : ℕ) * ((ω : ℕ) : ℝ) - ((ω : ℕ) : ℝ) *
        (((ω : ℕ) : ℝ) - 1)) ≤
      ((1 : ℕ) * ((1 : ℕ) + 1) : ℝ) *
        ∑ ω ∈ (univ : Finset (Fin 3)).filter (fun ω : Fin 3 => 0 < (ω : ℕ)),
          (![1/2, 1/3, 1/6] : Fin 3 → ℝ) ω :=
  layer_expect_le (univ : Finset (Fin 3)) _ (fun ω _ => by fin_cases ω <;> norm_num)
    (fun ω : Fin 3 => (ω : ℕ)) 1

-- The two sides of that instance, evaluated.
example : ∑ ω : Fin 3, (![1/2, 1/3, 1/6] : Fin 3 → ℝ) ω * (2 * (ω : ℕ) - (ω : ℕ) * ((ω : ℕ) - 1))
    = 1 := by
  simp [Fin.sum_univ_three]; norm_num

/--
info: 'ErdosSwarm.Erdos530MomentLayers.two_mul_le_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_le_layer

/--
info: 'ErdosSwarm.Erdos530MomentLayers.two_mul_card_le_layer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_card_le_layer

/--
info: 'ErdosSwarm.Erdos530MomentLayers.layer_expect_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms layer_expect_le

/--
info: 'ErdosSwarm.Erdos530MomentLayers.layer_coeff_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms layer_coeff_sq_le
