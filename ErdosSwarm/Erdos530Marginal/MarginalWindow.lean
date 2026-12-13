import ErdosSwarm.Erdos530Marginal.EndpointWeight

/-!
# Lemma 2 of the squared-marginal plan: the marginal window (Erdős #530)

Equation (5) of `experiments/erdos530/upper-push/NOTES.md`: for a terminal graph on
`U ⊆ [1, M]`, a selection rule with marginals `p_v` at retention `0 < r < 1`, and a natural
window `W > 0`,
`(∑ p_v)² ≤ d(r) (M + W) (1 + (|U| + 2V + D)/W)`.

`window_core` proves this for any nonnegative `p` that satisfies Lemma 1 (`∑ w_v p_v² ≤ δ α_w`)
for every natural weight, given the endpoint-weight bound (6). Gap93's sliding window
`window_ineq` at width `W` and `quad_split` reduce it to the pair sums `P(d)` over ordered
pairs at distance `d`. Let `A₀ = {d : P(d) > 2δ}`. AM–GM, Lemma 1 with the endpoint weights
and (6) give `∑_{A₀} (P(d) − 2δ) ≤ δ(2V + D)`, and Lemma 1 with unit weights bounds the
diagonal by `δ|U|`. The triangular sum `two_mul_sum_tri_le` handles the rest.
`marginal_window_of_sq` specializes it to the marginals with L2a's `endpoint_weight`, taking
Lemma 1 for every weight as a hypothesis.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93.GroupWindowProof (window_ineq quad_split two_mul_sum_tri_le)
open scoped Classical

noncomputable section

namespace MarginalWindowProof

/-- AM–GM over the ordered pairs at distances in `A₀`. -/
theorem pair_sum_le_endpoint (U A₀ : Finset ℕ) (p : ℕ → ℝ) :
    ∑ d ∈ A₀, ∑ x ∈ (U ×ˢ U).filter (fun x => Nat.dist x.1 x.2 = d), p x.1 * p x.2 ≤
      ∑ v ∈ U, ((U.filter fun z => Nat.dist z v ∈ A₀).card : ℝ) * p v ^ 2 := by
  set E := ∑ v ∈ U, ((U.filter fun z => Nat.dist z v ∈ A₀).card : ℝ) * p v ^ 2
  have h1 : ∑ d ∈ A₀, ∑ x ∈ (U ×ˢ U).filter (fun x => Nat.dist x.1 x.2 = d), p x.1 * p x.2 =
      ∑ a ∈ U, ∑ b ∈ U, if Nat.dist a b ∈ A₀ then p a * p b else 0 := by
    simp_rw [sum_filter]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_ite_eq]
  have hcount : ∀ v ∈ U, ((U.filter fun z => Nat.dist z v ∈ A₀).card : ℝ) * p v ^ 2 =
      ∑ z ∈ U, if Nat.dist z v ∈ A₀ then p v ^ 2 else 0 := by
    intro v _
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  have hX : ∑ a ∈ U, ∑ b ∈ U, (if Nat.dist a b ∈ A₀ then p a ^ 2 else 0) = E := by
    refine sum_congr rfl fun a ha => ?_
    rw [hcount a ha]
    exact sum_congr rfl fun b _ => by rw [Nat.dist_comm]
  have hY : ∑ a ∈ U, ∑ b ∈ U, (if Nat.dist a b ∈ A₀ then p b ^ 2 else 0) = E := by
    rw [sum_comm]
    exact sum_congr rfl fun b hb => (hcount b hb).symm
  rw [h1]
  calc ∑ a ∈ U, ∑ b ∈ U, (if Nat.dist a b ∈ A₀ then p a * p b else 0)
      ≤ ∑ a ∈ U, ∑ b ∈ U, ((if Nat.dist a b ∈ A₀ then p a ^ 2 else 0) +
          (if Nat.dist a b ∈ A₀ then p b ^ 2 else 0)) / 2 := by
        gcongr with a _ b _
        split_ifs
        · nlinarith [sq_nonneg (p a - p b)]
        · simp
    _ = E := by
        simp_rw [← sum_div, sum_add_distrib, hX, hY]
        ring

/-- With unit weights, `α_w(G[U]) ≤ |U|`. -/
theorem alphaW_one_le (G : SimpleGraph ℕ) (U : Finset ℕ) :
    alphaW G (fun _ => 1) U ≤ U.card := by
  unfold alphaW
  refine Finset.sup_le fun S hS => ?_
  simp only [sum_const, smul_eq_mul, mul_one]
  exact card_le_card (mem_powerset.1 (mem_filter.1 hS).1)

theorem marg_nonneg (U : Finset ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (sel : Finset ℕ → Finset ℕ) (v : ℕ) : 0 ≤ marg U b sel v := by
  unfold marg bern
  have h1b : 0 ≤ 1 - b := by linarith
  refine sum_nonneg fun S _ => mul_nonneg (by positivity) ?_
  dsimp only
  split_ifs <;> norm_num

theorem dq_nonneg {b : ℝ} (hb0 : 0 ≤ b) : 0 ≤ dq b := by
  unfold dq
  positivity

/-- The core of Lemma 2 for any nonnegative `p` satisfying L1 for every weight and any
endpoint-weight bound (L2a). -/
theorem window_core {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D δ : ℝ} {p : ℕ → ℝ}
    (hU : U ⊆ host M) (hW : 0 < W) (hδ : 0 ≤ δ) (hp : ∀ v ∈ U, 0 ≤ p v)
    (hL1 : ∀ w : ℕ → ℕ, ∑ v ∈ U, (w v : ℝ) * p v ^ 2 ≤ δ * alphaW G w U)
    (hend : ∀ A₀ ⊆ Icc 1 M,
      (alphaW G (fun v => (U.filter fun z => Nat.dist z v ∈ A₀).card) U : ℝ) ≤
        2 * A₀.card + 2 * V + D) :
    (∑ v ∈ U, p v) ^ 2 ≤ δ * (M + W) * (1 + (U.card + 2 * V + D) / W) := by
  set P : ℕ → ℝ := fun d =>
    ∑ x ∈ (U ×ˢ U).filter (fun x => Nat.dist x.1 x.2 = d), p x.1 * p x.2 with hPdef
  have hwin := window_ineq hW hU p
  rw [quad_split hU p] at hwin
  set Q := (W : ℝ) * ∑ x ∈ U, p x ^ 2 + ∑ d ∈ Icc 1 M, ((W - d : ℕ) : ℝ) * P d with hQ
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  -- the diagonal
  have hdiag : ∑ x ∈ U, p x ^ 2 ≤ δ * U.card := by
    have h := hL1 fun _ => 1
    simp only [Nat.cast_one, one_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ)
    exact_mod_cast alphaW_one_le G U
  -- the heavy distances
  set A₀ := (Icc 1 M).filter fun d => 2 * δ < P d with hA₀
  have hheavy : ∑ d ∈ A₀, P d ≤ δ * (2 * A₀.card + 2 * V + D) := by
    refine (pair_sum_le_endpoint U A₀ p).trans ?_
    refine (hL1 _).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    exact_mod_cast hend A₀ (filter_subset _ _)
  have htri : 2 * ∑ d ∈ Icc 1 M, ((W - d : ℕ) : ℝ) ≤ (W : ℝ) * ((W : ℝ) - 1) := by
    have h := two_mul_sum_tri_le M W
    have h' : ((2 * ∑ d ∈ Icc 1 M, (W - d) : ℕ) : ℝ) ≤ ((W * (W - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ W)] at h'
    exact h'
  have hpt : ∀ d ∈ Icc 1 M, ((W - d : ℕ) : ℝ) * P d ≤
      2 * δ * ((W - d : ℕ) : ℝ) + if 2 * δ < P d then (W : ℝ) * (P d - 2 * δ) else 0 := by
    intro d _
    have hWd : ((W - d : ℕ) : ℝ) ≤ W := by exact_mod_cast Nat.sub_le W d
    have hWd0 : (0 : ℝ) ≤ ((W - d : ℕ) : ℝ) := Nat.cast_nonneg _
    split_ifs with h
    · nlinarith
    · nlinarith
  have hoff : ∑ d ∈ Icc 1 M, ((W - d : ℕ) : ℝ) * P d ≤
      δ * ((W : ℝ) * ((W : ℝ) - 1)) + W * (δ * (2 * V + D)) := by
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← mul_sum, sum_sub_distrib, sum_const,
      nsmul_eq_mul]
    have h2 : ∑ d ∈ A₀, P d - (A₀.card : ℝ) * (2 * δ) ≤ δ * (2 * V + D) := by
      nlinarith [hheavy]
    nlinarith [mul_le_mul_of_nonneg_left htri hδ, mul_le_mul_of_nonneg_left h2 hWr.le]
  have hQle : Q ≤ δ * W * (W + (U.card + 2 * V + D)) := by
    have := mul_le_mul_of_nonneg_left hdiag hWr.le
    nlinarith
  have hQ0 : 0 ≤ Q := by
    refine add_nonneg (mul_nonneg hWr.le (sum_nonneg fun x _ => sq_nonneg _))
      (sum_nonneg fun d _ => mul_nonneg (Nat.cast_nonneg _) ?_)
    refine sum_nonneg fun x hx => ?_
    have hx' := mem_product.1 (mem_filter.1 hx).1
    exact mul_nonneg (hp _ hx'.1) (hp _ hx'.2)
  have hMW : ((M + W - 1 : ℕ) : ℝ) ≤ (M : ℝ) + W := by
    have : M + W - 1 ≤ M + W := Nat.sub_le _ _
    exact_mod_cast this
  have key : ((W : ℝ) * ∑ v ∈ U, p v) ^ 2 ≤ δ * (M + W) * (W * (W + (U.card + 2 * V + D))) := by
    calc ((W : ℝ) * ∑ v ∈ U, p v) ^ 2 ≤ ((M + W - 1 : ℕ) : ℝ) * Q := hwin
      _ ≤ ((M : ℝ) + W) * Q := mul_le_mul_of_nonneg_right hMW hQ0
      _ ≤ ((M : ℝ) + W) * (δ * W * (W + (U.card + 2 * V + D))) :=
          mul_le_mul_of_nonneg_left hQle (by positivity)
      _ = δ * (M + W) * (W * (W + (U.card + 2 * V + D))) := by ring
  have hgoal : δ * (M + W) * (1 + (U.card + 2 * V + D) / W) =
      δ * (M + W) * (W * (W + (U.card + 2 * V + D))) / (W : ℝ) ^ 2 := by
    field_simp
  rw [hgoal, le_div_iff₀ (by positivity)]
  nlinarith [key]

end MarginalWindowProof

/-- L2 (Lemma 2), (5), from L1 for every natural weight (`squared_marginals`) and L2a
(`endpoint_weight`). The hypotheses `hM` and `hsel` of Plan.lean's `marginal_window` are not
needed here: `hsel` enters only through `hL1`. -/
theorem marginal_window_of_sq {M W : ℕ} {G : SimpleGraph ℕ} {U : Finset ℕ} {V D : ℝ}
    {sel : Finset ℕ → Finset ℕ} {r : ℝ} (_hM : 0 < M) (hU : U ⊆ host M)
    (hT : TerminalPacking M G U V D) (_hsel : Selection G U sel) (hr0 : 0 < r) (hr1 : r < 1)
    (hW : 0 < W)
    (hL1 : ∀ w : ℕ → ℕ, ∑ v ∈ U, (w v : ℝ) * marg U r sel v ^ 2 ≤ dq r * alphaW G w U) :
    (∑ v ∈ U, marg U r sel v) ^ 2 ≤
      dq r * (M + W) * (1 + (U.card + 2 * V + D) / W) :=
  MarginalWindowProof.window_core hU hW (MarginalWindowProof.dq_nonneg hr0.le)
    (fun v _ => MarginalWindowProof.marg_nonneg U hr0.le hr1.le sel v) hL1
    (fun _ hA => endpoint_weight hU hT hA)

end

end ErdosSwarm.Erdos530Marginal
