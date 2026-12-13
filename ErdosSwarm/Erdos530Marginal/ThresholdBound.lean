import ErdosSwarm.Erdos530Marginal.SquaredMarginals

/-!
# The threshold bound of the squared-marginal plan from L1b and L1c (brief L1d)

Brief L1d of `PLAN.md` (Erdős #530, `ℓ(N) < (41/50)√N`), with the weighted graph mean L1b and
the thinning identity L1c taken as hypotheses:

* `bern_const`, `bern_add`, `bern_const_mul`, `bern_sum` and `bern_sum_mem` are the linearity
  of the Bernoulli sum `bern`. In particular, `E w(S) = b · w(U)`.
* `alphaW_mono_set`, `alphaW_mono_weight` and `le_alphaW` say that `α_w(G[T])` is monotone in
  `T` and in `w`, and bounds the weight of every independent subset of `T`.
* `threshold_bound_of_mean` is (4): `∑ w_v (p_v − u)₊ ≤ (1 − u/b)² α_w(G)` for
  `0 ≤ u ≤ b(1 − b)`. Put `a = 1 − u/b` and `c = b/a`, so `b = ca` and `a, c ∈ [0, 1]`. Take
  the weights `w'_v = w_v · 1{p_v > u}`. Then `∑ w'_v p_v = E w'(sel S) ≤ E α_{w'}(G[S])`. By L1c
  this is a Bernoulli(`a`) subset `S` of a Bernoulli(`c`) subset `T` of `U`. L1b on `T` gives
  `a² α_{w'}(G[T]) + a(1 − a) w'(T)`. Averaging over `T` leaves
  `a² α_{w'}(G) + c a (1 − a) w'(U) = a² α_{w'}(G) + u w'(U)`.
-/

namespace ErdosSwarm.Erdos530Marginal

open Finset
open scoped Classical

noncomputable section

/-- `bern` agrees on functions that agree on the subsets of `U`. -/
theorem bern_congr (U : Finset ℕ) (b : ℝ) {f g : Finset ℕ → ℝ} (hfg : ∀ S ⊆ U, f S = g S) :
    bern U b f = bern U b g :=
  sum_congr rfl fun S hS => by rw [hfg S (mem_powerset.1 hS)]

/-- The Bernoulli probabilities sum to one. -/
theorem bern_const (U : Finset ℕ) (b k : ℝ) : bern U b (fun _ => k) = k := by
  unfold bern
  rw [← sum_mul, sum_pow_mul_eq_add_pow]
  simp

theorem bern_add (U : Finset ℕ) (b : ℝ) (f g : Finset ℕ → ℝ) :
    bern U b (fun S => f S + g S) = bern U b f + bern U b g := by
  unfold bern
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

theorem bern_const_mul (U : Finset ℕ) (b k : ℝ) (f : Finset ℕ → ℝ) :
    bern U b (fun S => k * f S) = k * bern U b f := by
  unfold bern
  rw [mul_sum]
  exact sum_congr rfl fun S _ => by ring

theorem bern_sum {ι : Type*} (s : Finset ι) (U : Finset ℕ) (b : ℝ) (g : ι → Finset ℕ → ℝ) :
    bern U b (fun S => ∑ i ∈ s, g i S) = ∑ i ∈ s, bern U b (g i) := by
  unfold bern
  rw [sum_comm]
  exact sum_congr rfl fun S _ => by rw [mul_sum]

/-- `E x(S) = b · x(U)` for a Bernoulli(`b`) subset `S` of `U`. -/
theorem bern_sum_mem (U : Finset ℕ) (b : ℝ) (x : ℕ → ℝ) :
    bern U b (fun S => ∑ v ∈ S, x v) = b * ∑ v ∈ U, x v := by
  rw [bern_congr U b (g := fun S => ∑ v ∈ U, x v * (if v ∈ S then 1 else 0)) fun S hS => by
      rw [← sum_subset hS fun v _ hv => by rw [if_neg hv, mul_zero]]
      exact sum_congr rfl fun v hv => by rw [if_pos hv, mul_one],
    bern_sum, mul_sum]
  exact sum_congr rfl fun v hv => by rw [bern_const_mul, bern_mem hv, mul_comm]

/-- `α_w(G[T])` is monotone in `T`. -/
theorem alphaW_mono_set (G : SimpleGraph ℕ) (w : ℕ → ℕ) {T U : Finset ℕ} (h : T ⊆ U) :
    alphaW G w T ≤ alphaW G w U := by
  unfold alphaW
  exact sup_mono (filter_subset_filter _ (powerset_mono.2 h))

/-- An independent subset of `T` has weight at most `α_w(G[T])`. -/
theorem le_alphaW (G : SimpleGraph ℕ) (w : ℕ → ℕ) {S T : Finset ℕ} (hST : S ⊆ T)
    (hS : G.IsIndepSet (S : Set ℕ)) : ∑ v ∈ S, w v ≤ alphaW G w T := by
  unfold alphaW
  exact le_sup (f := fun S : Finset ℕ => ∑ v ∈ S, w v) (mem_filter.2 ⟨mem_powerset.2 hST, hS⟩)

/-- `α_w(G[T])` is monotone in `w`. -/
theorem alphaW_mono_weight (G : SimpleGraph ℕ) {w' w : ℕ → ℕ} (hw : ∀ v, w' v ≤ w v)
    (T : Finset ℕ) : alphaW G w' T ≤ alphaW G w T := by
  unfold alphaW
  refine Finset.sup_le fun S hS => le_trans (sum_le_sum fun v _ => hw v) ?_
  exact le_sup (f := fun S : Finset ℕ => ∑ v ∈ S, w v) hS

/-- L1d, the threshold bound (4), from L1b (`hmean`, the weighted graph mean on every subset of
the sites at every weight) and L1c (`hthin`, thinning on `U`). -/
theorem threshold_bound_of_mean (G : SimpleGraph ℕ) (w : ℕ → ℕ) (U : Finset ℕ)
    {sel : Finset ℕ → Finset ℕ} (hsel : Selection G U sel) {b u : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ b * (1 - b))
    (hmean : ∀ (w' : ℕ → ℕ) (T : Finset ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
      bern T a (fun S => (alphaW G w' S : ℝ)) ≤
        a ^ 2 * alphaW G w' T + a * (1 - a) * ∑ v ∈ T, (w' v : ℝ))
    (hthin : ∀ (a c : ℝ) (f : Finset ℕ → ℝ),
      bern U (a * c) f = bern U a (fun T => bern T c f)) :
    ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 ≤ (1 - u / b) ^ 2 * alphaW G w U := by
  set a := 1 - u / b with ha
  set c := b / a with hc
  have hub : u / b ≤ 1 - b := by rw [div_le_iff₀ hb0]; linarith
  have hba : b ≤ a := by rw [ha]; linarith
  have ha0 : 0 < a := lt_of_lt_of_le hb0 hba
  have ha1 : a ≤ 1 := by rw [ha]; linarith [div_nonneg hu0 hb0.le]
  have hc0 : 0 ≤ c := div_nonneg hb0.le ha0.le
  have hc1 : c ≤ 1 := by rw [hc, div_le_one ha0]; exact hba
  have hca : c * a = b := by rw [hc]; field_simp
  have hu : c * (a * (1 - a)) = u := by
    rw [← mul_assoc, hca, ha]; field_simp; ring
  -- the threshold weights `w'_v = w_v 1{p_v > u}`
  set w' : ℕ → ℕ := fun v => if u < marg U b sel v then w v else 0 with hw'
  have hw'le : ∀ v, w' v ≤ w v := fun v => by
    simp only [hw']; split_ifs <;> omega
  have hpos : ∑ v ∈ U, (w v : ℝ) * max (marg U b sel v - u) 0 =
      ∑ v ∈ U, (w' v : ℝ) * marg U b sel v - u * ∑ v ∈ U, (w' v : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    simp only [hw']
    split_ifs with h
    · rw [max_eq_left (by linarith)]; ring
    · rw [max_eq_right (by linarith)]; simp
  -- `∑ w'_v p_v = E w'(sel S) ≤ E α_{w'}(G[S])`
  have hsel_le : ∑ v ∈ U, (w' v : ℝ) * marg U b sel v ≤
      bern U b (fun S => (alphaW G w' S : ℝ)) := by
    have hlin : ∑ v ∈ U, (w' v : ℝ) * marg U b sel v =
        bern U b (fun S => ∑ v ∈ U, (w' v : ℝ) * (if v ∈ sel S then 1 else 0)) := by
      rw [bern_sum]
      exact sum_congr rfl fun v _ => by rw [bern_const_mul]; rfl
    rw [hlin]
    refine bern_mono U hb0.le hb1.le fun S hS => ?_
    have hsub : sel S ⊆ U := (hsel S hS).1.trans hS
    rw [← sum_subset hsub fun v _ hv => by rw [if_neg hv, mul_zero]]
    rw [sum_congr rfl fun v hv => by rw [if_pos hv, mul_one]]
    exact_mod_cast le_alphaW G w' (hsel S hS).1 (hsel S hS).2
  -- two-stage retention: `T ~ Bern(c)`, then `S ~ Bern(a)` inside `T`
  have htwo : bern U b (fun S => (alphaW G w' S : ℝ)) ≤
      a ^ 2 * alphaW G w' U + u * ∑ v ∈ U, (w' v : ℝ) := by
    rw [← hca, hthin c a]
    calc bern U c (fun T => bern T a fun S => (alphaW G w' S : ℝ))
        ≤ bern U c (fun T => a ^ 2 * (alphaW G w' T : ℝ) +
            a * (1 - a) * ∑ v ∈ T, (w' v : ℝ)) :=
          bern_mono U hc0 hc1 fun T _ => hmean w' T a ha0.le ha1
      _ = a ^ 2 * bern U c (fun T => (alphaW G w' T : ℝ)) +
            a * (1 - a) * (c * ∑ v ∈ U, (w' v : ℝ)) := by
          rw [bern_add, bern_const_mul, bern_const_mul, bern_sum_mem]
      _ ≤ a ^ 2 * (alphaW G w' U : ℝ) + u * ∑ v ∈ U, (w' v : ℝ) := by
          have hT : bern U c (fun T => (alphaW G w' T : ℝ)) ≤ alphaW G w' U := by
            refine le_trans (bern_mono U hc0 hc1 (g := fun _ => (alphaW G w' U : ℝ))
              fun T hT => ?_) (bern_const U c _).le
            exact_mod_cast alphaW_mono_set G w' hT
          rw [← hu]
          nlinarith [sq_nonneg a]
  have hα : (alphaW G w' U : ℝ) ≤ alphaW G w U := by
    exact_mod_cast alphaW_mono_weight G hw'le U
  rw [hpos]
  nlinarith [sq_nonneg a]

end

end ErdosSwarm.Erdos530Marginal
