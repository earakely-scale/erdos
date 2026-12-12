import Mathlib
import FormalConjectures.ErdosProblems.«1028»

/-!
# Erdős #1028: Erdős's upper bound `H n ≪ n^{3/2}`

FC `Erdos1028.erdos_1028.variants.upper_bound` states `H n ≪ n^{3/2}`, where `H n` is the least
`m` such that some `±1` colouring `f` of the pairs keeps every imbalance
`|∑_{x<y ∈ X} f x y|` of a set `X ⊆ {1, …, n}` at most `m`.

This is Erdős's first-moment (counting) argument. Encode a colouring of `Q = [1, n]²` by its set
`S ⊆ Q` of `+1` pairs, with sign `colSign S e = ±1`. For a set `X`, the signed sum is
`D_X(S) = ∑_{e ∈ Q} w_X(e) · colSign S e` with `w_X(x, y) = 1` if `x < y` lie in `X`, else `0`.

* Exponential moment (`sum_exp_colSign_le`): for weights `|w| ≤ 1`,
  `∑_S exp(λ · D(S)) = ∏_e (e^{λ w_e} + e^{-λ w_e}) ≤ (2 e^{λ²/2})^{|Q|}`
  by `Finset.prod_add` and `cosh x ≤ exp(x²/2)`.
* Markov counting (`card_bad_mul_exp_le`): `#{S : t < |D(S)|} · e^{λ t} ≤ 2 (2 e^{λ²/2})^{|Q|}`.
* Union bound over the `2^n` sets `X` with `λ = 1/√n`, `t = 4 n √n`, `|Q| = n²`: the bad
  colourings number at most `2^{n²} · 2^{n+1} e^{n/2 - 4n} < 2^{n²}`, because `4 < e^{7/2}`.
  So some colouring has every imbalance at most `4 n √n` (`exists_good_colouring`).

Hence `H n ≤ ⌈4 n √n⌉₊` (`H_le_ceil`) and `H n ≤ 5 n^{3/2}` for every `n ≥ 1` (`H_le`).
-/

namespace ErdosSwarm.Erdos1028

open Finset Filter Real _root_.Erdos1028

/-- The sign `±1` of `e` under the colouring whose `+1` elements form the set `S`. -/
def colSign {α : Type*} [DecidableEq α] (S : Finset α) (e : α) : ℝ := if e ∈ S then 1 else -1

/-- Exponential moment of a signed sum, summed over all colourings `S ⊆ P`:
`∑_S exp(λ ∑_e w_e · colSign S e) ≤ (2 exp(λ²/2))^{|P|}` when every `|w_e| ≤ 1`. -/
theorem sum_exp_colSign_le {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ e, |w e| ≤ 1) (l : ℝ) :
    ∑ S ∈ P.powerset, exp (l * ∑ e ∈ P, w e * colSign S e) ≤
      (2 * exp (l ^ 2 / 2)) ^ P.card := by
  have h1 : ∀ S ∈ P.powerset, exp (l * ∑ e ∈ P, w e * colSign S e) =
      (∏ e ∈ S, exp (l * w e)) * ∏ e ∈ P \ S, exp (-(l * w e)) := by
    intro S hS
    rw [mem_powerset] at hS
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_sdiff hS, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      simp [colSign, he]
    · refine Finset.prod_congr rfl fun e he => ?_
      simp [colSign, (mem_sdiff.mp he).2]
  rw [Finset.sum_congr rfl h1, ← Finset.prod_add]
  calc ∏ e ∈ P, (exp (l * w e) + exp (-(l * w e))) ≤ ∏ _e ∈ P, 2 * exp (l ^ 2 / 2) := by
        refine Finset.prod_le_prod (fun e _ => by positivity) fun e _ => ?_
        have hc := Real.cosh_le_exp_half_sq (l * w e)
        rw [Real.cosh_eq] at hc
        have hw2 : w e ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one]; exact hw e
        have hsq : (l * w e) ^ 2 ≤ l ^ 2 := by
          rw [mul_pow]
          nlinarith [mul_nonneg (sq_nonneg l) (sub_nonneg.mpr hw2)]
        have := Real.exp_le_exp.mpr (by linarith : (l * w e) ^ 2 / 2 ≤ l ^ 2 / 2)
        linarith
    _ = (2 * exp (l ^ 2 / 2)) ^ P.card := Finset.prod_const _

/-- Markov counting: the colourings with `t < |D(S)|` number at most
`2 (2 exp(λ²/2))^{|P|} / exp(λ t)`. -/
theorem card_bad_mul_exp_le {α : Type*} [DecidableEq α] (P : Finset α) (w : α → ℝ)
    (hw : ∀ e, |w e| ≤ 1) {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    ((P.powerset.filter (fun S => t < |∑ e ∈ P, w e * colSign S e|)).card : ℝ) *
        exp (l * t) ≤ 2 * (2 * exp (l ^ 2 / 2)) ^ P.card := by
  have hneg : ∀ e, |(-w e)| ≤ 1 := fun e => by rw [abs_neg]; exact hw e
  have key : ∀ S, t < |∑ e ∈ P, w e * colSign S e| →
      exp (l * t) ≤ exp (l * ∑ e ∈ P, w e * colSign S e) +
        exp (l * ∑ e ∈ P, (-w e) * colSign S e) := by
    intro S hS
    have hD : ∑ e ∈ P, (-w e) * colSign S e = -∑ e ∈ P, w e * colSign S e := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [hD]
    have h1 := Real.exp_pos (l * ∑ e ∈ P, w e * colSign S e)
    have h2 := Real.exp_pos (l * -∑ e ∈ P, w e * colSign S e)
    rcases abs_cases (∑ e ∈ P, w e * colSign S e) with ⟨hD', _⟩ | ⟨hD', _⟩
    · rw [hD'] at hS
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS.le hl)
      linarith
    · rw [hD'] at hS
      have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS.le hl)
      linarith
  calc ((P.powerset.filter (fun S => t < |∑ e ∈ P, w e * colSign S e|)).card : ℝ) *
        exp (l * t)
      = ∑ S ∈ P.powerset.filter (fun S => t < |∑ e ∈ P, w e * colSign S e|), exp (l * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ P.powerset.filter (fun S => t < |∑ e ∈ P, w e * colSign S e|),
          (exp (l * ∑ e ∈ P, w e * colSign S e) +
            exp (l * ∑ e ∈ P, (-w e) * colSign S e)) :=
        Finset.sum_le_sum fun S hS => key S (Finset.mem_filter.mp hS).2
    _ ≤ ∑ S ∈ P.powerset,
          (exp (l * ∑ e ∈ P, w e * colSign S e) +
            exp (l * ∑ e ∈ P, (-w e) * colSign S e)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => by positivity
    _ = ∑ S ∈ P.powerset, exp (l * ∑ e ∈ P, w e * colSign S e) +
          ∑ S ∈ P.powerset, exp (l * ∑ e ∈ P, (-w e) * colSign S e) :=
        Finset.sum_add_distrib
    _ ≤ (2 * exp (l ^ 2 / 2)) ^ P.card + (2 * exp (l ^ 2 / 2)) ^ P.card :=
        add_le_add (sum_exp_colSign_le P w hw l) (sum_exp_colSign_le P (fun e => -w e) hneg l)
    _ = 2 * (2 * exp (l ^ 2 / 2)) ^ P.card := by ring

/-- The weight of the pair `e = (x, y)` in the signed sum of `X`: `1` if `x < y` both lie in `X`,
else `0`. -/
def pairWeight (X : Finset ℕ) (e : ℕ × ℕ) : ℝ :=
  if e.1 ∈ X ∧ e.2 ∈ X ∧ e.1 < e.2 then 1 else 0

theorem abs_pairWeight_le (X : Finset ℕ) (e : ℕ × ℕ) : |pairWeight X e| ≤ 1 := by
  unfold pairWeight; split_ifs <;> simp

/-- Union bound: if every element of `A` satisfies `p X` for some `X ∈ T`, then `|A|` is at most
`∑_{X ∈ T} |A.filter (p X)|`. -/
theorem card_le_sum_card_filter {β γ : Type*} [DecidableEq γ] (T : Finset β) (A : Finset γ)
    (p : β → γ → Prop) [∀ X, DecidablePred (p X)] (h : ∀ S ∈ A, ∃ X ∈ T, p X S) :
    A.card ≤ ∑ X ∈ T, (A.filter (p X)).card := by
  refine (Finset.card_le_card fun S hS => ?_).trans Finset.card_biUnion_le
  obtain ⟨X, hX, hp⟩ := h S hS
  exact Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_filter.mpr ⟨hS, hp⟩⟩

/-- `2^{n+1} e^{n/2} < e^{4n}` for `n ≥ 1`, since `4 < e^{7/2}`. -/
theorem two_pow_mul_exp_lt (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n + 1) * exp (n / 2) < exp (4 * n) := by
  have h4 : (4 : ℝ) < exp (7 / 2) := by
    have := Real.add_one_le_exp (7 / 2 : ℝ); linarith
  have hpow : (2 : ℝ) ^ (n + 1) ≤ 4 ^ n := by
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    calc (2 : ℝ) ^ (n + 1) = 2 ^ n * 2 := pow_succ _ _
      _ ≤ 2 ^ n * 2 ^ n := by gcongr
      _ = 4 ^ n := by rw [← mul_pow]; norm_num
  have hlt : (4 : ℝ) ^ n < exp (7 / 2) ^ n := pow_lt_pow_left₀ h4 (by norm_num) (by omega)
  have hsplit : exp (4 * n) = exp (n / 2) * exp (7 / 2) ^ n := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
  rw [hsplit, mul_comm (exp _)]
  have he := Real.exp_pos (n / 2 : ℝ)
  nlinarith

/-- Some colouring of `[1, n]²` keeps the signed sum of every `X ⊆ [1, n]` at most `4 n √n`
in absolute value. -/
theorem exists_good_colouring (n : ℕ) (hn : 1 ≤ n) :
    ∃ S ∈ (Icc 1 n ×ˢ Icc 1 n).powerset, ∀ X ∈ (Icc 1 n).powerset,
      |∑ e ∈ Icc 1 n ×ˢ Icc 1 n, pairWeight X e * colSign S e| ≤ 4 * n * √(n : ℝ) := by
  set Q := Icc 1 n ×ˢ Icc 1 n with hQ
  have hQc : Q.card = n * n := by simp [Q]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hss : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (by linarith)
  set l : ℝ := 1 / √(n : ℝ) with hl
  set t : ℝ := 4 * n * √(n : ℝ) with ht
  have hl0 : 0 ≤ l := by positivity
  have hlt : l * t = 4 * n := by
    rw [hl, ht]; field_simp
  have hl2 : (n * n : ℕ) * (l ^ 2 / 2) = (n : ℝ) / 2 := by
    rw [hl, div_pow, hss]; push_cast; field_simp
  by_contra! hcon
  have hcard := card_le_sum_card_filter (Icc 1 n).powerset Q.powerset
    (fun X S => t < |∑ e ∈ Q, pairWeight X e * colSign S e|) hcon
  have hterm : ∀ X ∈ (Icc 1 n).powerset,
      ((Q.powerset.filter (fun S => t < |∑ e ∈ Q, pairWeight X e * colSign S e|)).card : ℝ) ≤
        2 * (2 * exp (l ^ 2 / 2)) ^ Q.card / exp (l * t) := by
    intro X _
    rw [le_div_iff₀ (Real.exp_pos _)]
    exact card_bad_mul_exp_le Q (pairWeight X) (abs_pairWeight_le X) hl0 t
  have hsum : ((Q.powerset.card : ℕ) : ℝ) ≤
      2 ^ n * (2 * (2 * exp (l ^ 2 / 2)) ^ Q.card / exp (l * t)) := by
    calc ((Q.powerset.card : ℕ) : ℝ)
        ≤ ((∑ X ∈ (Icc 1 n).powerset,
            (Q.powerset.filter (fun S => t < |∑ e ∈ Q, pairWeight X e * colSign S e|)).card :
              ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ∑ X ∈ (Icc 1 n).powerset,
            ((Q.powerset.filter
              (fun S => t < |∑ e ∈ Q, pairWeight X e * colSign S e|)).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ X ∈ (Icc 1 n).powerset, 2 * (2 * exp (l ^ 2 / 2)) ^ Q.card / exp (l * t) :=
          Finset.sum_le_sum hterm
      _ = 2 ^ n * (2 * (2 * exp (l ^ 2 / 2)) ^ Q.card / exp (l * t)) := by
          rw [Finset.sum_const, Finset.card_powerset, Nat.card_Icc, nsmul_eq_mul]
          push_cast; ring_nf
  have hE : (2 * exp (l ^ 2 / 2)) ^ (n * n) = 2 ^ (n * n) * exp (n / 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, hl2]
  rw [Finset.card_powerset, hQc, hE, hlt] at hsum
  have hA : (0 : ℝ) < 2 ^ (n * n) := by positivity
  have hkey := two_pow_mul_exp_lt n hn
  have he4 := Real.exp_pos (4 * (n : ℝ))
  have hfrac : (2 : ℝ) ^ (n + 1) * exp (n / 2) / exp (4 * n) < 1 := by
    rw [div_lt_one he4]; exact hkey
  have hre : (2 : ℝ) ^ n * (2 * (2 ^ (n * n) * exp (n / 2)) / exp (4 * n)) =
      2 ^ (n * n) * ((2 : ℝ) ^ (n + 1) * exp (n / 2) / exp (4 * n)) := by
    rw [pow_succ]; ring
  push_cast at hsum
  rw [hre] at hsum
  nlinarith

/-- `H n ≤ ⌈4 n √n⌉₊` for every `n ≥ 1`. -/
theorem H_le_ceil (n : ℕ) (hn : 1 ≤ n) : H n ≤ ⌈4 * (n : ℝ) * √(n : ℝ)⌉₊ := by
  obtain ⟨S, _, hgood⟩ := exists_good_colouring n hn
  apply Nat.sInf_le
  refine ⟨fun x y => if (x, y) ∈ S then 1 else -1, fun x y => by by_cases h : (x, y) ∈ S <;> simp [h],
    fun X hX => ?_⟩
  have key := hgood X (Finset.mem_powerset.mpr hX)
  have hsum : ((∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y),
      (if (x, y) ∈ S then (1 : ℤ) else -1) : ℤ) : ℝ) =
      ∑ e ∈ Icc 1 n ×ˢ Icc 1 n, pairWeight X e * colSign S e := by
    rw [← Finset.sum_subset (Finset.product_subset_product hX hX) (fun e _ he => by
      simp only [pairWeight]
      rw [if_neg]
      · simp
      · intro h; exact he (Finset.mem_product.mpr ⟨h.1, h.2.1⟩)), Finset.sum_product]
    push_cast
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hxy : x < y <;> by_cases hS : (x, y) ∈ S <;>
      simp [pairWeight, colSign, hx, hy, hxy, hS]
  have hle : ((imbalance (fun x y => if (x, y) ∈ S then 1 else -1) X : ℤ) : ℝ) ≤
      ((⌈4 * (n : ℝ) * √(n : ℝ)⌉₊ : ℕ) : ℝ) := by
    unfold imbalance
    rw [Int.cast_abs, hsum]
    exact key.trans (Nat.le_ceil _)
  exact_mod_cast hle

/-- `H n ≤ 5 n^{3/2}` for every `n ≥ 1`. -/
theorem H_le (n : ℕ) (hn : 1 ≤ n) : (H n : ℝ) ≤ 5 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 := H_le_ceil n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * √(n : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn'
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * n * √(n : ℝ) by positivity)
  have : (H n : ℝ) ≤ ⌈4 * (n : ℝ) * √(n : ℝ)⌉₊ := by exact_mod_cast h1
  rw [hpow]
  nlinarith [mul_le_mul hn' hs zero_le_one (by linarith)]

/-- FC `erdos_1028.variants.upper_bound`: `H n ≪ n^{3/2}`. -/
theorem upper_bound : type_of% @_root_.Erdos1028.erdos_1028.variants.upper_bound := by
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact H_le n hn

end ErdosSwarm.Erdos1028
