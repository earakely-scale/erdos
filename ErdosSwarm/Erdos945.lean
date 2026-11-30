import FormalConjectures.ErdosProblems.«945»

/-!
# Erdős Problem 945: the two phrasings are equivalent

`Erdos945Prop` (`F x ≤ (log x) ^ O(1)`) is equivalent to `∃ C, F x ≤ (log x) ^ C` eventually.

* If `F x ≤ (log x) ^ M` eventually, then with `C = M + 1` and `L = (log x) ^ C`, the integers in
  `[x, x + L]` contain a run of `⌊L⌋` consecutive ones. If their divisor counts were distinct,
  `⌊L⌋ ≤ F (x + L) ≤ (log (x + L)) ^ M ≤ 2 ^ M (log x) ^ M`, which fails for large `x`.
* If every `[y, y + (log y) ^ C]` with `y ≥ Y` holds two integers with equal divisor counts, then a
  run `n + 1, …, n + k ≤ x` with distinct divisor counts, started at `m ≥ max (n + 1) Y`, gives
  `k < (log x) ^ C + Y + 2 ≤ (log x) ^ (C + 1)` for large `x`.
-/

open Filter Real Asymptotics
open _root_.Erdos945

namespace ErdosSwarm.Erdos945

lemma le_F {x : ℝ} {n k : ℕ} (h1 : (n : ℝ) + k ≤ x) (h2 : (Set.Ioc n (n + k)).InjOn τ) :
    k ≤ F x := by
  apply le_csSup
  · refine ⟨⌈x⌉₊, ?_⟩
    rintro j ⟨m, hm, -⟩
    have : (j : ℝ) ≤ x := by have := m.cast_nonneg (α := ℝ); linarith
    exact_mod_cast this.trans (Nat.le_ceil x)
  · exact ⟨n, h1, h2⟩

lemma F_le {x B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n k : ℕ, (n : ℝ) + k ≤ x → (Set.Ioc n (n + k)).InjOn τ → (k : ℝ) ≤ B) :
    (F x : ℝ) ≤ B := by
  have : F x ≤ ⌊B⌋₊ := by
    apply csSup_le'
    rintro k ⟨n, h1, h2⟩
    exact Nat.le_floor (h n k h1 h2)
  exact (Nat.cast_le.mpr this).trans (Nat.floor_le hB)

/-- `t ^ C + K ≤ t ^ (C + 1)` once `t ≥ K + 1` and `t ≥ 1`. -/
lemma rpow_add_le {t C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (ht : K + 1 ≤ t) :
    t ^ C + K ≤ t ^ (C + 1) := by
  have t1 : 1 ≤ t := by linarith
  have h1 : 1 ≤ t ^ C := Real.one_le_rpow t1 hC
  rw [Real.rpow_add_one (by linarith)]
  nlinarith

lemma constant_of_prop : Erdos945Prop → Erdos945Constant := by
  rintro ⟨O, hO, hF⟩
  obtain ⟨c, hc⟩ := hO.bound
  set M : ℝ := max c 1 with hMdef
  have hM : 1 ≤ M := le_max_right _ _
  -- eventually `F x ≤ (log x) ^ M`
  have hF' : ∀ᶠ x in atTop, (F x : ℝ) ≤ log x ^ M := by
    filter_upwards [hF, hc, eventually_ge_atTop (exp 1)] with x h1 h2 h3
    have hlog : 1 ≤ log x := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (exp_pos 1) h3
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le hlog ?_)
    have := le_abs_self (O x)
    simp only [Real.norm_eq_abs, Pi.one_apply, norm_one, mul_one] at h2
    linarith [le_max_left c 1]
  obtain ⟨X, hX⟩ := eventually_atTop.mp hF'
  have hsmall : ∀ᶠ x in atTop, log x ^ (M + 1) ≤ x := by
    have := (isLittleO_log_rpow_rpow_atTop (M + 1) one_pos).bound one_pos
    filter_upwards [this, eventually_ge_atTop 1] with x hx h1
    rw [Real.rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hx
    exact (le_abs_self _).trans (hx.trans (abs_of_nonneg (by linarith)).le)
  have hbig : ∀ᶠ x in atTop, (2 : ℝ) ^ M + 2 ≤ log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  refine ⟨M + 1, by linarith, ?_⟩
  filter_upwards [hsmall, hbig, eventually_ge_atTop X, eventually_ge_atTop 2]
    with x hsm hbg hxX hx2
  set t := log x with ht
  have t1 : 1 ≤ t := by linarith [Real.one_le_rpow (show (1:ℝ) ≤ 2 by norm_num) (by linarith : 0 ≤ M)]
  set L := t ^ (M + 1) with hL
  have hL0 : 0 ≤ L := Real.rpow_nonneg (by linarith) _
  by_contra hne
  push Not at hne
  set n := ⌈x⌉₊ - 1 with hn
  set k := ⌊L⌋₊ with hk
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn1 : ((n + 1 : ℕ) : ℝ) = ⌈x⌉₊ := by congr 1; omega
  have hnx : (n : ℝ) < x := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    push_cast at hn1; linarith
  have hkL : (k : ℝ) ≤ L := Nat.floor_le hL0
  have hinj : (Set.Ioc n (n + k)).InjOn τ := by
    intro a ha b hb hab
    by_contra hab'
    have mem : ∀ c ∈ Set.Ioc n (n + k), (c : ℝ) ∈ Set.Icc x (x + L) := by
      rintro c ⟨hc1, hc2⟩
      have e1 : ((n + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc1
      have e2 : (c : ℝ) ≤ n + k := by exact_mod_cast hc2
      exact ⟨by linarith [Nat.le_ceil x], by linarith⟩
    exact hne a b hab' (mem a ha) (mem b hb) hab
  have hkF : (k : ℝ) ≤ F (x + L) := by exact_mod_cast le_F (by linarith) hinj
  have hFb := hX (x + L) (by linarith)
  have hlog2 : log (x + L) ≤ 2 * t := by
    have : log (x + L) ≤ log (2 * x) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have : log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hpow : log (x + L) ^ M ≤ 2 ^ M * t ^ M := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog2 (by linarith)
  have hkL1 : L - 1 < k := by
    have := Nat.lt_floor_add_one L; linarith
  have htM : 1 ≤ t ^ M := Real.one_le_rpow t1 (by linarith)
  have hLeq : L = t ^ M * t := Real.rpow_add_one (by linarith) M
  have : 2 ^ M * t ^ M + 2 ≤ L := by rw [hLeq]; nlinarith
  linarith

lemma prop_of_constant : Erdos945Constant → Erdos945Prop := by
  rintro ⟨C, hC, h⟩
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp h
  set Y := max Y0 1 with hYdef
  have hY1 : 1 ≤ Y := le_max_right _ _
  refine ⟨fun _ => C + 1, isBigO_const_one ℝ (C + 1) atTop, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (Y + 3), eventually_ge_atTop 1]
    with x hlx hx1
  have hlog0 : 0 ≤ log x := Real.log_nonneg hx1
  have hxC : 0 ≤ log x ^ C := Real.rpow_nonneg hlog0 C
  have key : (F x : ℝ) ≤ log x ^ C + (Y + 2) := by
    apply F_le (by linarith)
    intro n k h1 h2
    by_contra hk
    push Not at hk
    set m : ℕ := max (n + 1) ⌈Y⌉₊ with hm
    have hmY : Y ≤ m := (Nat.le_ceil Y).trans (by exact_mod_cast le_max_right _ _)
    have hn0 := n.cast_nonneg (α := ℝ)
    have hmn : (m : ℝ) ≤ n + 1 + (Y + 1) := by
      rcases le_total (n + 1) ⌈Y⌉₊ with h | h
      · rw [hm, max_eq_right h]
        have := Nat.ceil_lt_add_one (by linarith : 0 ≤ Y)
        linarith
      · rw [hm, max_eq_left h]; push_cast; linarith
    have hm1 : (1 : ℝ) ≤ m := by linarith
    have hmx : (m : ℝ) ≤ x := by linarith
    obtain ⟨a, b, hab, ha, hb, hτ⟩ := hY0 m (by linarith [le_max_left Y0 1])
    have hlm : log m ^ C ≤ log x ^ C :=
      Real.rpow_le_rpow (Real.log_nonneg hm1) (Real.log_le_log (by linarith) hmx) hC.le
    have mem : ∀ c : ℕ, (c : ℝ) ∈ Set.Icc (m : ℝ) (m + log m ^ C) → c ∈ Set.Ioc n (n + k) := by
      rintro c ⟨c1, c2⟩
      have e1 : m ≤ c := by exact_mod_cast c1
      have e2 : n + 1 ≤ m := le_max_left _ _
      have e3 : (c : ℝ) ≤ ((n + k : ℕ) : ℝ) := by push_cast; linarith
      exact ⟨by omega, by exact_mod_cast e3⟩
    exact hab (h2 (mem a ha) (mem b hb) hτ)
  show (F x : ℝ) ≤ log x ^ (C + 1)
  exact key.trans (rpow_add_le hC.le (by linarith) (by linarith))

theorem equivalence : Erdos945Prop ↔ Erdos945Constant :=
  ⟨constant_of_prop, prop_of_constant⟩

end ErdosSwarm.Erdos945
