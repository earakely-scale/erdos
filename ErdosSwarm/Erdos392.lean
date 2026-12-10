import Mathlib
import FormalConjectures.ErdosProblems.«392»

/-!
# Erdős #392: Cambie's implication `variants.lower → erdos_392`

FC `Erdos392.erdos_392.variants.implication`: the asymptotic for factorisations of `n!` into
monotone factors `≤ n` (`variants.lower`, `A(n) = n − n / log n + o(n / log n)`) implies the
asymptotic for factors `≤ n ^ 2` (`erdos_392`, `A(n) = n / 2 − n / (2 log n) + o(n / log n)`).

* Upper bound (Cambie's pairing). Take a shortest factorisation `n! = a₀ ⋯ a_t` with
  `a₀ ≤ ⋯ ≤ a_t ≤ n`, put a `1` in front when `t + 1` is odd, and multiply neighbours:
  `b_j = a_{2j−p} a_{2j+1−p}`. The `b_j` are monotone, at most `n ^ 2`, and there are
  `⌈(t + 1) / 2⌉` of them, so `2 A(n) ≤ A_low(n) + 1`.
* Lower bound (Stirling). Every factor is at most `n ^ 2`, so `n! ≤ n ^ (2 A(n))`, while
  `n ^ n / n! ≤ e ^ n`. Hence `A(n) ≥ n / 2 − n / (2 log n)` for `n ≥ 2`.

So `0 ≤ A(n) − n / 2 + n / (2 log n) ≤ (A_low(n) − n + n / log n) / 2 + 1 / 2`, and both terms on
the right are `o(n / log n)`.
-/

open Filter Asymptotics Finset
open scoped Nat

namespace ErdosSwarm.Erdos392

/-- The set of factorisation lengths of `n!` into monotone factors at most `B`. -/
def lengths (n B : ℕ) : Set ℕ :=
  { t + 1 | (t) (_ : ∃ a : Fin (t + 1) → ℕ, (n)! = ∏ i, a i ∧ Monotone a ∧ a (Fin.last t) ≤ B) }

/-- `n! = 1 ⋯ n` is a factorisation into `n` monotone factors at most `n`. -/
theorem self_mem_lengths {n : ℕ} (hn : 0 < n) : n ∈ lengths n n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  refine ⟨t, ⟨fun i => (i : ℕ) + 1, ?_, fun i j hij => Nat.add_le_add_right hij 1, by simp⟩, rfl⟩
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1), Finset.prod_range_add_one_eq_factorial]

/-- `∏_{j < m} g (2j) g (2j + 1) = ∏_{k < 2m} g k`. -/
theorem prod_pairs (g : ℕ → ℕ) (m : ℕ) :
    ∏ j ∈ range m, (g (2 * j) * g (2 * j + 1)) = ∏ k ∈ range (2 * m), g k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ,
      prod_range_succ, mul_assoc]

/-- Cambie's pairing: a factorisation into `t + 1` monotone factors at most `n` gives one into
`s + 1` monotone factors at most `n ^ 2` with `2 (s + 1) ≤ t + 2`. -/
theorem pairing {n t : ℕ} {a : Fin (t + 1) → ℕ} (hprod : (n)! = ∏ i, a i) (hmono : Monotone a)
    (hlast : a (Fin.last t) ≤ n) :
    ∃ s, 2 * (s + 1) ≤ t + 2 ∧ ∃ b : Fin (s + 1) → ℕ,
      (n)! = ∏ i, b i ∧ Monotone b ∧ b (Fin.last s) ≤ n ^ 2 := by
  -- every factor is positive
  have hpos : ∀ i, 1 ≤ a i := fun i => by
    by_contra h
    have h0 : a i = 0 := by omega
    have : (n)! = 0 := by rw [hprod]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    exact Nat.factorial_ne_zero n this
  -- extend `a` to `ℕ`
  let a' : ℕ → ℕ := fun k => if h : k ≤ t then a ⟨k, by omega⟩ else a (Fin.last t)
  have ha'_mono : Monotone a' := by
    intro k l hkl
    simp only [a']
    split_ifs with h1 h2 h2
    · exact hmono (Fin.mk_le_mk.2 hkl)
    · exact hmono (Fin.le_last _)
    · omega
    · exact le_rfl
  have ha'_pos : ∀ k, 1 ≤ a' k := fun k => by
    simp only [a']; split_ifs <;> exact hpos _
  have ha'_le : ∀ k, a' k ≤ n := fun k => by
    simp only [a']; split_ifs
    · exact (hmono (Fin.le_last _)).trans hlast
    · exact hlast
  have hprod' : (n)! = ∏ k ∈ range (t + 1), a' k := by
    rw [hprod, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [a', dif_pos (Nat.lt_succ_iff.1 i.2)]
  -- pad with one `1` in front when `t + 1` is odd
  set p := (t + 1) % 2 with hp
  have hp1 : p ≤ 1 := by omega
  let g : ℕ → ℕ := fun k => if k < p then 1 else a' (k - p)
  have hg_mono : Monotone g := by
    intro k l hkl
    simp only [g]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact ha'_pos _
    · omega
    · exact ha'_mono (by omega)
  have hg_le : ∀ k, g k ≤ n := fun k => by
    simp only [g]; split_ifs
    · exact (ha'_pos 0).trans (ha'_le 0)
    · exact ha'_le _
  set s := (t + p) / 2 with hs
  have hs2 : 2 * (s + 1) = p + (t + 1) := by omega
  refine ⟨s, by omega, fun j => g (2 * j) * g (2 * j + 1), ?_, ?_, ?_⟩
  · rw [Fin.prod_univ_eq_prod_range (fun j => g (2 * j) * g (2 * j + 1)), prod_pairs, hs2,
      prod_range_add, hprod']
    have h1 : ∏ x ∈ range p, g x = 1 := prod_eq_one fun k hk => by
      simp [g, Finset.mem_range.1 hk]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp [g]
  · intro i j hij
    exact Nat.mul_le_mul (hg_mono (by simpa using hij)) (hg_mono (by simpa using hij))
  · rw [sq]; exact Nat.mul_le_mul (hg_le _) (hg_le _)

/-- `2 A(n) ≤ A_low(n) + 1`. -/
theorem two_mul_le {n m₁ m₂ : ℕ} (h₁ : IsLeast (lengths n n) m₁)
    (h₂ : IsLeast (lengths n (n ^ 2)) m₂) : 2 * m₂ ≤ m₁ + 1 := by
  obtain ⟨t, ⟨a, hprod, hmono, hlast⟩, rfl⟩ := h₁.1
  obtain ⟨s, hs, b, hb⟩ := pairing hprod hmono hlast
  have : m₂ ≤ s + 1 := h₂.2 ⟨s, ⟨b, hb⟩, rfl⟩
  omega

/-- `n! ≤ (n ^ 2) ^ A(n)`. -/
theorem factorial_le_pow {n m : ℕ} (h : m ∈ lengths n (n ^ 2)) : (n)! ≤ (n ^ 2) ^ m := by
  obtain ⟨t, ⟨a, hprod, hmono, hlast⟩, rfl⟩ := h
  rw [hprod]
  simpa using Finset.prod_le_pow_card univ a (n ^ 2) fun i _ => (hmono (Fin.le_last i)).trans hlast

/-- `n log n − n ≤ log n!`, from `n ^ n / n! ≤ e ^ n`. -/
theorem log_factorial_ge (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n)! := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) n.cast_nonneg n
  have hf : (0 : ℝ) < (n)! := by exact_mod_cast Nat.factorial_pos n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpow : (0 : ℝ) < (n : ℝ) ^ n := by positivity
  have := Real.log_le_log (div_pos hpow hf) h
  rw [Real.log_exp, Real.log_div hpow.ne' hf.ne', Real.log_pow] at this
  linarith

/-- The lower bound `A(n) ≥ n / 2 − n / (2 log n)` for `n ≥ 2`. -/
theorem lower_bound {n m : ℕ} (hn : 2 ≤ n) (h : m ∈ lengths n (n ^ 2)) :
    0 ≤ (m : ℝ) - n / 2 + n / (2 * Real.log n) := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h1 : Real.log (n)! ≤ m * (2 * Real.log n) := by
    have := factorial_le_pow h
    have hf : (0 : ℝ) < (n)! := by exact_mod_cast Nat.factorial_pos n
    calc Real.log (n)! ≤ Real.log (((n : ℝ) ^ 2) ^ m) :=
          Real.log_le_log hf (by exact_mod_cast this)
      _ = m * (2 * Real.log n) := by rw [Real.log_pow, Real.log_pow]; push_cast; ring
  have h2 := log_factorial_ge n
  have key : (n : ℝ) * Real.log n - n ≤ m * (2 * Real.log n) := h2.trans h1
  have : (n : ℝ) / 2 - n / (2 * Real.log n) ≤ m := by
    rw [div_sub_div _ _ (two_ne_zero) (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `n / log n → ∞` along the naturals. -/
theorem tendsto_div_log : Tendsto (fun n : ℕ => (n : ℝ) / Real.log n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, (eventually_gt_atTop 1).mono fun x hx =>
      div_pos (Real.log_pos hx) (by linarith)⟩
  have h3 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
    refine h2.inv_tendsto_nhdsGT_zero.congr fun x => ?_
    simp [inv_div]
  exact h3.comp tendsto_natCast_atTop_atTop

theorem implication (h : type_of% Erdos392.erdos_392.variants.lower) :
    type_of% Erdos392.erdos_392 := by
  intro A hA
  -- the `≤ n` minimiser
  classical
  let A₁ : ℕ → ℕ := fun n => sInf (lengths n n)
  have hA₁ : ∀ n > 0, IsLeast (lengths n n) (A₁ n) := fun n hn =>
    ⟨Nat.sInf_mem ⟨n, self_mem_lengths hn⟩, fun x hx => Nat.sInf_le hx⟩
  have hlow := h A₁ hA₁
  -- the constant `1 / 2` is `o(n / log n)`
  have hc : (fun _ : ℕ => (1 / 2 : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) / Real.log n :=
    isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp tendsto_div_log))
  have hsum := (hlow.const_mul_left (1 / 2 : ℝ)).add hc
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) hsum
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 := two_mul_le (hA₁ n (by omega)) (hA n (by omega))
  have hlb := lower_bound hn (hA n (by omega)).1
  have h2' : 2 * (A n : ℝ) ≤ A₁ n + 1 := by exact_mod_cast h2
  have hub : (A n : ℝ) - n / 2 + n / (2 * Real.log n) ≤
      1 / 2 * ((A₁ n : ℝ) - n + n / Real.log n) + 1 / 2 := by
    have : (n : ℝ) / (2 * Real.log n) = 1 / 2 * (n / Real.log n) := by ring
    rw [this]; linarith
  rw [one_mul, Real.norm_of_nonneg hlb, Real.norm_of_nonneg (hlb.trans hub)]
  exact hub

end ErdosSwarm.Erdos392
