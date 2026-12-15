import Mathlib
import FormalConjectures.ErdosProblems.«357»

/-!
# Erdős #357: `f n ≥ (2 + o(1)) √n` (Weisenberg)

FC `Erdos357.erdos_357.variants.weisenberg` states `∃ o = o(1), ∀ᶠ n, (2 + o n) √n ≤ f n`, where
`f n` is the largest `k` with integers `1 ≤ a₁ < ⋯ < a_k ≤ n` whose sums over runs of consecutive
indices are pairwise distinct.

**Construction.** Let `s = ⌊√n⌋ ≥ 1`, `k = 2s − 2` and `c = n − k + 1`. Take the top `k` integers
`a_i = c + i` (`i < k`). A run `[u, v]` of length `L = v − u + 1` has
`2 · sum = L (2c + u + v)` (`two_mul_sum_Icc`).
* Runs of equal length are ordered by their start.
* A run of length `L` sums to at most `L(2c + 2k − 1 − L) / 2`, and a run of length `L + 1` to at
  least `(L + 1)(2c + L) / 2`. The first is smaller exactly when `k L < L² + L + c`, which holds for
  every `L` because `n ≥ s²` makes `L² + L + c − kL ≥ (s − L − 1)² + L + 2` (`key`).

So all run sums are distinct (`hasDistinctSums`), `2⌊√n⌋ − 2 ≤ f n` (`le_f`), and with
`o n = −4/√n` the FC statement follows (`weisenberg`).
-/

namespace ErdosSwarm.Erdos357

open Filter Asymptotics _root_.Erdos357

/-- Twice the sum of `c + j` over `j ∈ [u, v]` is `(v − u + 1)(2c + u + v)`. -/
theorem two_mul_sum_Icc (c u v : ℕ) (huv : u ≤ v) :
    2 * ∑ j ∈ Finset.Icc u v, ((c : ℤ) + j) = ((v : ℤ) - u + 1) * (2 * c + u + v) := by
  induction v, huv using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]; ring
  | succ v huv ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast; ring

/-- A shorter run sums to less than a longer one. -/
theorem sum_lt_of_len_lt (c k u v u' v' : ℕ)
    (key : ∀ L : ℕ, (k : ℤ) * L < L ^ 2 + L + c)
    (huv : u ≤ v) (hv : v < k) (huv' : u' ≤ v') (hlen : v - u < v' - u') :
    ∑ j ∈ Finset.Icc u v, ((c : ℤ) + j) < ∑ j ∈ Finset.Icc u' v', ((c : ℤ) + j) := by
  have e1 := two_mul_sum_Icc c u v huv
  have e2 := two_mul_sum_Icc c u' v' huv'
  have hk := key (v - u + 1)
  have hp : ((v - u : ℕ) : ℤ) = (v : ℤ) - u := by omega
  have hp' : ((v' - u' : ℕ) : ℤ) = (v' : ℤ) - u' := by omega
  have hlen' : (v : ℤ) - u + 1 ≤ (v' : ℤ) - u' := by omega
  push_cast [hp] at hk
  set p : ℤ := (v : ℤ) - u with hpdef
  set p' : ℤ := (v' : ℤ) - u' with hp'def
  have hp0 : 0 ≤ p := by omega
  have hu' : (0 : ℤ) ≤ u' := by positivity
  have hvk : (v : ℤ) ≤ k - 1 := by omega
  have h1 : (p + 1) * (2 * c + u + v) ≤ (p + 1) * (2 * c + 2 * k - 2 - p) := by
    apply mul_le_mul_of_nonneg_left _ (by omega); omega
  have h2 : (p' + 1) * (2 * c + p') ≤ (p' + 1) * (2 * c + u' + v') := by
    apply mul_le_mul_of_nonneg_left _ (by omega); omega
  have h3 : (p + 2) * (2 * c + p + 1) ≤ (p' + 1) * (2 * c + p') := by
    have hc : (0 : ℤ) ≤ c := by positivity
    nlinarith
  nlinarith

/-- `n ≥ s²` with `k = 2s − 2` and `c = n − k + 1` gives `k L < L² + L + c` for every `L`. -/
theorem key (n s : ℕ) (hs : 1 ≤ s) (hsn : s ^ 2 ≤ n) (L : ℕ) :
    ((2 * s - 2 : ℕ) : ℤ) * L < L ^ 2 + L + ((n - (2 * s - 2) + 1 : ℕ) : ℤ) := by
  have hk : 2 * s - 2 ≤ n := by
    have : 2 * s ≤ s ^ 2 + 1 := by
      have := sq_nonneg ((s : ℤ) - 1)
      zify; nlinarith
    omega
  push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * s), Nat.cast_sub hk]
  have : ((s ^ 2 : ℕ) : ℤ) ≤ n := by exact_mod_cast hsn
  push_cast at this
  nlinarith [sq_nonneg ((s : ℤ) - L - 1)]

/-- A nonempty order-connected finset of `Fin k` is the interval between its extremes. -/
theorem eq_Icc {k : ℕ} (J : Finset (Fin k)) (hJ : (J : Set (Fin k)).OrdConnected)
    (h : J.Nonempty) : J = Finset.Icc (J.min' h) (J.max' h) := by
  ext i
  simp only [Finset.mem_Icc]
  constructor
  · intro hi; exact ⟨J.min'_le i hi, J.le_max' i hi⟩
  · rintro ⟨h1, h2⟩
    exact hJ.out (J.min'_mem h) (J.max'_mem h) ⟨h1, h2⟩

/-- The sum of `c + i` over a `Fin k` interval, as a sum over the natural interval. -/
theorem sum_fin_Icc (c k : ℕ) (u v : Fin k) :
    ∑ i ∈ Finset.Icc u v, ((c : ℤ) + (i : ℕ)) = ∑ j ∈ Finset.Icc (u : ℕ) v, ((c : ℤ) + j) := by
  rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
  rfl

/-- The top run `c, c + 1, …, c + k − 1` has distinct run sums when `k L < L² + L + c`. -/
theorem hasDistinctSums (c k : ℕ) (hc : 1 ≤ c) (key : ∀ L : ℕ, (k : ℤ) * L < L ^ 2 + L + c) :
    HasDistinctSums (fun i : Fin k => (c : ℤ) + (i : ℕ)) := by
  have pos : ∀ J : Finset (Fin k), J.Nonempty → 0 < ∑ x ∈ J, ((c : ℤ) + (x : ℕ)) := by
    intro J hJ
    exact Finset.sum_pos (fun i _ => by positivity) hJ
  intro J hJ J' hJ' heq
  simp only at heq
  rcases J.eq_empty_or_nonempty with rfl | hne
  · rcases J'.eq_empty_or_nonempty with rfl | hne'
    · rfl
    · have := pos J' hne'; simp at heq; omega
  rcases J'.eq_empty_or_nonempty with rfl | hne'
  · have := pos J hne; simp at heq; omega
  have hJe := eq_Icc J hJ hne
  have hJe' := eq_Icc J' hJ' hne'
  rw [hJe, hJe', sum_fin_Icc, sum_fin_Icc] at heq
  set u := J.min' hne
  set v := J.max' hne
  set u' := J'.min' hne'
  set v' := J'.max' hne'
  have huv : (u : ℕ) ≤ v := J.min'_le_max' hne
  have huv' : (u' : ℕ) ≤ v' := J'.min'_le_max' hne'
  have hv : (v : ℕ) < k := v.isLt
  have hv' : (v' : ℕ) < k := v'.isLt
  have hlen : (v : ℕ) - u = (v' : ℕ) - u' := by
    rcases lt_trichotomy ((v : ℕ) - u) ((v' : ℕ) - u') with h | h | h
    · exact absurd heq (sum_lt_of_len_lt c k _ _ _ _ key huv hv huv' h).ne
    · exact h
    · exact absurd heq (sum_lt_of_len_lt c k _ _ _ _ key huv' hv' huv h).ne'
  have e1 := two_mul_sum_Icc c u v huv
  have e2 := two_mul_sum_Icc c u' v' huv'
  rw [heq] at e1
  have hp : ((v : ℕ) : ℤ) - u = (v' : ℕ) - (u' : ℕ) := by omega
  rw [e1, hp] at e2
  have hpos : (0 : ℤ) < ((v' : ℕ) : ℤ) - (u' : ℕ) + 1 := by omega
  have := mul_left_cancel₀ hpos.ne' e2
  have hu : u = u' := Fin.ext (by omega)
  have hv : v = v' := Fin.ext (by omega)
  rw [hJe, hJe', hu, hv]

/-- The set defining `f n` is bounded by `n`. -/
theorem bddAbove (n : ℕ) : BddAbove {k : ℕ | ∃ a : Fin k → ℤ,
    Set.range a ⊆ Set.Icc 1 n ∧ StrictMono a ∧ HasDistinctSums a} := by
  refine ⟨n, ?_⟩
  rintro k ⟨a, hr, hm, -⟩
  have h := Finset.card_le_card_of_injOn a (s := Finset.univ) (t := Finset.Icc (1 : ℤ) n)
    (fun i _ => by
      have := hr (Set.mem_range_self i)
      simpa [Finset.mem_Icc] using this)
    hm.injective.injOn
  simpa using h

/-- Weisenberg's construction: `2⌊√n⌋ − 2 ≤ f n`, stated with any `s ≥ 1`, `s² ≤ n`. -/
theorem le_f (n s : ℕ) (hs : 1 ≤ s) (hsn : s ^ 2 ≤ n) : 2 * s - 2 ≤ f n := by
  have hk : 2 * s - 2 ≤ n := by
    have : 2 * s ≤ s ^ 2 + 1 := by
      have := sq_nonneg ((s : ℤ) - 1)
      zify; nlinarith
    omega
  apply le_csSup (bddAbove n)
  refine ⟨fun i => ((n - (2 * s - 2) + 1 : ℕ) : ℤ) + (i : ℕ), ?_, ?_,
    hasDistinctSums _ _ (by omega) (key n s hs hsn)⟩
  · rintro _ ⟨i, rfl⟩
    have hi := i.isLt
    constructor
    · push_cast [Nat.cast_sub hk]; omega
    · push_cast [Nat.cast_sub hk]; omega
  · intro i j hij
    have : (i : ℕ) < j := hij
    simp only
    omega

/-- FC `erdos_357.variants.weisenberg`: `f n ≥ (2 + o(1)) √n`, with `o n = −4/√n`. -/
theorem weisenberg : type_of% @_root_.Erdos357.erdos_357.variants.weisenberg := by
  refine ⟨fun n => -4 / Real.sqrt n, ?_, ?_⟩
  · refine (Asymptotics.isLittleO_one_iff ℝ).2 ?_
    have h : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have := h.inv_tendsto_atTop.const_mul (-4)
    simpa [div_eq_mul_inv] using this
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by simpa using hn)
    have hsn : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le' n
    have hf := le_f n (Nat.sqrt n) hs1 hsn
    have hlt : Real.sqrt n < Nat.sqrt n + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    have hpos : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have he : (2 + -4 / Real.sqrt n) * Real.sqrt n = 2 * Real.sqrt n - 4 := by
      field_simp; ring
    rw [he]
    have hk : 2 * (Nat.sqrt n : ℝ) - 2 ≤ ((2 * Nat.sqrt n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have : ((2 * Nat.sqrt n - 2 : ℕ) : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hf
    linarith

end ErdosSwarm.Erdos357
