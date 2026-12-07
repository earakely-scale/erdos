import Mathlib
import FormalConjectures.ErdosProblems.«295»

/-!
# Erdős #295: unit fractions with large denominators summing to `1`

FC `Erdos295.exists_k` (`textbook`): for every `N` there are `N ≤ n₁ < ⋯ < n_k` with
`1/n₁ + ⋯ + 1/n_k = 1`. This is the helper fact that makes FC's `Erdos295.k N` meaningful.

Proof (classical):
* `exists_finset_sum_eq_div` — the greedy (Fibonacci–Sylvester) algorithm: a fraction
  `0 ≤ a / b < 1 / M` with `M ≥ 1` is a sum of distinct unit fractions with denominators `> M`.
  Take `n = ⌈b / a⌉`; then `a / b - 1 / n = (a n - b) / (b n)` has a smaller numerator
  `a n - b < a`, and is `< 1 / n`, so the rest of the expansion uses denominators `> n`.
* `exists_finset` — let `N' = N + 2`. The block `1/N' + ⋯ + 1/(4N' - 1)` is `≥ 1`
  (two blocks of `m` terms from `m` each give `≥ 1/2`), so there is a least `L` with
  `∑_{N' ≤ i < L} 1/i ≥ 1`. With `K = L - 1` the remainder `r = 1 - ∑_{N' ≤ i < K} 1/i`
  lies in `(0, 1/K]`, so the greedy algorithm writes it with denominators `≥ K`.

With `exists_k`, FC's `Erdos295.k N` is attained (`k_spec`), and the lower half of the
Erdős–Straus bound (FC `erdos_295.variants.erdos_straus`) follows: `k_lower` gives
`(e - 1) (N - 1) ≤ k N` for every `N`, i.e. `k N - (e - 1) N ≥ -(e - 1)`. Proof: `n i ≥ N + i`,
so `1 ≤ ∑_{i < k} 1/(N + i) ≤ log ((N + k - 1)/(N - 1))`, using `1/m ≤ log m - log (m - 1)`.
-/

namespace ErdosSwarm.Erdos295

open Finset Real

/-- The greedy (Fibonacci–Sylvester) algorithm: if `a * M < b` with `0 < M`, then `a / b` is a
sum of reciprocals of distinct naturals, all larger than `M`. -/
theorem exists_finset_sum_eq_div (a : ℕ) : ∀ (b M : ℕ), 0 < M → a * M < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, M < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b M hM hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨∅, by simp, by simp⟩
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hab
  have hab' : a < b := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hM) hab
  -- `n = ⌈b / a⌉ = (b - 1) / a + 1`
  obtain ⟨n, h1, h2⟩ : ∃ n, b ≤ a * n ∧ a * n < b + a := by
    refine ⟨(b - 1) / a + 1, ?_⟩
    have hd := Nat.div_add_mod (b - 1) a
    have hr := Nat.mod_lt (b - 1) ha
    rw [Nat.mul_add, Nat.mul_one]
    generalize a * ((b - 1) / a) = x at *
    omega
  have hMn : M < n := lt_of_mul_lt_mul_left (hab.trans_le h1) (Nat.zero_le a)
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hMn
  obtain ⟨S, hS, hsum⟩ := ih (a * n - b) (by omega) (b * n) n hn
    (Nat.mul_lt_mul_of_pos_right (by omega) hn)
  have hnS : n ∉ S := fun h => lt_irrefl n (hS n h)
  refine ⟨insert n S, ?_, ?_⟩
  · intro s hs
    rcases mem_insert.1 hs with rfl | hs
    · exact hMn
    · exact hMn.trans (hS s hs)
  · rw [sum_insert hnS, hsum, Nat.cast_sub h1]
    push_cast
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    ring

/-- `m` consecutive reciprocals starting at `m` sum to at least `1 / 2`. -/
theorem half_le_sum_Ico (m : ℕ) (hm : 0 < m) :
    (1 / 2 : ℚ) ≤ ∑ i ∈ Ico m (2 * m), (1 / i : ℚ) := by
  have key : ∀ i ∈ Ico m (2 * m), (1 / (2 * m) : ℚ) ≤ 1 / i := by
    intro i hi
    rw [mem_Ico] at hi
    have hi0 : (0 : ℚ) < i := by exact_mod_cast hm.trans_le hi.1
    apply one_div_le_one_div_of_le hi0
    exact_mod_cast hi.2.le
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  calc (1 / 2 : ℚ) = ∑ _i ∈ Ico m (2 * m), (1 / (2 * m) : ℚ) := by
        rw [sum_const, Nat.card_Ico, show 2 * m - m = m by omega, nsmul_eq_mul]
        field_simp
    _ ≤ _ := sum_le_sum key

/-- For every `N`, some finite set of naturals `≥ N` has reciprocal sum `1`. -/
theorem exists_finset (N : ℕ) :
    ∃ S : Finset ℕ, (∀ s ∈ S, N ≤ s) ∧ ∑ s ∈ S, (1 / s : ℚ) = 1 := by
  classical
  set N' := N + 2 with hN'
  set f : ℕ → ℚ := fun L => ∑ i ∈ Ico N' L, (1 / i : ℚ) with hf
  have hP : ∃ L, 1 ≤ f L := by
    refine ⟨2 * (2 * N'), ?_⟩
    have e : f (2 * (2 * N')) = (∑ i ∈ Ico N' (2 * N'), (1 / i : ℚ)) +
        ∑ i ∈ Ico (2 * N') (2 * (2 * N')), (1 / i : ℚ) :=
      (sum_Ico_consecutive _ (by omega) (by omega)).symm
    have h1 := half_le_sum_Ico N' (by omega)
    have h2 := half_le_sum_Ico (2 * N') (by omega)
    linarith
  set L := Nat.find hP with hLdef
  have hL : 1 ≤ f L := Nat.find_spec hP
  have hsmall : ∀ m ≤ N' + 1, f m < 1 := by
    intro m hm
    have hsub : Ico N' m ⊆ Ico N' (N' + 1) := Ico_subset_Ico le_rfl hm
    have hle : f m ≤ f (N' + 1) :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    have hone : f (N' + 1) = 1 / N' := by
      simp only [hf, Nat.Ico_succ_singleton, sum_singleton]
    have h2 : (2 : ℚ) ≤ N' := by rw [hN']; push_cast; linarith [(N.cast_nonneg : (0 : ℚ) ≤ N)]
    have : (1 / N' : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hL2 : N' + 2 ≤ L := by
    by_contra! h
    exact absurd hL (not_le.2 (hsmall L (by omega)))
  -- `K = L - 1`: the block below `K` sums to `< 1`, adding `1 / K` reaches `1`.
  obtain ⟨K, hKL⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  have hK : f K < 1 := by
    have := Nat.find_min hP (show K < Nat.find hP by omega)
    exact lt_of_not_ge this
  have hKstep : f (K + 1) = f K + 1 / K := sum_Ico_succ_top (by omega) _
  rw [hKL] at hL
  set r : ℚ := 1 - f K with hr
  have hr0 : 0 ≤ r := by linarith
  have hK0 : (0 : ℚ) < K := by exact_mod_cast (show 0 < K by omega)
  have hrK : r ≤ 1 / K := by linarith
  have hK1 : (1 : ℚ) ≤ K - 1 := by
    have : ((N' + 1 : ℕ) : ℚ) ≤ K := by exact_mod_cast (show N' + 1 ≤ K by omega)
    push_cast at this
    have : (1 : ℚ) ≤ N' := by rw [hN']; push_cast; linarith [(N.cast_nonneg : (0 : ℚ) ≤ N)]
    linarith
  -- `r = a / b` with `a * (K - 1) < b`
  set a := r.num.toNat with ha
  set b := r.den with hb
  have hnum : (0 : ℤ) ≤ r.num := Rat.num_nonneg.2 hr0
  have hrab : r = a / b := by
    have h1 : ((a : ℤ) : ℚ) = r.num := by rw [ha, Int.toNat_of_nonneg hnum]
    rw [Int.cast_natCast] at h1
    rw [h1, hb]
    exact (Rat.num_div_den r).symm
  have hb0 : (0 : ℚ) < b := by exact_mod_cast r.den_pos
  have habM : a * (K - 1) < b := by
    have hlt : r * ((K - 1 : ℕ) : ℚ) < 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      calc r * (K - 1) ≤ 1 / K * (K - 1) := mul_le_mul_of_nonneg_right hrK (by linarith)
        _ < 1 := by rw [div_mul_eq_mul_div, one_mul, div_lt_one hK0]; linarith
    rw [hrab, div_mul_eq_mul_div, div_lt_one hb0] at hlt
    exact_mod_cast hlt
  obtain ⟨T, hT, hTsum⟩ := exists_finset_sum_eq_div a b (K - 1) (by omega) habM
  have hdisj : Disjoint (Ico N' K) T := by
    rw [disjoint_left]
    intro x hx hxT
    have := hT x hxT
    rw [mem_Ico] at hx
    omega
  refine ⟨Ico N' K ∪ T, ?_, ?_⟩
  · intro s hs
    rcases mem_union.1 hs with hs | hs
    · rw [mem_Ico] at hs; omega
    · have := hT s hs; omega
  · rw [sum_union hdisj, hTsum, ← hrab, hr]
    simp only [hf]
    ring

/-- FC `Erdos295.exists_k` (`textbook`): for every `N` there are `N ≤ n₁ < ⋯ < n_k` with
`1 / n₁ + ⋯ + 1 / n_k = 1`. -/
theorem exists_k (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := by
  obtain ⟨S, hS, hsum⟩ := exists_finset N
  refine ⟨S.card, fun i => S.orderEmbOfFin rfl i, fun i => hS _ (S.orderEmbOfFin_mem rfl i),
    (S.orderEmbOfFin rfl).strictMono, ?_⟩
  have hmap : ∑ i, (1 / (S.orderEmbOfFin rfl i : ℕ) : ℝ) = ∑ s ∈ S, (1 / s : ℝ) := by
    conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl, sum_map]
    rfl
  rw [hmap]
  have := congrArg (Rat.cast : ℚ → ℝ) hsum
  push_cast at this
  exact this

/-- `k N` is attained: some strictly increasing `n : Fin (k N) → ℕ` with entries `≥ N` has
reciprocal sum `1`. -/
theorem k_spec (N : ℕ) : ∃ n : Fin (_root_.Erdos295.k N) → ℕ,
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / n i : ℝ) = 1 := by
  obtain ⟨k, n, h⟩ := exists_k N
  exact Nat.sInf_mem (s := {k | ∃ n : Fin k → ℕ, (∀ i, N ≤ n i) ∧ StrictMono n ∧
    ∑ i, (1 / n i : ℝ) = 1}) ⟨k, n, h⟩

/-- A strictly increasing sequence with entries `≥ N` has `n i ≥ N + i`. -/
theorem add_le_of_strictMono {N k : ℕ} {n : Fin k → ℕ} (hN : ∀ i, N ≤ n i)
    (hn : StrictMono n) : ∀ i : Fin k, N + i.val ≤ n i := by
  intro ⟨j, hj⟩
  induction j with
  | zero => simpa using hN ⟨0, hj⟩
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 : n ⟨j, by omega⟩ < n ⟨j + 1, hj⟩ := hn (Fin.mk_lt_mk.2 (by omega))
    simp only at h1 ⊢
    omega

/-- `1 / m ≤ log m - log (m - 1)` for `m ≥ 2`. -/
theorem inv_le_log_sub {m : ℝ} (hm : 2 ≤ m) : 1 / m ≤ log m - log (m - 1) := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (m - 1) / m by positivity)
  rw [Real.log_div hm1.ne' hm0.ne'] at h
  have e : (m - 1) / m - 1 = -(1 / m) := by field_simp; ring
  linarith

/-- `∑_{i < k} 1 / (N + i) ≤ log (N + k - 1) - log (N - 1)` for `N ≥ 2`. -/
theorem sum_range_inv_le_log {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    ∑ i ∈ range k, (1 / ((N + i : ℕ) : ℝ)) ≤ log ((N : ℝ) + k - 1) - log ((N : ℝ) - 1) := by
  have htel : ∑ i ∈ range k, (log ((N : ℝ) - 1 + (i + 1 : ℕ)) - log ((N : ℝ) - 1 + i)) =
      log ((N : ℝ) - 1 + k) - log ((N : ℝ) - 1 + (0 : ℕ)) :=
    sum_range_sub (fun i : ℕ => log ((N : ℝ) - 1 + i)) k
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  calc ∑ i ∈ range k, (1 / ((N + i : ℕ) : ℝ))
      ≤ ∑ i ∈ range k, (log ((N : ℝ) - 1 + (i + 1 : ℕ)) - log ((N : ℝ) - 1 + i)) := by
        apply sum_le_sum
        intro i _
        have hi : (0 : ℝ) ≤ i := i.cast_nonneg
        have := inv_le_log_sub (m := (N : ℝ) + i) (by linarith)
        have e1 : ((N + i : ℕ) : ℝ) = (N : ℝ) + i := by push_cast; ring
        have e2 : (N : ℝ) - 1 + (i + 1 : ℕ) = (N : ℝ) + i := by push_cast; ring
        have e3 : (N : ℝ) - 1 + i = (N : ℝ) + i - 1 := by ring
        rw [e1, e2, e3]
        exact this
    _ = log ((N : ℝ) + k - 1) - log ((N : ℝ) - 1) := by
        rw [htel]
        congr 2 <;> push_cast <;> ring

/-- Lower half of Erdős–Straus (FC `erdos_295.variants.erdos_straus`): for every `N`,
`(e - 1) (N - 1) ≤ k N`, so `k N - (e - 1) N ≥ -(e - 1)`. -/
theorem k_lower (N : ℕ) : (rexp 1 - 1) * ((N : ℝ) - 1) ≤ _root_.Erdos295.k N := by
  have he : (1 : ℝ) < rexp 1 := Real.one_lt_exp_iff.2 one_pos
  rcases lt_or_ge N 2 with hN | hN
  · have : (N : ℝ) - 1 ≤ 0 := by
      have : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
      linarith
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ rexp 1 - 1 by linarith) this
    exact this.trans (Nat.cast_nonneg _)
  set k := _root_.Erdos295.k N
  obtain ⟨n, hNn, hmono, hsum⟩ := k_spec N
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hcmp : ∑ i, (1 / n i : ℝ) ≤ ∑ i ∈ range k, (1 / ((N + i : ℕ) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (1 / ((N + i : ℕ) : ℝ)))]
    apply sum_le_sum
    intro i _
    have h := add_le_of_strictMono hNn hmono i
    have hpos : (0 : ℝ) < ((N + i.val : ℕ) : ℝ) := by
      have : 0 < N + i.val := by omega
      exact_mod_cast this
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast h)
  have hlog := sum_range_inv_le_log hN k
  have h1 : 1 ≤ log (((N : ℝ) + k - 1) / ((N : ℝ) - 1)) := by
    rw [Real.log_div (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith) (by linarith)]
    linarith
  have hpos : 0 < ((N : ℝ) + k - 1) / ((N : ℝ) - 1) := by
    have := (k.cast_nonneg : (0 : ℝ) ≤ k)
    apply div_pos <;> linarith
  have h2 : rexp 1 ≤ ((N : ℝ) + k - 1) / ((N : ℝ) - 1) := by
    calc rexp 1 ≤ rexp (log (((N : ℝ) + k - 1) / ((N : ℝ) - 1))) := Real.exp_le_exp.2 h1
      _ = _ := Real.exp_log hpos
  rw [le_div_iff₀ (by linarith)] at h2
  nlinarith

end ErdosSwarm.Erdos295
