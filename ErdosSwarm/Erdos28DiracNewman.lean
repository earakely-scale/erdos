import ErdosSwarm.Erdos28
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Erdős Problem 28: the Dirac–Newman theorem

`unorderedRep A n` counts the representations `n = a + b` with `a ≤ b` and `a, b ∈ A`. We prove
the known theorem of Dirac and Newman that this count is eventually constant only when `A` is
finite.

For `0 ≤ x < 1` and `f(x) = ∑_{a ∈ A} x ^ a`, twice the generating function of the counts at `-x`
is `f(-x) ^ 2 + f(x ^ 2) ≥ f(x ^ 2)`. If the counts are eventually constant, the left side stays
bounded as `x → 1`, which bounds the number of elements of `A`.

This is a known theorem. It does not decide Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset Topology

open scoped Classical in
/-- The number of representations `n = a + b` with `a ≤ b` and `a, b ∈ A`. -/
noncomputable def unorderedRep (A : Set ℕ) (n : ℕ) : ℕ :=
  #{p ∈ antidiagonal n | p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A}

open scoped Classical in
/-- Counting ordered representations counts each unordered one twice, except the diagonal one. -/
theorem two_mul_unorderedRep (A : Set ℕ) (n : ℕ) :
    2 * unorderedRep A n = sumRep A n + if Even n ∧ n / 2 ∈ A then 1 else 0 := by
  set S := {p ∈ antidiagonal n | p.1 ≤ p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A} with hS
  set T := {p ∈ antidiagonal n | p.2 ≤ p.1 ∧ p.1 ∈ A ∧ p.2 ∈ A} with hT
  have hcard : #T = #S := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [hS, hT, mem_filter, mem_antidiagonal, Prod.swap_prod_mk] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2.2, h.2.2.1⟩
    · rintro ⟨a, b⟩ h
      simp only [hS, hT, mem_filter, mem_antidiagonal, Prod.swap_prod_mk] at h ⊢
      exact ⟨by omega, h.2.1, h.2.2.2, h.2.2.1⟩
    · simp
    · simp
  have hunion : #(S ∪ T) = sumRep A n := by
    rw [sumRep_def]
    congr 1
    ext ⟨a, b⟩
    simp only [hS, hT, mem_union, mem_filter, mem_antidiagonal]
    have := le_total a b
    tauto
  have hinter : #(S ∩ T) = if Even n ∧ n / 2 ∈ A then 1 else 0 := by
    split_ifs with h
    · rw [card_eq_one]
      refine ⟨(n / 2, n / 2), ?_⟩
      obtain ⟨⟨m, rfl⟩, hm⟩ := h
      have hhalf : (m + m) / 2 = m := by omega
      rw [hhalf] at hm ⊢
      ext ⟨a, b⟩
      simp only [hS, hT, mem_inter, mem_filter, mem_antidiagonal, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, -⟩, -, h3, -⟩
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨rfl, le_rfl, hm, hm⟩, rfl, le_rfl, hm, hm⟩
    · rw [card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      simp only [hS, hT, mem_inter, mem_filter, mem_antidiagonal] at hab
      obtain ⟨⟨h1, h2, h3, -⟩, -, h4, -⟩ := hab
      obtain rfl : a = b := le_antisymm h2 h4
      exact h ⟨⟨a, h1.symm⟩, by rwa [← h1, show (a + a) / 2 = a by omega]⟩
  have h := card_union_add_card_inter S T
  rw [hunion, hinter, hcard] at h
  rw [h, two_mul]
  rfl

open scoped Classical in
/-- The generating function of the ordered counts is a square, so it is nonnegative. -/
private theorem tsum_sumRep_nonneg (A : Set ℕ) {y : ℝ} (hy : |y| < 1) :
    Summable (fun n => (sumRep A n : ℝ) * y ^ n) ∧ 0 ≤ ∑' n, (sumRep A n : ℝ) * y ^ n := by
  set g : ℕ → ℝ := fun n => if n ∈ A then y ^ n else 0 with hg
  have hgs : Summable fun n => ‖g n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (abs_nonneg y) hy)
    by_cases h : n ∈ A <;> simp [hg, h]
  have hterm (n : ℕ) :
      ∑ p ∈ antidiagonal n, g p.1 * g p.2 = (sumRep A n : ℝ) * y ^ n := by
    rw [sumRep_def, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp]
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [hg, h1, h2, pow_add]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm hgs hgs).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgs hgs
  simp only [hterm] at hs ht
  exact ⟨hs, ht ▸ mul_self_nonneg _⟩

/-- If the unordered counts equal `c` from `N` on, every finite part of `∑_{a ∈ A} x ^ (2 * a)` is
bounded independently of `x`. -/
private theorem sum_pow_two_mul_le (A : Set ℕ) {c N : ℕ} (hN : ∀ n ≥ N, unorderedRep A n = c)
    (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ A) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∑ a ∈ S, x ^ (2 * a) ≤
      (∑ n ∈ range N, |2 * (unorderedRep A n : ℝ) - 2 * c|) + 2 * c := by
  classical
  have hy : |-x| < 1 := by rwa [abs_neg, abs_of_nonneg hx0]
  obtain ⟨hrs, hr0⟩ := tsum_sumRep_nonneg A hy
  set e : ℕ → ℝ := fun n => (if Even n ∧ n / 2 ∈ A then (1 : ℝ) else 0) * (-x) ^ n with he
  set d : ℕ → ℝ := fun n => (2 * (unorderedRep A n : ℝ) - 2 * c) * (-x) ^ n with hd
  have hd0 : ∀ n ∉ range N, d n = 0 := fun n hn => by
    simp [hd, hN n (by simpa using hn)]
  have hds : Summable d := summable_of_ne_finset_zero hd0
  have hgeo : Summable fun n => 2 * (c : ℝ) * (-x) ^ n :=
    (summable_geometric_of_abs_lt_one hy).mul_left _
  have hsplit (n : ℕ) : e n = d n + 2 * c * (-x) ^ n - (sumRep A n : ℝ) * (-x) ^ n := by
    have h : 2 * (unorderedRep A n : ℝ) =
        sumRep A n + if Even n ∧ n / 2 ∈ A then (1 : ℝ) else 0 := by
      exact_mod_cast two_mul_unorderedRep A n
    simp only [he, hd]
    rw [h]
    ring
  have hes : Summable e := by
    rw [funext hsplit]
    exact (hds.add hgeo).sub hrs
  have he0 (n : ℕ) : 0 ≤ e n := by
    simp only [he]
    split_ifs with h
    · rw [one_mul]
      exact h.1.pow_nonneg _
    · simp
  have hlower : ∑ a ∈ S, x ^ (2 * a) ≤ ∑' n, e n := by
    have hinj : Set.InjOn (fun a : ℕ => 2 * a) S := fun a _ b _ h => by
      simpa using h
    have hsum : ∑ a ∈ S, x ^ (2 * a) = ∑ n ∈ S.image (2 * ·), e n := by
      rw [sum_image hinj]
      refine sum_congr rfl fun a ha => ?_
      have haA : a ∈ A := hS ha
      simp [he, haA, pow_mul]
    rw [hsum]
    exact hes.sum_le_tsum _ fun n _ => he0 n
  have hdle : ∑' n, d n ≤ ∑ n ∈ range N, |2 * (unorderedRep A n : ℝ) - 2 * c| := by
    rw [tsum_eq_sum hd0]
    refine sum_le_sum fun n _ => (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy.le)
  have hgle : ∑' n, 2 * (c : ℝ) * (-x) ^ n ≤ 2 * (c : ℝ) := by
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hy]
    refine mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ ?_)
    linarith
  have htotal : ∑' n, e n =
      ∑' n, d n + ∑' n, 2 * (c : ℝ) * (-x) ^ n - ∑' n, (sumRep A n : ℝ) * (-x) ^ n := by
    rw [funext hsplit, (hds.add hgeo).tsum_sub hrs, hds.tsum_add hgeo]
  linarith

/-- **Dirac–Newman theorem.** The unordered representation count of `A` is eventually constant if
and only if `A` is finite. -/
theorem exists_eventually_unorderedRep_eq_iff (A : Set ℕ) :
    (∃ c, ∀ᶠ n in atTop, unorderedRep A n = c) ↔ A.Finite := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 hc
    set K : ℝ := (∑ n ∈ range N, |2 * (unorderedRep A n : ℝ) - 2 * c|) + 2 * c
    have hbound (S : Finset ℕ) (hS : (S : Set ℕ) ⊆ A) : (#S : ℝ) ≤ K := by
      have hcont : Tendsto (fun x : ℝ => ∑ a ∈ S, x ^ (2 * a)) (𝓝[<] 1) (𝓝 (#S : ℝ)) := by
        have h : Continuous fun x : ℝ => ∑ a ∈ S, x ^ (2 * a) := by fun_prop
        simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hcont ?_
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact sum_pow_two_mul_le A hN S hS hx.1.le hx.2
    by_contra hA
    obtain ⟨m, hm⟩ := exists_nat_gt K
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hA m
    have := hbound S hS
    rw [hcard] at this
    linarith
  · intro hA
    obtain ⟨B, hB⟩ := hA.bddAbove
    refine ⟨0, eventually_atTop.2 ⟨2 * B + 1, fun n hn => ?_⟩⟩
    rw [unorderedRep, card_eq_zero, filter_eq_empty_iff]
    rintro ⟨a, b⟩ hp ⟨-, ha, hb⟩
    have h1 : a ≤ B := hB ha
    have h2 : b ≤ B := hB hb
    have h3 : a + b = n := mem_antidiagonal.1 hp
    omega

end ErdosSwarm.Erdos28
