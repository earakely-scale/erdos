import FormalConjectures.ErdosProblems.«5»
import ErdosSwarm.Erdos5
import ErdosSwarm.Erdos5Telescope

/-!
# Erdős #5: finite limit points

The gaps over `[N, 2N)` sum to at most `p_{2N} ≤ C · 2N · log (2N)`, so some gap there is at most
`C' · log n`. Hence `normalizedGap n ≤ C'` infinitely often, and since `normalizedGap ≥ 0`, a
compactness argument on `[0, C']` gives a finite limit point.

Closedness and nonnegativity give equivalent formulations of the conjecture and reduce it
to membership in the limit-point set for nonnegative rationals.
-/

open Real Filter Topology Erdos5

namespace ErdosSwarm.Erdos5

theorem frequently_normalizedGap_le : ∃ C : ℝ, ∃ᶠ n : ℕ in atTop, normalizedGap n ≤ C := by
  obtain ⟨C, hC⟩ := nth_prime_le
  set D : ℝ := max C 0
  refine ⟨4 * D + 1, ?_⟩
  intro hev
  simp only [not_le] at hev
  have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h2.eventually hC).and ((h2.eventually hev).and (hev.and (eventually_ge_atTop 2))))
  obtain ⟨hp, -, -, hN2⟩ := hN N le_rfl
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  -- every gap in `[N, 2N)` is larger than `(4D+1) log N`
  have hgap : ∀ n ∈ Finset.Ico N (2 * N), (4 * D + 1) * Real.log N < (primeGap n : ℝ) := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    obtain ⟨-, -, hlt, hn2⟩ := hN n hn.1
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [normalizedGap, lt_div_iff₀ hlogn] at hlt
    have : Real.log N ≤ Real.log n :=
      Real.log_le_log (by linarith) (by exact_mod_cast hn.1)
    have hD : 0 ≤ 4 * D + 1 := by positivity
    nlinarith
  have hcard : (Finset.Ico N (2 * N)).card = N := by simp; omega
  have hlow : (N : ℝ) * ((4 * D + 1) * Real.log N) < ∑ n ∈ Finset.Ico N (2 * N), (primeGap n : ℝ) := by
    have hne : (Finset.Ico N (2 * N)).Nonempty := ⟨N, by simp; omega⟩
    have := Finset.sum_lt_sum_of_nonempty hne hgap
    simpa [hcard] using this
  have hup : ∑ n ∈ Finset.Ico N (2 * N), (primeGap n : ℝ) ≤ (Nat.nth Nat.Prime (2 * N) : ℝ) := by
    have hsub : Finset.Ico N (2 * N) ⊆ Finset.range (2 * N) := by
      intro n hn; simp at hn ⊢; omega
    calc ∑ n ∈ Finset.Ico N (2 * N), (primeGap n : ℝ)
        ≤ ∑ n ∈ Finset.range (2 * N), (primeGap n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ((∑ n ∈ Finset.range (2 * N), primeGap n : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (Nat.nth Nat.Prime (2 * N) : ℝ) := by
          rw [sum_primeGap]; exact_mod_cast Nat.sub_le _ _
  have hlog2N : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
    push_cast
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hNr
    linarith
  have hp' : (Nat.nth Nat.Prime (2 * N) : ℝ) ≤ D * ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by
    refine hp.trans ?_
    have h0 : 0 ≤ ((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ) := by positivity
    have : C * (((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ))
        ≤ D * (((2 * N : ℕ) : ℝ) * Real.log ((2 * N : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h0
    simpa [mul_assoc] using this
  have hD0 : 0 ≤ D := le_max_right _ _
  have hcast : ((2 * N : ℕ) : ℝ) = 2 * N := by push_cast; ring
  rw [hcast] at hp' hlog2N
  have : D * (2 * N) * Real.log ((2 : ℝ) * N) ≤ D * (2 * N) * (2 * Real.log N) :=
    mul_le_mul_of_nonneg_left hlog2N (by positivity)
  nlinarith

theorem limitPointSet_nonempty : limitPointSet.Nonempty := by
  obtain ⟨C, hC⟩ := frequently_normalizedGap_le
  set S : Set ℕ := {n | normalizedGap n ≤ C}
  have : (atTop ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hC
  have hle : map normalizedGap (atTop ⊓ 𝓟 S) ≤ 𝓟 (Set.Icc 0 C) := by
    rw [le_principal_iff, mem_map]
    exact mem_inf_of_right (fun n hn => ⟨normalizedGap_nonneg n, hn⟩)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_clusterPt hle
  exact ⟨x, hx.mono (map_mono inf_le_left)⟩

theorem isClosed_limitPointSet : IsClosed limitPointSet :=
  _root_.Erdos5.isClosed_limitPointSet

theorem limitPointSet_subset_Ici : limitPointSet ⊆ Set.Ici 0 :=
  _root_.Erdos5.limitPointSet_subset_Ici

theorem erdos_5_iff_limit_point_set :
    (type_of% @_root_.Erdos5.erdos_5) ↔
      (type_of% @_root_.Erdos5.erdos_5.variants.limit_point_set) := by
  rw [← _root_.Erdos5.erdos_5_iff_limit_point_set]
  simp only [mem_limitPointSet_iff]

theorem limit_point_set_iff_dense :
    (type_of% @_root_.Erdos5.erdos_5.variants.limit_point_set) ↔
      (type_of% @_root_.Erdos5.erdos_5.variants.dense) :=
  _root_.Erdos5.dense_iff_limit_point_set.symm

theorem erdos_5_iff_dense :
    (type_of% @_root_.Erdos5.erdos_5) ↔
      (type_of% @_root_.Erdos5.erdos_5.variants.dense) :=
  erdos_5_iff_limit_point_set.trans limit_point_set_iff_dense

/-- It suffices to exhibit each nonnegative rational as a limit point. -/
theorem erdos_5_iff_nonneg_rat_mem :
    (type_of% @_root_.Erdos5.erdos_5) ↔
      ∀ q : ℚ, 0 ≤ q → (q : ℝ) ∈ limitPointSet := by
  rw [erdos_5_iff_limit_point_set, ← _root_.Erdos5.erdos_5_iff_limit_point_set]
  constructor
  · intro h q hq
    exact h q (by exact_mod_cast hq)
  · intro h x hx
    obtain ⟨q, -, hqx, hq⟩ := Real.exists_seq_rat_strictAnti_tendsto x
    refine isClosed_limitPointSet.mem_of_tendsto hq (Eventually.of_forall fun n => h (q n) ?_)
    exact_mod_cast hx.trans (hqx n).le

end ErdosSwarm.Erdos5
