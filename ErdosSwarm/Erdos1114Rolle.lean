import FormalConjectures.ErdosProblems.«1114»

/-!
# Erdős Problem 1114: the zeros of `f'` interlace the equally spaced zeros of `f`

FC's `Erdos1114.erdos_1114.variants.rolle`: if `f ∈ ℝ[X]` has degree `N + 1` and vanishes at the
`N + 1` points `a + d j` (`0 ≤ j ≤ N`, `d > 0`), then `f'` has exactly one zero in each open
interval `(a + d k, a + d (k + 1))` (`k < N`), and no other zeros.

Proof: Rolle's theorem (`exists_hasDerivAt_eq_zero`) gives a zero `c k` of `f'` in the `k`-th
interval. The intervals are pairwise disjoint (`eq_of_mem_Ioo_of_mem_Ioo`), so the `c k` are
`N` distinct zeros. Since `f'` is nonzero (its coefficient of `X ^ N` is `(N + 1)` times the
leading coefficient of `f`) of degree at most `N`, it has at most `N` distinct zeros, so these
are all of them. Uniqueness in each interval and the absence of other zeros follow.
-/

namespace ErdosSwarm.Erdos1114

open Polynomial

/-- The open intervals `(a + d k, a + d (k + 1))` are pairwise disjoint for `d > 0`. -/
theorem eq_of_mem_Ioo_of_mem_Ioo {a d x : ℝ} (hd : 0 < d) {j k : ℕ}
    (hj : x ∈ Set.Ioo (a + d * j) (a + d * (j + 1)))
    (hk : x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) : j = k := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have : d * ((j : ℝ) + 1) ≤ d * k := mul_le_mul_of_nonneg_left h' hd.le
    linarith [hj.2, hk.1]
  · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have : d * ((k : ℝ) + 1) ≤ d * j := mul_le_mul_of_nonneg_left h' hd.le
    linarith [hk.2, hj.1]

/-- The derivative of a real polynomial of degree `N + 1` is nonzero. -/
theorem derivative_ne_zero_of_natDegree {N : ℕ} {f : ℝ[X]} (hdegree : f.natDegree = N + 1) :
    f.derivative ≠ 0 := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hdegree
  intro h
  have hc := congrArg (fun p : ℝ[X] => p.coeff N) h
  simp only [coeff_derivative, coeff_zero] at hc
  have hlead : f.coeff (N + 1) ≠ 0 := by
    rw [← hdegree]
    exact leadingCoeff_ne_zero.mpr hf
  have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
  exact (mul_ne_zero hlead hN) hc

/-- Rolle's theorem: `f'` vanishes somewhere in each interval `(a + d k, a + d (k + 1))`. -/
theorem exists_derivative_root {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) {k : ℕ} (hk : k < N) :
    ∃ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)), f.derivative.eval x = 0 := by
  have hlt : a + d * k < a + d * (k + 1) := by linarith
  have h1 : f.eval (a + d * k) = 0 := hroots k hk.le
  have h2 : f.eval (a + d * (k + 1)) = 0 := by
    have := hroots (k + 1) hk
    simpa using this
  exact exists_hasDerivAt_eq_zero hlt f.continuousOn (h1.trans h2.symm)
    (fun x _ => f.hasDerivAt x)

/-- FC's `erdos_1114.variants.rolle`. -/
theorem rolle {N : ℕ} {a d : ℝ} (hd : 0 < d) {f : ℝ[X]}
    (hdegree : f.natDegree = N + 1)
    (hroots : ∀ j : ℕ, j ≤ N → f.eval (a + d * j) = 0) :
    (∀ k : ℕ, k < N →
      ∃! x : ℝ, x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)) ∧ f.derivative.eval x = 0) ∧
    (∀ x : ℝ, f.derivative.eval x = 0 →
      ∃ k : ℕ, k < N ∧ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1))) := by
  classical
  set p := f.derivative with hp_def
  have hp : p ≠ 0 := derivative_ne_zero_of_natDegree hdegree
  -- one chosen zero of `p` in each interval
  have hex : ∀ k : Fin N, ∃ x ∈ Set.Ioo (a + d * k) (a + d * (k + 1)), p.eval x = 0 :=
    fun k => exists_derivative_root hd hroots k.isLt
  choose c hc hc0 using hex
  have hinj : Function.Injective c := by
    intro j k hjk
    have hj' := hc j
    rw [hjk] at hj'
    exact Fin.ext (eq_of_mem_Ioo_of_mem_Ioo hd hj' (hc k))
  set S := Finset.univ.image c with hS_def
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hSsub : S ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hc0 k
  have hroots_le : p.roots.toFinset.card ≤ N := by
    calc p.roots.toFinset.card ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := card_roots' p
      _ ≤ f.natDegree - 1 := natDegree_derivative_le f
      _ = N := by omega
  have hSeq : S = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [hScard]; exact hroots_le)
  -- every zero of `p` is one of the chosen ones
  have hall : ∀ x : ℝ, p.eval x = 0 → ∃ k : Fin N, c k = x := by
    intro x hx
    have hxS : x ∈ S := by
      rw [hSeq, Multiset.mem_toFinset, mem_roots hp]
      exact hx
    obtain ⟨k, -, hkx⟩ := Finset.mem_image.mp hxS
    exact ⟨k, hkx⟩
  refine ⟨fun k hk => ⟨c ⟨k, hk⟩, ⟨hc ⟨k, hk⟩, hc0 ⟨k, hk⟩⟩, ?_⟩, fun x hx => ?_⟩
  · rintro y ⟨hy, hy0⟩
    obtain ⟨j, rfl⟩ := hall y hy0
    have := eq_of_mem_Ioo_of_mem_Ioo hd (hc j) hy
    have hj : j = ⟨k, hk⟩ := Fin.ext this
    rw [hj]
  · obtain ⟨k, rfl⟩ := hall x hx
    exact ⟨k, k.isLt, hc k⟩

example : type_of% @_root_.Erdos1114.erdos_1114.variants.rolle := @rolle

end ErdosSwarm.Erdos1114
