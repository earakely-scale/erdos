import ErdosSwarm.Erdos5DifferenceCover

/-!
# An initial interval from finite differences

If a closed set misses positive numbers arbitrarily close to zero, then inside any interval
`(0,L)` one can choose arbitrarily many points whose positive differences all miss the set.
At each step prepend a small missing number. Closedness keeps each old point minus this
number in the complement.

Consequently, for the closed set of finite limit points of normalized prime gaps, either
the nine-point hypothesis of Banks, Freiberg and Maynard or the four-point hypothesis of
Merikoski implies Pintz's initial-interval statement. The three statements are those in
`FormalConjectures.ErdosProblems.«5»`.
-/

open Filter Set
open scoped Topology

namespace ErdosSwarm.Erdos5

/-- Small positive omissions of a closed set give arbitrarily long strictly increasing
tuples in every `(0,L)` whose entries and forward differences miss the set. -/
theorem exists_avoiding_tuple_of_small_omissions {S : Set ℝ} (hS : IsClosed S)
    (hmiss : ∀ ε > (0 : ℝ), ∃ x ∈ Ioo 0 ε, x ∉ S) (n : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ β : Fin n → ℝ, StrictMono β ∧ (∀ i, β i ∈ Ioo 0 L ∧ β i ∉ S) ∧
      ∀ i j, i < j → β j - β i ∉ S := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨β, hmono, hβ, hdiff⟩ := ih
    have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ i, x < β i ∧ β i - x ∉ S := by
      rw [Filter.eventually_all]
      intro i
      have hlim : Tendsto (fun x : ℝ => β i - x) (𝓝 0) (𝓝 (β i)) := by
        simpa using (tendsto_const_nhds (x := β i)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact (gt_mem_nhds (hβ i).1.1).and (hlim.eventually (hS.isOpen_compl.mem_nhds (hβ i).2))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
    obtain ⟨x, ⟨hx₀, hx⟩, hxS⟩ := hmiss (min L δ) (lt_min hL hδ)
    obtain ⟨hxL, hxδ⟩ := lt_min_iff.mp hx
    have hall := hball (y := x) (by simpa [Real.dist_eq, abs_of_pos hx₀] using hxδ)
    refine ⟨Fin.cons x β, Fin.strictMono_cons.mpr ⟨fun i => (hall i).1, hmono⟩, ?_, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨⟨⟨hx₀, hxL⟩, hxS⟩, hβ⟩
    · simpa [Fin.forall_fin_succ, hdiff, fun i => (hall i).2]

/-- A finite bound on the size of a tuple avoiding differences in a closed set forces
the set to contain an initial interval of positive length. -/
theorem initial_interval_of_finite_differences {S : Set ℝ} (hS : IsClosed S) {k : ℕ}
    (h : ∀ β : Fin (k + 1) → ℝ, (∀ i, 0 ≤ β i) → Monotone β →
      ∃ i j, i < j ∧ β j - β i ∈ S) :
    ∃ c > (0 : ℝ), Icc 0 c ⊆ S := by
  have hzero := zero_mem_of_finite_differences h
  by_contra hno
  have hmiss (ε : ℝ) (hε : 0 < ε) : ∃ x ∈ Ioo 0 ε, x ∉ S := by
    have hnsub : ¬ Icc 0 (ε / 2) ⊆ S := fun hsub => hno ⟨_, half_pos hε, hsub⟩
    obtain ⟨x, ⟨hx₀, hxε⟩, hxS⟩ := Set.not_subset.mp hnsub
    exact ⟨x, ⟨hx₀.lt_of_ne (fun he => hxS (he ▸ hzero)), hxε.trans_lt (half_lt_self hε)⟩, hxS⟩
  obtain ⟨β, hmono, hβ, hdiff⟩ :=
    exists_avoiding_tuple_of_small_omissions hS hmiss (k + 1) zero_lt_one
  obtain ⟨i, j, hij, hSij⟩ := h β (fun i => (hβ i).1.1.le) hmono.monotone
  exact hdiff i j hij hSij

/-- Conditional on the Banks–Freiberg–Maynard nine-point theorem, Pintz's interval exists. -/
theorem pintz_of_banks_freiberg_maynard
    (h : type_of% @_root_.Erdos5.erdos_5.variants.banks_freiberg_maynard) :
    type_of% @_root_.Erdos5.erdos_5.variants.pintz :=
  initial_interval_of_finite_differences isClosed_limitPointSet (k := 8) h

/-- Conditional on Merikoski's four-point theorem, Pintz's interval exists. -/
theorem pintz_of_merikoski (h : type_of% @_root_.Erdos5.erdos_5.variants.merikoski) :
    type_of% @_root_.Erdos5.erdos_5.variants.pintz :=
  initial_interval_of_finite_differences isClosed_limitPointSet (k := 3) (fun β _ hβ => h β hβ)

end ErdosSwarm.Erdos5
