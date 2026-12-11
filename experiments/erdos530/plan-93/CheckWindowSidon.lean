import ErdosSwarm

/-!
# Checks for Sidon subsets of translated windows with exactly `k` survivors

The examples restate the upper bound, the sharp maximum and the moving-window failure at
`q = 186757/216000` with the window written as a translated interval. They specialize the
maximum to `k = 0`, `k = M` and `M = 0`, and unfold the failure's quantifier order: beyond
every `M₀` one length `M` fails after every prescribed start, so no eventual bound holds
uniformly over starts. The last deterministic example reads the host `{1, 3}` of length three
off a word. The almost-sure examples restate the results at the #530 deletion parameter
`delta = 29243/216000` (deleted with probability `delta`), check the same quantifier order almost
surely, and restate the single set that obeys the fixed-progression bound but fails on windows.
-/

open Filter MeasureTheory
open scoped Topology
open ErdosSwarm.Erdos530Gap93

example (ω : ℕ → Bool) (a M : ℕ) (S : Set ℕ)
    (hS : S ⊆ survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M) (hSid : IsSidon S) :
    S.ncard ≤ min (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard (Erdos30.h M) := by
  rw [← progressionPrefix_one] at hS ⊢
  exact ncard_le_min_of_sidon_subset_window ω a M hS hSid

example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    {M k : ℕ} (hk : k ≤ M) (N : ℕ) :
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard = k ∧
      ∃ S ⊆ survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M, IsSidon S ∧ S.ncard = c}
      (min k (Erdos30.h M)) := by
  simpa only [progressionPrefix_one] using isGreatest_late_window_sidon ω hrec hk N

/-- `k = 0`: the best Sidon size in windows without survivors is `0`. -/
example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    (M N : ℕ) :
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = 0 ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c} 0 := by
  have h := isGreatest_late_window_sidon ω hrec (Nat.zero_le M) N
  rwa [min_eq_left (Nat.zero_le _)] at h

/-- `k = M`: in fully surviving windows the best Sidon size is `h M`. -/
example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    (M N : ℕ) :
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c}
      (Erdos30.h M) := by
  have h := isGreatest_late_window_sidon ω hrec (le_refl M) N
  rwa [min_eq_right (ErdosSwarm.Erdos30.h_le_self M)] at h

/-- `M = 0`: the empty window has no survivors, and the maximum is `0`. -/
example (ω : ℕ → Bool) (a : ℕ) : survivorSet ω ∩ progressionPrefix a 1 0 = ∅ := by
  simp [progressionPrefix]

example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    (N : ℕ) :
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 0).ncard = 0 ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 0, IsSidon S ∧ S.ncard = c} 0 := by
  have h := isGreatest_late_window_sidon ω hrec (le_refl 0) N
  rwa [ErdosSwarm.Erdos30.h_zero, min_self] at h

example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i) :
    ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
      (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard =
        ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
      |((survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard : ℝ) / M - 186757 / 216000|
        ≤ 1 / M ∧
      ∃ S ⊆ survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M, IsSidon S ∧
        ¬ (S.ncard : ℝ) <
          93 / 100 * Real.sqrt (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard := by
  simpa only [progressionPrefix_one] using frequently_late_window_not_sidon_bound ω hrec

/-- Quantifier order: beyond every `M₀` there is one length `M` that fails after every
prescribed start `N`. -/
example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i) :
    ∀ M₀ : ℕ, ∃ M ≥ M₀, ∀ N : ℕ, ∃ a ≥ N,
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard ≤ S.ncard := by
  intro M₀
  obtain ⟨M, hM, hfail⟩ := frequently_atTop.1 (frequently_late_window_not_sidon_bound ω hrec) M₀
  refine ⟨M, hM, fun N => ?_⟩
  obtain ⟨a, ha, -, -, S, hS, hSid, hn⟩ := hfail N
  exact ⟨a, ha, S, hS, hSid, not_lt.mp hn⟩

/-- So no eventual strict 93/100 bound holds uniformly over all starts. -/
example (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i) :
    ¬ ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, ∀ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard := by
  intro hev
  obtain ⟨M, hfail, hbound⟩ :=
    ((frequently_late_window_not_sidon_bound ω hrec).and_eventually hev).exists
  obtain ⟨a, -, -, -, S, hS, hSid, hn⟩ := hfail 0
  exact hn (hbound a S hS hSid)

/-- The word `false, true, false, true` after `s` leaves exactly `s + 1` and `s + 3` in the
window of length three. -/
example (ω : ℕ → Bool) (s : ℕ) (h1 : ω (s + 1) = false) (h2 : ω (s + 2) = true)
    (h3 : ω (s + 3) = false) (h4 : ω (s + 4) = true) :
    survivorSet ω ∩ progressionPrefix s 1 3 = {s + 1, s + 3} := by
  rw [survivorSet_inter_window_of_word ω {1, 3} (by decide) ?_]
  · simp [Set.image_insert_eq]
  · intro i
    fin_cases i <;> simp [h1, h2, h3, h4]

/-- The deletion parameter is `29243/216000`, and `1 - delta` is the survival density `q`. -/
example : (delta : ℝ) = 29243 / 216000 ∧ 1 - (delta : ℝ) = 186757 / 216000 := by
  norm_num [delta]

example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
    ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i :=
  ae_words_recur_delta

/-- Almost-sure sharp maximum, with the window written as a translated interval. -/
example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ M k : ℕ, k ≤ M → ∀ N : ℕ,
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard = k ∧
      ∃ S ⊆ survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M, IsSidon S ∧ S.ncard = c}
      (min k (Erdos30.h M)) := by
  simpa only [progressionPrefix_one] using ae_isGreatest_late_window_sidon

/-- Almost surely, `k = M` gives `h M` and `k = 0` gives `0` after every start. -/
example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ M N : ℕ,
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c} (Erdos30.h M) ∧
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = 0 ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c} 0 := by
  filter_upwards [ae_isGreatest_late_window_sidon] with ω hω M N
  refine ⟨?_, ?_⟩
  · have h := hω M M le_rfl N
    rwa [min_eq_right (ErdosSwarm.Erdos30.h_le_self M)] at h
  · have h := hω M 0 (Nat.zero_le M) N
    rwa [min_eq_left (Nat.zero_le _)] at h

/-- Almost-sure failure, with the window written as a translated interval. -/
example : ∀ᵐ ω ∂infiniteDeletionLaw delta, ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
    (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard = ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
    |((survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard : ℝ) / M - 186757 / 216000|
      ≤ 1 / M ∧
    ∃ S ⊆ survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M, IsSidon S ∧
      ¬ (S.ncard : ℝ) <
        93 / 100 * Real.sqrt (survivorSet ω ∩ (fun j => a + j) '' Set.Icc 1 M).ncard := by
  simpa only [progressionPrefix_one] using ae_frequently_late_window_not_sidon_bound

/-- Almost-sure quantifier order: beyond every `M₀` one length `M` fails after every start `N`,
so almost surely no eventual strict bound holds uniformly over starts. -/
example : ∀ᵐ ω ∂infiniteDeletionLaw delta, (∀ M₀ : ℕ, ∃ M ≥ M₀, ∀ N : ℕ, ∃ a ≥ N,
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard ≤ S.ncard) ∧
    ¬ ∀ᶠ M : ℕ in atTop, ∀ a : ℕ, ∀ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S →
      (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard := by
  filter_upwards [ae_frequently_late_window_not_sidon_bound] with ω hω
  refine ⟨fun M₀ => ?_, fun hev => ?_⟩
  · obtain ⟨M, hM, hfail⟩ := frequently_atTop.1 hω M₀
    refine ⟨M, hM, fun N => ?_⟩
    obtain ⟨a, ha, -, -, S, hS, hSid, hn⟩ := hfail N
    exact ⟨a, ha, S, hS, hSid, not_lt.mp hn⟩
  · obtain ⟨M, hfail, hbound⟩ := (hω.and_eventually hev).exists
    obtain ⟨a, -, -, -, S, hS, hSid, hn⟩ := hfail 0
    exact hn (hbound a S hS hSid)

/-- One set: density `q` and the eventual strict bound on every fixed progression, yet failure on
moving windows of arbitrarily large length after every start. -/
example : ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
    (∀ a d : ℕ, 0 < d →
      Tendsto (fun M : ℕ => ((A ∩ progressionPrefix a d M).ncard : ℝ) / M)
        atTop (𝓝 (186757 / 216000)) ∧
      ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ progressionPrefix a d M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix a d M).ncard) ∧
    ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
      (A ∩ (fun j => a + j) '' Set.Icc 1 M).ncard = ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
      |((A ∩ (fun j => a + j) '' Set.Icc 1 M).ncard : ℝ) / M - 186757 / 216000| ≤ 1 / M ∧
      ∃ S ⊆ A ∩ (fun j => a + j) '' Set.Icc 1 M, IsSidon S ∧
        ¬ (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ (fun j => a + j) '' Set.Icc 1 M).ncard := by
  simpa only [progressionPrefix_one] using exists_density_set_fixed_bound_and_moving_failure

/-- info: 'ErdosSwarm.Erdos530Gap93.progressionPrefix_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms progressionPrefix_one

/-- info: 'ErdosSwarm.Erdos530Gap93.finite_survivorSet_inter_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finite_survivorSet_inter_window

/-- info: 'ErdosSwarm.Erdos530Gap93.ncard_le_h_of_subset_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_le_h_of_subset_window

/-- info: 'ErdosSwarm.Erdos530Gap93.ncard_le_min_of_sidon_subset_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ncard_le_min_of_sidon_subset_window

/-- info: 'ErdosSwarm.Erdos530Gap93.survivorSet_inter_window_of_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms survivorSet_inter_window_of_word

/-- info: 'ErdosSwarm.Erdos530Gap93.exists_late_window_sidon_eq_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_late_window_sidon_eq_min

/-- info: 'ErdosSwarm.Erdos530Gap93.isGreatest_late_window_sidon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isGreatest_late_window_sidon

/-- info: 'ErdosSwarm.Erdos530Gap93.late_window_sidon_failure_of_sqrt_le_h' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms late_window_sidon_failure_of_sqrt_le_h

/-- info: 'ErdosSwarm.Erdos530Gap93.frequently_late_window_sidon_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequently_late_window_sidon_failure

/-- info: 'ErdosSwarm.Erdos530Gap93.frequently_late_window_not_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frequently_late_window_not_sidon_bound

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_words_recur_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_words_recur_delta

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_isGreatest_late_window_sidon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_isGreatest_late_window_sidon

/-- info: 'ErdosSwarm.Erdos530Gap93.ae_frequently_late_window_not_sidon_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ae_frequently_late_window_not_sidon_bound

/-- info: 'ErdosSwarm.Erdos530Gap93.exists_density_set_fixed_bound_and_moving_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_density_set_fixed_bound_and_moving_failure
