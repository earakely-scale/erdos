import ErdosSwarm.Erdos530Gap93.DeletionWords
import ErdosSwarm.Erdos30Limsup
import ErdosSwarm.Erdos530Spread

/-!
# Sidon subsets of translated windows with exactly `k` survivors (Erdős #30 / #530)

For a mask `ω`, the window of length `M` after the start `a` is
`progressionPrefix a 1 M = {a+1, …, a+M}`, and its host is
`survivorSet ω ∩ progressionPrefix a 1 M`. A Sidon subset of the host translates back into
`[1, M]`, so it has at most `min k (h M)` elements when the host has `k` survivors
(`ncard_le_min_of_sidon_subset_window`, valid for every mask and every start).

Conversely, suppose every finite binary word occurs in `ω` after every prescribed start.
For `k ≤ M`, trim or extend a maximum Sidon subset of `[1, M]` (`Erdos30.exists_eq_h`) to a
host `H ⊆ [1, M]` of cardinality `k` and read `H` off as a word. Its late occurrences give
windows with exactly `k` survivors containing a translated Sidon set of size `min k (h M)`.
So `min k (h M)` is the greatest Sidon size over such windows after any start
(`isGreatest_late_window_sidon`).

With `k = ⌊c M⌋₊` for any `0 ≤ c ≤ 1` and the infinitely many `M` with `√M ≤ h M`
(`Erdos30.frequently_sqrt_le_h`), there are windows after any start whose survivor density
is within `1/M` of `c` and which contain a Sidon set of size at least `(93/100) √k`.
At `c = q = 186757/216000` the strict 93/100 bound of
`ae_density_and_sidon_bound_on_progressions` therefore fails on moving windows
(`frequently_late_window_not_sidon_bound`).

At the #530 deletion parameter `delta = 29243/216000`, almost every mask has every word
recurring after every start (`ae_exists_deletionWord_after`). So almost surely both the sharp
maximum and the moving-window failure hold (`ae_isGreatest_late_window_sidon`,
`ae_frequently_late_window_not_sidon_bound`). One set `A ⊆ Ici 1` has density `q` and the
eventual strict bound on every fixed progression, and still fails the bound on windows of
arbitrarily large length after every start
(`exists_density_set_fixed_bound_and_moving_failure`).
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter MeasureTheory
open scoped Topology

local notation "h" => _root_.Erdos30.h

/-- With step one, the progression prefix is the translated interval `{a+1, …, a+M}`. -/
theorem progressionPrefix_one (a M : ℕ) :
    progressionPrefix a 1 M = (fun j => a + j) '' Set.Icc 1 M := by
  simp only [progressionPrefix, one_mul]

theorem finite_survivorSet_inter_window (ω : ℕ → Bool) (a M : ℕ) :
    (survivorSet ω ∩ progressionPrefix a 1 M).Finite :=
  ((Set.finite_Icc 1 M).image _).inter_of_right _

/-- A Sidon subset of a translated window of length `M` has at most `h M` elements. -/
theorem ncard_le_h_of_subset_window {a M : ℕ} {S : Set ℕ}
    (hS : S ⊆ progressionPrefix a 1 M) (hSid : IsSidon S) : S.ncard ≤ h M := by
  classical
  let T : Finset ℕ := (Finset.Icc 1 M).filter fun j => a + j ∈ S
  have hT : IsSidon (T : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [T, Finset.mem_coe, Finset.mem_filter] at hi₁ hj₁ hi₂ hj₂
    rcases hSid _ hi₁.2 _ hj₁.2 _ hi₂.2 _ hj₂.2 (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have hST : S ⊆ (fun j => a + j) '' (T : Set ℕ) := by
    intro x hx
    have hx' := hS hx
    rw [progressionPrefix_one] at hx'
    obtain ⟨j, hj, rfl⟩ := hx'
    exact ⟨j, by simpa [T] using ⟨hj, hx⟩, rfl⟩
  calc S.ncard ≤ ((fun j => a + j) '' (T : Set ℕ)).ncard :=
        Set.ncard_le_ncard hST (T.finite_toSet.image _)
    _ ≤ (T : Set ℕ).ncard := Set.ncard_image_le T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ ≤ h M := ErdosSwarm.Erdos30.card_le_h hT (Finset.filter_subset _ _)

/-- **Upper bound.** For every mask and every start, a Sidon subset of the survivors in a
window of length `M` has at most `min k (h M)` elements, where `k` is the number of
survivors in the window. -/
theorem ncard_le_min_of_sidon_subset_window (ω : ℕ → Bool) (a M : ℕ) {S : Set ℕ}
    (hS : S ⊆ survivorSet ω ∩ progressionPrefix a 1 M) (hSid : IsSidon S) :
    S.ncard ≤ min (survivorSet ω ∩ progressionPrefix a 1 M).ncard (h M) :=
  le_min (Set.ncard_le_ncard hS (finite_survivorSet_inter_window ω a M))
    (ncard_le_h_of_subset_window (hS.trans Set.inter_subset_right) hSid)

/-- If the mask spells the indicator word of `H ⊆ [1, M]` (with one padding bit) after
`s`, then the survivors in the window after `s` are exactly the translate `s + H`. -/
theorem survivorSet_inter_window_of_word (ω : ℕ → Bool) {s M : ℕ} (H : Finset ℕ)
    (hH : H ⊆ Finset.Icc 1 M)
    (hω : ∀ i : Fin (M + 1), ω (s + i.val + 1) = decide (i.val + 1 ∉ H)) :
    survivorSet ω ∩ progressionPrefix s 1 M = (fun j => s + j) '' (H : Set ℕ) := by
  have key : ∀ j, 1 ≤ j → j ≤ M → (ω (s + j) = false ↔ j ∈ H) := by
    intro j hj1 hjM
    have hw := hω ⟨j - 1, by omega⟩
    simp only at hw
    rw [show s + (j - 1) + 1 = s + j by omega, show j - 1 + 1 = j by omega] at hw
    rw [hw]
    simp
  ext x
  rw [progressionPrefix_one]
  constructor
  · rintro ⟨⟨_, hx⟩, j, ⟨hj1, hjM⟩, rfl⟩
    exact ⟨j, Finset.mem_coe.mpr ((key j hj1 hjM).1 hx), rfl⟩
  · rintro ⟨j, hj, rfl⟩
    have hjI := Finset.mem_Icc.mp (hH (Finset.mem_coe.mp hj))
    exact ⟨⟨show 1 ≤ s + j by omega, (key j hjI.1 hjI.2).2 (Finset.mem_coe.mp hj)⟩, j, hjI, rfl⟩

/-- **Attainment after every start.** If every finite binary word occurs in `ω` after every
prescribed start, then for `k ≤ M` and every `N` there is a start `a ≥ N` whose window of
length `M` has exactly `k` survivors and a Sidon subset of size `min k (h M)`. -/
theorem exists_late_window_sidon_eq_min (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    {M k : ℕ} (hk : k ≤ M) (N : ℕ) :
    ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = k ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = min k (h M) := by
  classical
  obtain ⟨F, hFI, hFS, hFc⟩ := ErdosSwarm.Erdos30.exists_eq_h M
  obtain ⟨S₀, hS₀F, hS₀c⟩ := Finset.exists_subset_card_eq
    (show min k (h M) ≤ F.card by rw [hFc]; exact min_le_right _ _)
  obtain ⟨H, hS₀H, hHI, hHc⟩ := Finset.exists_subsuperset_card_eq (n := k) (hS₀F.trans hFI)
    (by rw [hS₀c]; exact min_le_left _ _) (by simpa using hk)
  obtain ⟨s, hsN, hs⟩ := hrec (M + 1) M.succ_pos (fun i => decide (i.val + 1 ∉ H)) N
  have hwin := survivorSet_inter_window_of_word ω H hHI hs
  refine ⟨s, hsN, ?_, (fun j => s + j) '' (S₀ : Set ℕ), ?_, ?_, ?_⟩
  · rw [hwin, Set.ncard_image_of_injective _ (add_right_injective s), Set.ncard_coe_finset, hHc]
  · rw [hwin]
    exact Set.image_mono (Finset.coe_subset.mpr hS₀H)
  · exact Erdos530.isSidon_image_add_left s (Set.IsSidon.subset hFS (Finset.coe_subset.mpr hS₀F))
  · rw [Set.ncard_image_of_injective _ (add_right_injective s), Set.ncard_coe_finset, hS₀c]

/-- **The sharp maximum.** Under late recurrence of every word, for `k ≤ M` and every
prescribed start `N`, the greatest Sidon size over windows of length `M` after `N` with
exactly `k` survivors is `min k (h M)`. -/
theorem isGreatest_late_window_sidon (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    {M k : ℕ} (hk : k ≤ M) (N : ℕ) :
    IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = k ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c}
      (min k (h M)) := by
  refine ⟨exists_late_window_sidon_eq_min ω hrec hk N, ?_⟩
  rintro c ⟨a, -, hcard, S, hS, hSid, rfl⟩
  rw [← hcard]
  exact ncard_le_min_of_sidon_subset_window ω a M hS hSid

/-- At a length with `√M ≤ h M`, the windows with `⌊c M⌋₊` survivors are within `1/M` of
density `c` and contain a Sidon subset of size at least `(93/100) √⌊c M⌋₊`. -/
theorem late_window_sidon_failure_of_sqrt_le_h (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {M : ℕ} (hM : 1 ≤ M)
    (hh : Real.sqrt M ≤ h M) (N : ℕ) :
    ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = ⌊c * M⌋₊ ∧
      |((survivorSet ω ∩ progressionPrefix a 1 M).ncard : ℝ) / M - c| ≤ 1 / M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard ≤ S.ncard := by
  set k := ⌊c * M⌋₊ with hk_def
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hcM : 0 ≤ c * M := mul_nonneg hc0 hMpos.le
  have hk_le : (k : ℝ) ≤ c * M := Nat.floor_le hcM
  have hk_gt : c * M < k + 1 := Nat.lt_floor_add_one _
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ M := hk_le.trans (by nlinarith)
    exact_mod_cast this
  obtain ⟨a, haN, hcard, S, hS, hSid, hSc⟩ := exists_late_window_sidon_eq_min ω hrec hkM N
  refine ⟨a, haN, hcard, ?_, S, hS, hSid, ?_⟩
  · have e : (k : ℝ) / M - c = ((k : ℝ) - c * M) / M := by
      rw [sub_div, mul_div_cancel_right₀ _ hMpos.ne']
    rw [hcard, e, abs_div, abs_of_pos hMpos]
    refine (div_le_div_iff_of_pos_right hMpos).2 ?_
    rw [abs_le]
    constructor <;> linarith
  · rw [hcard, hSc]
    have hsk : Real.sqrt k ≤ k :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast Nat.le_self_pow two_ne_zero k⟩
    have hskM : Real.sqrt k ≤ h M :=
      (Real.sqrt_le_sqrt (by exact_mod_cast hkM)).trans hh
    have hmin : Real.sqrt k ≤ ((min k (h M) : ℕ) : ℝ) := by
      rw [Nat.cast_min]
      exact le_min hsk hskM
    have hnn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
    linarith

/-- **Moving windows defeat the strict bound.** Under late recurrence of every word, for
every `0 ≤ c ≤ 1` there are arbitrarily large `M` such that after every start `N` some window
of length `M` has `⌊c M⌋₊` survivors, density within `1/M` of `c`, and a Sidon subset of size
at least `(93/100) √⌊c M⌋₊`. -/
theorem frequently_late_window_sidon_failure (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i)
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
      (survivorSet ω ∩ progressionPrefix a 1 M).ncard = ⌊c * M⌋₊ ∧
      |((survivorSet ω ∩ progressionPrefix a 1 M).ncard : ℝ) / M - c| ≤ 1 / M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard ≤ S.ncard :=
  (ErdosSwarm.Erdos30.frequently_sqrt_le_h.and_eventually (eventually_ge_atTop 1)).mono
    fun _ hM N => late_window_sidon_failure_of_sqrt_le_h ω hrec hc0 hc1 hM.2 hM.1 N

/-- **At `q = 186757/216000`.** Under late recurrence of every word, there are arbitrarily
large `M` such that after every start some window of length `M` has `⌊q M⌋₊` survivors,
density within `1/M` of `q`, and a Sidon subset violating the strict 93/100 bound. -/
theorem frequently_late_window_not_sidon_bound (ω : ℕ → Bool)
    (hrec : ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i) :
    ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
      (survivorSet ω ∩ progressionPrefix a 1 M).ncard = ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
      |((survivorSet ω ∩ progressionPrefix a 1 M).ncard : ℝ) / M - 186757 / 216000| ≤ 1 / M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        ¬ (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard :=
  (frequently_late_window_sidon_failure ω hrec (c := 186757 / 216000) (by norm_num)
    (by norm_num)).mono fun _ hM N => by
      obtain ⟨a, haN, hcard, hdens, S, hS, hSid, hle⟩ := hM N
      exact ⟨a, haN, hcard, hdens, S, hS, hSid, not_lt.mpr hle⟩

/-- At the #530 deletion parameter, almost every mask has every positive-length word occurring
after every prescribed start. -/
theorem ae_words_recur_delta :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ m : ℕ, 0 < m → ∀ (w : Fin m → Bool) (N : ℕ),
      ∃ s ≥ N, ∀ i : Fin m, ω (s + i.val + 1) = w i :=
  ae_exists_deletionWord_after delta (by norm_num [delta]) (by norm_num [delta])

/-- **Almost-sure sharp maximum.** For almost every mask at the #530 deletion parameter, for all
`k ≤ M` and every prescribed start `N`, the greatest Sidon size over windows of length `M` after
`N` with exactly `k` survivors is `min k (h M)`. -/
theorem ae_isGreatest_late_window_sidon :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∀ M k : ℕ, k ≤ M → ∀ N : ℕ,
      IsGreatest {c : ℕ | ∃ a ≥ N, (survivorSet ω ∩ progressionPrefix a 1 M).ncard = k ∧
        ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧ S.ncard = c}
        (min k (h M)) := by
  filter_upwards [ae_words_recur_delta] with ω hω M k hk N
  exact isGreatest_late_window_sidon ω hω hk N

/-- **Almost-sure failure on moving windows.** For almost every mask at the #530 deletion
parameter there are arbitrarily large `M` such that after every start some window of length `M`
has `⌊q M⌋₊` survivors, density within `1/M` of `q = 186757/216000`, and a Sidon subset
violating the strict 93/100 bound. -/
theorem ae_frequently_late_window_not_sidon_bound :
    ∀ᵐ ω ∂infiniteDeletionLaw delta, ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
      (survivorSet ω ∩ progressionPrefix a 1 M).ncard = ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
      |((survivorSet ω ∩ progressionPrefix a 1 M).ncard : ℝ) / M - 186757 / 216000| ≤ 1 / M ∧
      ∃ S ⊆ survivorSet ω ∩ progressionPrefix a 1 M, IsSidon S ∧
        ¬ (S.ncard : ℝ) < 93 / 100 * Real.sqrt (survivorSet ω ∩ progressionPrefix a 1 M).ncard := by
  filter_upwards [ae_words_recur_delta] with ω hω
  exact frequently_late_window_not_sidon_bound ω hω

/-- **Fixed progressions versus moving windows.** One set `A ⊆ Ici 1` has density
`186757/216000` and the eventual strict 93/100 bound on every fixed progression with positive
step, yet for arbitrarily large `M` and after every start some window of length `M` has density
within `1/M` of `186757/216000` and violates that bound. -/
theorem exists_density_set_fixed_bound_and_moving_failure :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
      (∀ a d : ℕ, 0 < d →
        Tendsto (fun M : ℕ => ((A ∩ progressionPrefix a d M).ncard : ℝ) / M)
          atTop (𝓝 (186757 / 216000)) ∧
        ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ progressionPrefix a d M, IsSidon S →
          (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix a d M).ncard) ∧
      ∃ᶠ M : ℕ in atTop, ∀ N : ℕ, ∃ a ≥ N,
        (A ∩ progressionPrefix a 1 M).ncard = ⌊(186757 / 216000 : ℝ) * M⌋₊ ∧
        |((A ∩ progressionPrefix a 1 M).ncard : ℝ) / M - 186757 / 216000| ≤ 1 / M ∧
        ∃ S ⊆ A ∩ progressionPrefix a 1 M, IsSidon S ∧
          ¬ (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ progressionPrefix a 1 M).ncard := by
  obtain ⟨ω, hfix, hmove⟩ := (ae_density_and_sidon_bound_on_progressions.and
    ae_frequently_late_window_not_sidon_bound).exists
  exact ⟨survivorSet ω, fun _ hi => hi.1, by simpa only [q_eq] using hfix, hmove⟩

end ErdosSwarm.Erdos530Gap93
