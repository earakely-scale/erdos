import FormalConjectures.ErdosProblems.«501»

/-!
# Erdős Problem 501: Erdős–Hajnal, arbitrarily large finite independent sets

We prove `Erdos501.erdos_501.variants.erdosHajnal_finite`: if every `A x` (for `x : ℝ`) is a
bounded set of Lebesgue outer measure `< 1`, then for every `n` there is a finite set `X` of at
least `n` reals with `x ∉ A y` for all distinct `x, y ∈ X`.

Only `BddAbove (A x)` and `volume (A x) ≤ 1` are used, and no measurability is assumed.

Proof. By induction on `k` we show: above every bound `M` there is an independent `k`-set
(`exists_indep_above`). For the step, let `L = k + 2` and split `(M, M + L]` by the levels
`P m = {x ∈ (M, M + L] | ∀ z ∈ A x, z ≤ m}` (`m : ℕ`). They increase to `(M, M + L]`, and outer
measure is continuous from below for arbitrary sets (`Monotone.measure_iUnion`), so some
level has `volume (P m) > k + 1` (`exists_lowPart`). Take an independent `k`-set `X` above
`max m (M + L)`. Its sets cover at most `k` of outer measure, so some `t ∈ P m` lies in no
`A y` (`y ∈ X`). Every `y ∈ X` is above `m ≥ sup A t`, so `y ∉ A t`; and `t ≤ M + L < y`, so
`t ∉ X`. Hence `insert t X` is an independent `(k + 1)`-set above `M`.

The far-away choice is where boundedness enters: under CH, Sierpiński's well-ordering of
`[0, 1]` gives countable (null) sets `A x ⊆ [0, 1]` with no independent pair inside `[0, 1]`.
-/

namespace ErdosSwarm.Erdos501

open Set MeasureTheory
open scoped ENNReal

/-- The points of `(M, M + L]` whose set `A x` lies below the level `m`. -/
def lowPart (A : ℝ → Set ℝ) (M L : ℝ) (m : ℕ) : Set ℝ :=
  {x | x ∈ Ioc M (M + L) ∧ ∀ z ∈ A x, z ≤ m}

theorem lowPart_mono (A : ℝ → Set ℝ) (M L : ℝ) : Monotone (lowPart A M L) := by
  intro m m' h x hx
  exact ⟨hx.1, fun z hz => (hx.2 z hz).trans (by exact_mod_cast h)⟩

theorem iUnion_lowPart (A : ℝ → Set ℝ) (hA : ∀ x, BddAbove (A x)) (M L : ℝ) :
    ⋃ m, lowPart A M L m = Ioc M (M + L) := by
  ext x
  simp only [mem_iUnion, lowPart, mem_ofPred_eq]
  constructor
  · rintro ⟨_, hx, _⟩
    exact hx
  · intro hx
    obtain ⟨b, hb⟩ := hA x
    obtain ⟨m, hm⟩ := exists_nat_ge b
    exact ⟨m, hx, fun z hz => (hb hz).trans hm⟩

/-- Some level of `(M, M + (c + 2)]` has outer measure `> c + 1`. -/
theorem exists_lowPart (A : ℝ → Set ℝ) (hA : ∀ x, BddAbove (A x)) (M : ℝ) (c : ℕ) :
    ∃ m : ℕ, ((c + 1 : ℕ) : ℝ≥0∞) < volume (lowPart A M ((c : ℝ) + 2) m) := by
  have h := (lowPart_mono A M ((c : ℝ) + 2)).measure_iUnion (μ := volume)
  rw [iUnion_lowPart A hA, Real.volume_Ioc,
    show M + ((c : ℝ) + 2) - M = ((c + 2 : ℕ) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast] at h
  have hlt : ((c + 1 : ℕ) : ℝ≥0∞) < ⨆ m : ℕ, volume (lowPart A M ((c : ℝ) + 2) m) := by
    rw [← h]
    exact_mod_cast (show c + 1 < c + 2 by omega)
  exact lt_iSup_iff.mp hlt

/-- **Erdős–Hajnal, strong form.** If every `A x` is bounded above and has outer measure
`≤ 1`, then above every bound `M` there is an independent set of exactly `k` reals. -/
theorem exists_indep_above (A : ℝ → Set ℝ) (hA : ∀ x, BddAbove (A x))
    (hμ : ∀ x, volume (A x) ≤ 1) (k : ℕ) (M : ℝ) :
    ∃ X : Finset ℝ, X.card = k ∧ (X : Set ℝ).Pairwise (fun x y => x ∉ A y) ∧
      ∀ x ∈ X, M < x := by
  induction k generalizing M with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := exists_lowPart A hA M k
    obtain ⟨X, hXc, hXp, hXM⟩ := ih (max (m : ℝ) (M + ((k : ℝ) + 2)))
    have hU : volume (⋃ y ∈ X, A y) ≤ (k : ℝ≥0∞) :=
      calc volume (⋃ y ∈ X, A y) ≤ ∑ y ∈ X, volume (A y) := measure_biUnion_finset_le X A
        _ ≤ ∑ _y ∈ X, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ => hμ y
        _ = k := by simp [hXc]
    have hnot : ¬ lowPart A M ((k : ℝ) + 2) m ⊆ ⋃ y ∈ X, A y := by
      intro hsub
      have h1 := hm.trans_le ((measure_mono hsub).trans hU)
      have h2 : ¬ ((k + 1 : ℕ) : ℝ≥0∞) < (k : ℝ≥0∞) := by
        exact_mod_cast (show ¬ k + 1 < k by omega)
      exact h2 h1
    obtain ⟨t, ⟨htI, htA⟩, htU⟩ := not_subset.mp hnot
    simp only [mem_iUnion, not_exists] at htU
    have hty : ∀ y ∈ X, t < y := fun y hy =>
      lt_of_le_of_lt htI.2 (lt_of_le_of_lt (le_max_right _ _) (hXM y hy))
    refine ⟨insert t X, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => lt_irrefl t (hty t h)), hXc]
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hXp, fun y hy _ => ⟨htU y hy, fun hyA => ?_⟩⟩
      exact absurd (lt_of_le_of_lt (le_max_left _ _) (hXM y hy)) (not_lt.mpr (htA y hyA))
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact htI.1
      · have h1 := hXM x hx
        have h2 := le_max_right (m : ℝ) (M + ((k : ℝ) + 2))
        have h3 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith

/-- **Erdős–Hajnal (1960).** FC `erdos_501.variants.erdosHajnal_finite`: bounded sets of
outer measure `< 1` have arbitrarily large finite independent sets. -/
theorem erdosHajnal_finite : type_of% @Erdos501.erdos_501.variants.erdosHajnal_finite := by
  intro n A hb hμ
  obtain ⟨X, hX, hp, -⟩ :=
    exists_indep_above A (fun x => (hb x).bddAbove) (fun x => (hμ x).le) n 0
  exact ⟨X, hX.ge, hp⟩

end ErdosSwarm.Erdos501
