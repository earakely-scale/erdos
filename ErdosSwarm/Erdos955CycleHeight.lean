import ErdosSwarm.Erdos955AbundantEscape
import ErdosSwarm.Erdos955InjectiveContraction

/-!
# Uniform escape on injective aliquot domains and the height of a cycle

On each forward-invariant set where the aliquot sum is injective, starts
with a nonincreasing first step have natural density zero. The abundant
starts below a prescribed scale at time `k` satisfy an upper density bound
independent of the domain. Together these give a common time threshold for
all such domains.

The aliquot sum is bijective on its periodic points. There the maximum
over one minimal period bounds every forward iterate. For each fixed real
multiplier, the periodic starts whose maximum is at most that multiplier
times the starting value have natural density zero.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)

/-- At scales eventually bounded by every exponential of base greater than
one, a single time threshold works for every invariant injective domain. -/
theorem uniform_upperDensity_aliquot_escape_of_injOn (g : ℕ → ℝ)
    (hg : ∀ c > (1 : ℝ), ∀ᶠ k : ℕ in atTop, g k ≤ c ^ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ P : Set ℕ, Set.MapsTo s P P → Set.InjOn s P →
      {n ∈ P | (s^[k] n : ℝ) ≤ g k * n}.upperDensity < ε := by
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((tendsto_upperDensity_aliquotEscapeExceptions g hg).eventually_lt_const hε)
  refine ⟨K, fun k hk P hmap hinj => ?_⟩
  have hz : (P ∩ {n : ℕ | s n ≤ n}).upperDensity = 0 :=
    (hasDensity_zero_nonincreasing_aliquot_of_injOn hmap hinj).limsup_eq
  have hcover : {n ∈ P | (s^[k] n : ℝ) ≤ g k * n} ⊆
      aliquotEscapeExceptions k (g k) ∪ (P ∩ {n : ℕ | s n ≤ n}) := by
    rintro n ⟨hn, hslow⟩
    rcases lt_or_ge n (s n) with ha | hd
    · exact Or.inl ⟨ha, hslow⟩
    · exact Or.inr ⟨hn, hd⟩
  calc
    _ ≤ _ + _ := upperDensity_le_add_of_subset_union hcover
    _ < ε := by simpa only [hz, add_zero] using hK k hk

/-- The largest aliquot iterate over the indices of one minimal period of `n`. -/
noncomputable def aliquotCycleHeight (n : ℕ) : ℕ :=
  (Finset.range (Function.minimalPeriod s n)).sup fun j => s^[j] n

/-- On a periodic orbit, bounding the maximum over one period by `C * n`
is equivalent to bounding every iterate from `n` by the same quantity. -/
theorem aliquotCycleHeight_le_iff {n : ℕ} (hn : n ∈ Function.periodicPts s) (C : ℝ) :
    (aliquotCycleHeight n : ℝ) ≤ C * n ↔ ∀ j : ℕ, (s^[j] n : ℝ) ≤ C * n := by
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts hn
  constructor
  · intro h j
    have hj := Finset.le_sup (f := fun i => s^[i] n) (Finset.mem_range.mpr (Nat.mod_lt j hp))
    rw [Function.iterate_mod_minimalPeriod_eq] at hj
    exact (Nat.cast_le.mpr hj).trans h
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup (Finset.range _)
      (Finset.nonempty_range_iff.mpr hp.ne') (fun i => s^[i] n)
    rw [aliquotCycleHeight, hj]
    exact h j

/-- For each fixed real `C`, periodic starts with cycle height at most
`C * n` have natural density zero, with arbitrary positive periods allowed. -/
theorem hasDensity_zero_bounded_aliquotCycleHeight (C : ℝ) :
    {n ∈ Function.periodicPts s | (aliquotCycleHeight n : ℝ) ≤ C * n}.HasDensity 0 := by
  let P := Function.periodicPts s
  let A := {n ∈ P | (aliquotCycleHeight n : ℝ) ≤ C * n}
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := uniform_upperDensity_aliquot_escape_of_injOn (fun _ => C)
    (fun _ hc => (tendsto_pow_atTop_atTop_of_one_lt hc).eventually_ge_atTop C) hε
  let B := {n ∈ P | (s^[K] n : ℝ) ≤ C * n}
  have hbij := Function.bijOn_periodicPts s
  have hB : B.upperDensity < ε := hK K le_rfl P hbij.mapsTo hbij.injOn
  have hsub : A ⊆ B := fun _ hn => ⟨hn.1, (aliquotCycleHeight_le_iff hn.1 C).mp hn.2 K⟩
  have hev := eventually_lt_of_limsup_lt hB
    (isBoundedUnder_of ⟨1, B.partialDensity_le_one Set.univ⟩)
  exact hev.mono fun X hX => (partialDensity_mono_nat hsub X).trans_lt hX

end ErdosSwarm.Erdos955
