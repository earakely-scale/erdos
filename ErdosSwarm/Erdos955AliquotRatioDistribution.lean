import ErdosSwarm.Erdos955AliquotRatioConcentration
import ErdosSwarm.Erdos955PersistentRange

/-!
# The distribution of the aliquot ratio

The sublevel sets of `s n / n` have natural densities that vary continuously
with the threshold. Replacing `n` by `gcd(Y!, n)` gives a periodic sublevel
test. Apart from zero, a disagreement requires either a large approximation
error or a ratio close to the threshold.

The same short-interval bound at threshold one removes the positive abundance
margin in the density-zero theorem for the even persistent aliquot range.
The density-zero preimage conjecture of Erdős #955 remains open.
-/

namespace ErdosSwarm.Erdos955

open Filter
open _root_.Erdos955 (s)
open scoped Topology

private theorem exists_radius_eventually_partialDensity_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ t : ℝ, ∀ᶠ X : ℕ in atTop,
      {n : ℕ | |aliquotRatio n - t| ≤ η}.partialDensity Set.univ X < δ := by
  obtain ⟨η, hη, h⟩ := exists_radius_upperDensity_aliquotRatio_lt hδ
  refine ⟨η, hη, fun t => eventually_lt_of_limsup_lt (h t) ?_⟩
  exact isBoundedUnder_of ⟨1, Set.partialDensity_le_one _ Set.univ⟩

private theorem dist_partialDensity_le_of_agree_off {A B E : Set ℕ}
    (h : ∀ n, n ∉ E → (n ∈ A ↔ n ∈ B)) (X : ℕ) :
    dist (A.partialDensity Set.univ X) (B.partialDensity Set.univ X) ≤
      E.partialDensity Set.univ X := by
  have hAB : A ⊆ B ∪ E := fun n hn => or_iff_not_imp_right.mpr fun he => (h n he).mp hn
  have hBA : B ⊆ A ∪ E := fun n hn => or_iff_not_imp_right.mpr fun he => (h n he).mpr hn
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith only [partialDensity_le_add_of_subset_union hAB X],
    by linarith only [partialDensity_le_add_of_subset_union hBA X]⟩

private theorem exists_hasDensity_aliquotRatio_le (t : ℝ) :
    ∃ d : ℝ, {n : ℕ | aliquotRatio n ≤ t}.HasDensity d := by
  classical
  let A := {n : ℕ | aliquotRatio n ≤ t}
  apply cauchySeq_tendsto_of_complete (u := A.partialDensity Set.univ)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ := ε / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨η, hη, hwindow⟩ := exists_radius_eventually_partialDensity_lt hδ
  obtain ⟨Y, hY⟩ := exists_nat_gt (1 / (δ * η))
  have hYpos : 0 < (Y : ℝ) := (by positivity : 0 < 1 / (δ * η)).trans hY
  let M := Y.factorial
  let W := {n : ℕ | |aliquotRatio n - t| ≤ η}
  let E := {n : ℕ | 0 < n ∧ η ≤ aliquotRatio n - aliquotRatio (M.gcd n)}
  have hE (X : ℕ) : E.partialDensity Set.univ X < δ := by
    apply (partialDensity_aliquotRatio_sub_gcd_ge_le X (Nat.cast_pos.mp hYpos)
      (fun d hd hdY => Nat.dvd_factorial hd hdY) hη).trans_lt
    apply (div_lt_iff₀ (mul_pos hYpos hη)).mpr
    nlinarith only [(div_lt_iff₀ (mul_pos hδ hη)).mp hY]
  -- Make the gcd test agree at zero, where the one-sided approximation need not hold.
  let B := {n : ℕ | aliquotRatio (if n = 0 then 0 else M.gcd n) ≤ t}
  have hper : Function.Periodic (fun n : ℕ => aliquotRatio (M.gcd n) ≤ t) M := fun n => by simp
  obtain ⟨d, hB⟩ : ∃ d : ℝ, B.HasDensity d := by
    refine ⟨_, hasDensity_of_agree_off
      (ErdosSwarm.Erdos929.hasDensity_of_periodic (Nat.factorial_pos Y) hper)
      (Nat.hasDensity_zero_of_finite (Set.finite_singleton 0)) ?_⟩
    intro n hn
    simp [B, (show n ≠ 0 from hn)]
  have hagree (n : ℕ) (hn : n ∉ W ∪ E) : n ∈ A ↔ n ∈ B := by
    by_cases hn0 : n = 0
    · simp [A, B, hn0]
    change aliquotRatio n ≤ t ↔ aliquotRatio (if n = 0 then 0 else M.gcd n) ≤ t
    rw [if_neg hn0]
    have hpos := Nat.pos_of_ne_zero hn0
    refine ⟨fun ha => (aliquotRatio_gcd_le M hpos).trans ha, fun hb => ?_⟩
    by_contra! hgt
    have herr : aliquotRatio n - aliquotRatio (M.gcd n) < η :=
      lt_of_not_ge fun he => hn (Or.inr ⟨hpos, he⟩)
    apply hn
    left
    change |aliquotRatio n - t| ≤ η
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)]
    linarith only [herr, hb]
  have hnear : ∀ᶠ X : ℕ in atTop, dist (A.partialDensity Set.univ X) d < ε / 2 := by
    filter_upwards [hwindow t, Metric.tendsto_nhds.mp hB δ hδ] with X hw hb
    change W.partialDensity Set.univ X < δ at hw
    have hbound := (dist_partialDensity_le_of_agree_off hagree X).trans
      (partialDensity_le_add_of_subset_union (A := W ∪ E) (B := W) (E := E) Set.Subset.rfl X)
    calc
      _ ≤ dist (A.partialDensity Set.univ X) (B.partialDensity Set.univ X) +
          dist (B.partialDensity Set.univ X) d := dist_triangle _ _ _
      _ < ε / 2 := by linarith only [hbound, hw, hE X, hb, show 3 * δ = ε / 2 by dsimp [δ]; ring]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  refine ⟨N, fun m hm n hn => (dist_triangle_right _ _ d).trans_lt ?_⟩
  linarith only [hN m hm, hN n hn]

/-- At every real threshold the ratios at or below it have a natural density.
These densities define a continuous function of the threshold. -/
theorem exists_continuous_aliquotRatio_distribution :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ t : ℝ, {n : ℕ | aliquotRatio n ≤ t}.HasDensity (F t) := by
  let F := fun t : ℝ => {n : ℕ | aliquotRatio n ≤ t}.upperDensity
  have hF (t : ℝ) : {n : ℕ | aliquotRatio n ≤ t}.HasDensity (F t) := by
    obtain ⟨d, hd⟩ := exists_hasDensity_aliquotRatio_le t
    rwa [show F t = d from hd.limsup_eq]
  refine ⟨F, Metric.continuous_iff.mpr ?_, hF⟩
  intro t ε hε
  obtain ⟨η, hη, hwindow⟩ := exists_radius_eventually_partialDensity_lt (half_pos hε)
  refine ⟨η, hη, fun u hu => ?_⟩
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (Real.dist_eq u t ▸ hu)
  have hagree (n : ℕ) (hn : n ∉ {n : ℕ | |aliquotRatio n - t| ≤ η}) :
      aliquotRatio n ≤ u ↔ aliquotRatio n ≤ t := by
    change ¬ |aliquotRatio n - t| ≤ η at hn
    rw [abs_le] at hn
    constructor <;> intro h <;> by_contra! h' <;> apply hn <;> constructor <;>
      linarith only [h, h', hlo, hhi, hη]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((hF u).dist (hF t))
  filter_upwards [hwindow t] with X hX
  exact (dist_partialDensity_le_of_agree_off (A := {n : ℕ | aliquotRatio n ≤ u})
    (B := {n : ℕ | aliquotRatio n ≤ t}) hagree X).trans hX.le

/-- Even nondeficient numbers admitting arbitrarily long aliquot prehistories
have natural density zero. This includes the perfect numbers. -/
theorem hasDensity_zero_persistentAliquotRange_inter_even_nondeficient :
    (persistentAliquotRange ∩ {n : ℕ | Even n ∧ n ≤ s n}).HasDensity 0 := by
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun X => ha.trans_le (by positivity), ?_⟩
  intro δ hδ
  obtain ⟨η, hη, hwindow⟩ := exists_radius_eventually_partialDensity_lt (half_pos hδ)
  let B := persistentAliquotRange ∩ {n : ℕ | Even n ∧ (1 + η) * (n : ℝ) ≤ s n}
  let W := {n : ℕ | |aliquotRatio n - 1| ≤ η}
  have hcover : persistentAliquotRange ∩ {n : ℕ | Even n ∧ n ≤ s n} ⊆ B ∪ W := by
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      exact Or.inl ⟨hn.1, hn.2.1, by simp⟩
    have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rcases le_or_gt (1 + η) (aliquotRatio n) with h | h
    · exact Or.inl ⟨hn.1, hn.2.1, (le_div_iff₀ hpos).mp h⟩
    · have hnd : (1 : ℝ) ≤ aliquotRatio n := (le_div_iff₀ hpos).mpr (by
        simpa only [one_mul] using (Nat.cast_le (α := ℝ)).mpr hn.2.2)
      right
      change |aliquotRatio n - 1| ≤ η
      rw [abs_of_nonneg (sub_nonneg.mpr hnd)]
      linarith only [h]
  have hB : B.HasDensity 0 := hasDensity_zero_persistentAliquotRange_inter_strongly_abundant hη
  filter_upwards [hB.eventually_lt_const (half_pos hδ), hwindow 1] with X hb hw
  change W.partialDensity Set.univ X < δ / 2 at hw
  exact (partialDensity_le_add_of_subset_union hcover X).trans_lt (by linarith only [hb, hw])

end ErdosSwarm.Erdos955
