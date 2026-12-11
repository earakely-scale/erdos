import ErdosSwarm.Erdos530Gap93.InfiniteDeletion
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi

/-!
# One positive-density set whose large prefixes obey the 93/100 Sidon bound

Under `infiniteDeletionLaw delta` the survival bits of the sites `1, 2, …` are independent
and identically distributed, each with mean `q = 186757/216000`. The strong law of large
numbers therefore gives `|B_M| / M → q` almost surely, where `B_M = prefixSurvivors M ω`.
Almost surely, every sufficiently long prefix also avoids its Sidon target of size
`target M = ⌈κ √M⌉` (`ae_eventually_no_target`). The two parameters satisfy
`(93/100)² q − κ² = 352382219/182250000000000 > 0`, so together these facts give
`|S| < (93/100) √|B_M|` for every Sidon subset `S` of every sufficiently long prefix.
Fixing one outcome where both hold gives a single set `A = {i ≥ 1 | ω i = false}` of natural
density `q` whose restrictions `A ∩ [1,M]` all obey the bound once `M` is large.
-/

namespace ErdosSwarm.Erdos530Gap93

open Filter Finset MeasureTheory ProbabilityTheory ErdosSwarm.Erdos530Gap
open scoped Topology

noncomputable section

/-- The survival indicator of one deletion bit (`false` means the site survives). -/
def keepVal (b : Bool) : ℝ := if b = false then 1 else 0

/-- The survival indicator of the site `i + 1`. -/
def keepBit (i : ℕ) (ω : ℕ → Bool) : ℝ := keepVal (ω (i + 1))

theorem measurable_keepBit (i : ℕ) : Measurable (keepBit i) :=
  (Measurable.of_discrete (f := keepVal)).comp (measurable_pi_apply (i + 1))

/-- The survival indicators of distinct sites are independent. -/
theorem keepBit_indep :
    Pairwise fun i j => keepBit i ⟂ᵢ[infiniteDeletionLaw delta] keepBit j := by
  intro i j hij
  have h := iIndepFun_infinitePi (P := fun _ : ℕ => bernoulliMeasure true false delta)
    (X := fun _ => keepVal) (fun _ => Measurable.of_discrete)
  exact h.indepFun (i := i + 1) (j := j + 1) fun h' => hij (by omega)

/-- Every survival indicator has the law of `keepVal` under one Bernoulli bit. -/
theorem map_keepBit (i : ℕ) :
    (infiniteDeletionLaw delta).map (keepBit i) =
      (bernoulliMeasure true false delta).map keepVal := by
  calc (infiniteDeletionLaw delta).map (keepBit i)
      = ((infiniteDeletionLaw delta).map fun ω : ℕ → Bool => ω (i + 1)).map keepVal :=
        (Measure.map_map Measurable.of_discrete (measurable_pi_apply _)).symm
    _ = _ := by
      unfold infiniteDeletionLaw
      rw [Measure.infinitePi_map_eval]

theorem keepBit_identDistrib (i : ℕ) :
    IdentDistrib (keepBit i) (keepBit 0) (infiniteDeletionLaw delta)
      (infiniteDeletionLaw delta) where
  aemeasurable_fst := (measurable_keepBit i).aemeasurable
  aemeasurable_snd := (measurable_keepBit 0).aemeasurable
  map_eq := by rw [map_keepBit, map_keepBit]

theorem integrable_keepBit : Integrable (keepBit 0) (infiniteDeletionLaw delta) :=
  Integrable.of_bound (measurable_keepBit 0).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by unfold keepBit keepVal; split_ifs <;> simp)

theorem q_eq : q = 186757 / 216000 := by
  norm_num [q, delta]

/-- The mean survival probability is `q = 1 - delta`. -/
theorem integral_keepBit : ∫ ω, keepBit 0 ω ∂infiniteDeletionLaw delta = q := by
  have h1 : (infiniteDeletionLaw delta).map (fun ω : ℕ → Bool => ω (0 + 1)) =
      bernoulliMeasure true false delta := by
    unfold infiniteDeletionLaw
    exact Measure.infinitePi_map_eval _ _
  change ∫ ω, keepVal (ω (0 + 1)) ∂infiniteDeletionLaw delta = q
  rw [← integral_map (measurable_pi_apply _).aemeasurable
    (Measurable.of_discrete (f := keepVal)).aestronglyMeasurable, h1,
    integral_bernoulliMeasure]
  simp [keepVal, q]

/-- The prefix count is the partial sum of the survival indicators. -/
theorem card_prefixSurvivors_eq_sum (M : ℕ) (ω : ℕ → Bool) :
    ((prefixSurvivors M ω).card : ℝ) = ∑ i ∈ range M, keepBit i ω := by
  rw [prefixSurvivors_eq_filter, Finset.card_filter, Nat.cast_sum]
  induction M with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [host]
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp [keepBit, keepVal]

/-- **Density.** Almost surely the prefix survivors have density `q`. -/
theorem ae_tendsto_card_prefixSurvivors :
    ∀ᵐ ω ∂infiniteDeletionLaw delta,
      Tendsto (fun M : ℕ => ((prefixSurvivors M ω).card : ℝ) / M) atTop (𝓝 q) := by
  filter_upwards [strong_law_ae keepBit integrable_keepBit keepBit_indep keepBit_identDistrib]
    with ω hω
  rw [integral_keepBit] at hω
  refine hω.congr fun M => ?_
  rw [card_prefixSurvivors_eq_sum, smul_eq_mul, inv_mul_eq_div]

/-- The exact slack between the squared Sidon coefficient at density `q` and `κ²`. -/
theorem slack_eq : (93 / 100 : ℝ) ^ 2 * q - kappa ^ 2 = 352382219 / 182250000000000 := by
  norm_num [q, kappa, gamma, delta]

theorem kappa_pos : 0 < kappa := by
  norm_num [kappa, q, gamma, delta]

/-- Deterministic transfer: if `κ² M < (93/100)² |B|` and `B` has no Sidon subset of size
`target M`, then every Sidon subset of `B` has fewer than `(93/100) √|B|` elements. -/
theorem card_lt_of_not_containsSidon {M : ℕ} {B S : Finset ℕ}
    (hdense : kappa ^ 2 * M < (93 / 100) ^ 2 * B.card)
    (hno : ¬containsSidon B (target M)) (hSB : S ⊆ B) (hS : IsSidon (S : Set ℕ)) :
    (S.card : ℝ) < 93 / 100 * Real.sqrt B.card := by
  have hlt : S.card < target M := by
    by_contra h
    rw [not_lt] at h
    obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq h
    exact hno ⟨T, hTS.trans hSB, Set.IsSidon.subset hS (by exact_mod_cast hTS), hT⟩
  have hceil : (target M : ℝ) < kappa * Real.sqrt M + 1 := by
    unfold target seedSize
    rw [sub_sub_cancel]
    exact Nat.ceil_lt_add_one (by have := kappa_pos; positivity)
  have hS1 : (S.card : ℝ) + 1 ≤ target M := by exact_mod_cast hlt
  have hsq : kappa * Real.sqrt M < 93 / 100 * Real.sqrt B.card := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hdense
  linarith

/-- **Simultaneous almost-sure statement.** Almost every mask has prefix density `q`, and
every Sidon subset of every sufficiently long prefix has fewer than `(93/100) √|B_M|`
elements. -/
theorem ae_density_and_sidon_bound :
    ∀ᵐ ω ∂infiniteDeletionLaw delta,
      Tendsto (fun M : ℕ => ((prefixSurvivors M ω).card : ℝ) / M) atTop (𝓝 q) ∧
      ∀ᶠ M : ℕ in atTop, ∀ S ⊆ prefixSurvivors M ω, IsSidon (S : Set ℕ) →
        (S.card : ℝ) < 93 / 100 * Real.sqrt (prefixSurvivors M ω).card := by
  filter_upwards [ae_tendsto_card_prefixSurvivors, ae_eventually_no_target] with ω hd hno
  refine ⟨hd, ?_⟩
  have hc : kappa ^ 2 / (93 / 100) ^ 2 < q := by
    rw [div_lt_iff₀ (by norm_num)]
    linarith [slack_eq]
  filter_upwards [hno, (tendsto_order.1 hd).1 _ hc, eventually_gt_atTop 0] with M hM hgt hpos
  intro S hSB hS
  refine card_lt_of_not_containsSidon ?_ hM hSB hS
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hpos
  rw [div_lt_div_iff₀ (by norm_num) hMpos] at hgt
  linarith

/-- The survivor set of one mask: the positive integers whose deletion bit is `false`. -/
def survivorSet (ω : ℕ → Bool) : Set ℕ := {i | 1 ≤ i ∧ ω i = false}

theorem survivorSet_inter_Icc (ω : ℕ → Bool) (M : ℕ) :
    survivorSet ω ∩ Set.Icc 1 M = ↑(prefixSurvivors M ω) := by
  rw [prefixSurvivors_eq_filter]
  ext i
  simp [survivorSet, host]
  tauto

/-- **Erdős #530 at 93/100 for one infinite set.** There is a set `A` of positive integers
with natural density `q = 186757/216000` such that, for every sufficiently large `M`, every
Sidon subset `S` of `A ∩ [1,M]` has `|S| < (93/100) √|A ∩ [1,M]|`. -/
theorem exists_density_set_sidon_bound :
    ∃ A : Set ℕ, A ⊆ Set.Ici 1 ∧
      Tendsto (fun M : ℕ => ((A ∩ Set.Icc 1 M).ncard : ℝ) / M) atTop
        (𝓝 (186757 / 216000)) ∧
      ∀ᶠ M : ℕ in atTop, ∀ S ⊆ A ∩ Set.Icc 1 M, IsSidon S →
        (S.ncard : ℝ) < 93 / 100 * Real.sqrt (A ∩ Set.Icc 1 M).ncard := by
  obtain ⟨ω, hd, hb⟩ := ae_density_and_sidon_bound.exists
  refine ⟨survivorSet ω, fun i hi => hi.1, ?_, ?_⟩
  · rw [← q_eq]
    simpa only [survivorSet_inter_Icc, Set.ncard_coe_finset] using hd
  · filter_upwards [hb] with M hM S hS hSid
    rw [survivorSet_inter_Icc] at hS ⊢
    rw [Set.ncard_coe_finset]
    have hfin : S.Finite := (Finset.finite_toSet _).subset hS
    have h := hM hfin.toFinset (fun x hx => hS (hfin.mem_toFinset.1 hx))
      (by simpa only [Set.Finite.coe_toFinset] using hSid)
    rwa [Set.ncard_eq_toFinset_card S hfin]

end

end ErdosSwarm.Erdos530Gap93
