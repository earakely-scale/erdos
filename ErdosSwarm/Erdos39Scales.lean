import FormalConjectures.ErdosProblems.«39»
import ErdosSwarm.Erdos39Compactness

/-!
# Erdős Problem 39 tested along a sequence of scales

Let `u k → ∞` with `u (k + 1) ≤ u k ^ (1 + δ)` for every `δ > 0` and all large `k`. A Sidon set
answers Problem 39 as soon as its counting function is large enough at the points `N = u k`, for
example at `N = 2 ^ (k ^ 2)`. Between two such points the count is monotone, and the loss in the
exponent is absorbed by `ε`. The condition that the set is infinite follows from the bounds.

These are only reformulations: they construct no new Sidon set.
-/

namespace ErdosSwarm.Erdos39

open Asymptotics Filter

/-- A lower bound for a monotone count along `u` gives one for all `N`, if `u (k + 1)` is at most
`u k ^ (1 + δ)` for every `δ > 0` and all large `k`. -/
theorem isBigO_rpow_of_scales {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hgap : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (u (k + 1) : ℝ) ≤ (u k : ℝ) ^ (1 + δ))
    {c : ℕ → ℕ} (hc : Monotone c)
    (h : ∀ ε : ℝ, 0 < ε →
      (fun k => (u k : ℝ) ^ (1 / 2 - ε)) =O[atTop] fun k => (c (u k) : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (N : ℝ) ^ (1 / 2 - ε)) =O[atTop] fun N => (c N : ℝ) := by
  obtain ⟨η, hη, hηε, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 / 2 :=
    ⟨min ε (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, hC, hb⟩ := (h (η / 2) (by positivity)).exists_pos
  obtain ⟨K, hK⟩ := eventually_atTop.1
    ((hb.bound.and (hgap η hη)).and (hu.eventually_ge_atTop 1))
  refine IsBigO.of_bound C (eventually_atTop.2 ⟨max 1 (u K), fun N hN => ?_⟩)
  have hN1 : 1 ≤ N := (le_max_left _ _).trans hN
  have hex : ∃ j, N < u (K + j) := by
    obtain ⟨m, hm⟩ := eventually_atTop.1 (hu.eventually_gt_atTop N)
    exact ⟨m, hm _ (by omega)⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have h1 := Nat.find_spec hex
    rw [h0, add_zero] at h1
    exact absurd ((le_max_right _ _).trans hN) h1.not_ge
  have hlo : u (K + i) ≤ N := not_lt.1 (Nat.find_min hex (by omega))
  have hhi : N < u (K + i + 1) := by
    have h1 := Nat.find_spec hex
    rwa [hi, ← add_assoc] at h1
  obtain ⟨⟨h1, h2⟩, h3⟩ := hK (K + i) (by omega)
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h3' : (1 : ℝ) ≤ u (K + i) := by exact_mod_cast h3
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1 ⊢
  calc (N : ℝ) ^ (1 / 2 - ε) ≤ (N : ℝ) ^ (1 / 2 - η) :=
        Real.rpow_le_rpow_of_exponent_le hN1' (by linarith)
    _ ≤ ((u (K + i) : ℝ) ^ (1 + η)) ^ (1 / 2 - η) :=
        Real.rpow_le_rpow (by positivity) (le_trans (by exact_mod_cast hhi.le) h2) (by linarith)
    _ = (u (K + i) : ℝ) ^ ((1 + η) * (1 / 2 - η)) := (Real.rpow_mul (by positivity) _ _).symm
    _ ≤ (u (K + i) : ℝ) ^ (1 / 2 - η / 2) :=
        Real.rpow_le_rpow_of_exponent_le h3' (by nlinarith)
    _ ≤ C * c (u (K + i)) := h1
    _ ≤ C * c N := by gcongr; exact hc hlo

/-- **Testing along scales.** Let `u k → ∞` with `u (k + 1) ≤ u k ^ (1 + o(1))`. Problem 39 holds
if and only if some Sidon set has the required count at every `N = u k`. The right side is the
open part. -/
theorem erdos_39_iff_scales {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hgap : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (u (k + 1) : ℝ) ≤ (u k : ℝ) ^ (1 + δ)) :
    (type_of% @_root_.Erdos39.erdos_39) ↔
      ∃ A : Set ℕ, IsSidon A ∧ ∀ ε : ℝ, 0 < ε →
        (fun k => (u k : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          fun k => ((Set.Icc 1 (u k) ∩ A).ncard : ℝ) := by
  constructor
  · rintro ⟨A, -, hA, h⟩
    exact ⟨A, hA, fun ε hε => (h ε hε).comp_tendsto hu⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A, fun hfin => ?_, hA, fun ε hε => ?_⟩
    · have h1 : Tendsto (fun k => (u k : ℝ) ^ (1 / 2 - 1 / 4 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp (tendsto_natCast_atTop_atTop.comp hu)
      have h2 : (fun k => ((Set.Icc 1 (u k) ∩ A).ncard : ℝ)) =O[atTop] fun _ => (1 : ℝ) :=
        IsBigO.of_bound A.ncard (Eventually.of_forall fun k => by
          rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one]
          exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right hfin)
      exact not_isBoundedUnder_of_tendsto_atTop (tendsto_norm_atTop_atTop.comp h1)
        ((isBigO_one_iff ℝ).1 ((h (1 / 4) (by norm_num)).trans h2))
    · exact isBigO_rpow_of_scales hu hgap (c := fun N => (Set.Icc 1 N ∩ A).ncard)
        (fun m n hmn => Set.ncard_le_ncard
          (Set.inter_subset_inter_left _ (Set.Icc_subset_Icc_right hmn))
          ((Set.finite_Icc 1 n).inter_of_left _)) h hε

/-- It is enough to bound the count of a Sidon set at the points `N = 2 ^ (k ^ 2)`. -/
theorem erdos_39_iff_two_pow_sq :
    (type_of% @_root_.Erdos39.erdos_39) ↔
      ∃ A : Set ℕ, IsSidon A ∧ ∀ ε : ℝ, 0 < ε →
        (fun k : ℕ => ((2 ^ k ^ 2 : ℕ) : ℝ) ^ (1 / 2 - ε)) =O[atTop]
          fun k => ((Set.Icc 1 (2 ^ k ^ 2) ∩ A).ncard : ℝ) := by
  refine erdos_39_iff_scales (u := fun k => 2 ^ k ^ 2) ?_ fun δ hδ => ?_
  · exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_pow_atTop two_ne_zero)
  · obtain ⟨m, hm⟩ := exists_nat_ge (3 / δ)
    refine eventually_atTop.2 ⟨max 1 m, fun k hk => ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
    have hkm : (m : ℝ) ≤ k := by exact_mod_cast (le_max_right _ _).trans hk
    have h3 : 3 ≤ k * δ := (div_le_iff₀ hδ).1 (hm.trans hkm)
    push_cast
    rw [← Real.rpow_natCast 2 ((k + 1) ^ 2), ← Real.rpow_natCast 2 (k ^ 2),
      ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith

end ErdosSwarm.Erdos39
