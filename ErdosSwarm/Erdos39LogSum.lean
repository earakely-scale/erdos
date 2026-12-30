import ErdosSwarm.Erdos30
import Mathlib.Analysis.PSeries
import Mathlib.Order.OrderIsoNat

/-!
# Logarithmically weighted reciprocal square roots of a Sidon set (Erdős #39)

Apply Cauchy condensation to the terms in increasing order of the elements of `A`.
At index `2^k`, the square root of the element is at least `2^k / 2` by the Sidon
counting bound, and its logarithm is at least `k * log 2`. Thus the condensed
series is bounded, apart from the first term, by a constant times the p-series
of exponent `s`.
-/

namespace ErdosSwarm.Erdos39

open Filter Real

/-- The elements at indices 1 through `n` all lie in the positive interval up to `a n`,
even if the first element of the sequence is zero. -/
private lemma index_le_two_sqrt {A : Set ℕ} (hA : IsSidon A) {a : ℕ → ℕ}
    (ha : StrictMono a) (hmem : ∀ i, a i ∈ A) (n : ℕ) : (n : ℝ) ≤ 2 * √(a n : ℝ) := by
  let F := (Finset.Icc 1 n).image a
  have hcard : F.card = n := by
    simp [F, Finset.card_image_of_injective _ ha.injective, Nat.card_Icc]
  have hsidon : IsSidon (F : Set ℕ) := Set.IsSidon.subset hA <| by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i
  have hsub : F ⊆ Finset.Icc 1 (a n) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨hl.trans (ha.id_le i), ha.monotone hu⟩
  have h := Erdos30.card_le_h hsidon hsub
  rw [hcard] at h
  exact (Nat.cast_le.mpr h).trans (Erdos30.h_le_two_sqrt _)

/-- The factor `(log a)^s` suffices for convergence at the exponent `1/2` when `s > 1`. -/
theorem summable_inv_sqrt_mul_log_rpow_of_isSidon {A : Set ℕ} (hA : IsSidon A) {s : ℝ}
    (hs : 1 < s) :
    Summable fun a : A => (√((a : ℕ) : ℝ) * Real.log ((a : ℕ) : ℝ) ^ s)⁻¹ := by
  rcases A.finite_or_infinite with hfin | hinf
  · have := hfin.to_subtype
    exact Summable.of_finite
  have : Infinite A := hinf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  let a (n : ℕ) : ℕ := e n
  have ha : StrictMono a := fun _ _ h => e.strictMono h
  let f (n : ℕ) := (√(a n : ℝ) * log (a n : ℝ) ^ s)⁻¹
  have hs₀ : 0 ≤ s := zero_le_one.trans hs.le
  have hpos (n : ℕ) : 0 ≤ f n := by
    have := log_natCast_nonneg (a n)
    unfold f
    positivity
  have hmono : ∀ᶠ n in atTop, f (n + 1) ≤ f n := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hx : (1 : ℝ) < a n := by exact_mod_cast hn.trans_le (ha.id_le n)
    have hxy : (a n : ℝ) ≤ a (n + 1) := Nat.cast_le.mpr (ha.monotone n.le_succ)
    have hlog := log_pos hx
    apply inv_anti₀ (by positivity)
    exact mul_le_mul (sqrt_le_sqrt hxy)
      (rpow_le_rpow hlog.le (log_le_log (by positivity) hxy) hs₀) (by positivity) (by positivity)
  apply e.toEquiv.summable_iff.mp
  change Summable f
  apply (summable_condensed_iff_of_eventually_nonneg (Eventually.of_forall hpos) hmono).mp
  apply (summable_nat_add_iff 1).mp
  have hsum := (summable_nat_add_iff 1).mpr (summable_nat_rpow_inv.mpr hs)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (hpos _))
    (fun n => ?_) (hsum.mul_left (2 * (log 2 ^ s)⁻¹))
  let k := n + 1
  have hk : 0 < k := n.succ_pos
  have hroot : (2 : ℝ) ^ k ≤ 2 * √(a (2 ^ k) : ℝ) := by
    simpa using index_le_two_sqrt hA ha (fun i => (e i).2) (2 ^ k)
  have hlog : (k : ℝ) * log 2 ≤ log (a (2 ^ k) : ℝ) := by
    rw [← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast (show 2 ^ k ≤ a (2 ^ k) from ha.id_le _)
  have htwo := log_pos (show (1 : ℝ) < 2 by norm_num)
  have hx : 0 < (a (2 ^ k) : ℝ) := by
    exact_mod_cast (pow_pos (by decide : 0 < (2 : ℕ)) k).trans_le (ha.id_le _)
  calc
    (2 : ℝ) ^ k * f (2 ^ k)
        = 2 ^ k * (√(a (2 ^ k) : ℝ))⁻¹ * (log (a (2 ^ k) : ℝ) ^ s)⁻¹ := by
          unfold f
          rw [mul_inv, mul_assoc]
    _ ≤ 2 * (((k : ℝ) * log 2) ^ s)⁻¹ :=
      mul_le_mul ((mul_inv_le_iff₀ (by positivity)).mpr hroot)
        (inv_anti₀ (by positivity) (rpow_le_rpow (by positivity) hlog hs₀))
        (by positivity) (by norm_num)
    _ = 2 * (log 2 ^ s)⁻¹ * ((k : ℝ) ^ s)⁻¹ := by
      rw [Real.mul_rpow (by positivity) htwo.le, mul_comm ((k : ℝ) ^ s), mul_inv, mul_assoc]

end ErdosSwarm.Erdos39
