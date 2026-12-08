import ErdosSwarm.Erdos28FourfoldDensity
import ErdosSwarm.Erdos28HighRepDensity

/-!
# Fourfold sums in one summand of a dense mixed sumset

Every element of `A + B` below `N` is the sum of elements of `A` and `B` below
`N`. If the mixed sumset has positive lower density and the prefix count of
`B` is at most a constant times `√N`, this forces a lower bound of the same
order for the prefix count of `A`. The four-adic collision bound then gives
linear growth of the fourfold square mass of `A`. A uniform bound on the
ordered representation counts of `B` supplies the required prefix bound.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter
open scoped Pointwise

/-- If the mixed sumset has lower density above `d` and the squared prefixes
of `B` are eventually at most `K N`, those of `A` are eventually at least `d² N / K`. -/
theorem eventually_mul_le_prefixCount_sq_of_add (A B : Set ℕ) {d K : ℝ}
    (hd : 0 ≤ d) (hdens : d < (A + B).lowerDensity) (hK : 0 < K)
    (hB : ∀ᶠ N : ℕ in atTop, (prefixCount B N : ℝ) ^ 2 ≤ K * N) :
    ∀ᶠ N : ℕ in atTop, d ^ 2 / K * N ≤ (prefixCount A N : ℝ) ^ 2 := by
  filter_upwards [eventually_mul_le_prefixCount_of_lt_lowerDensity (A + B) hdens,
    hB, eventually_gt_atTop 0] with N hsum hthin hN
  have hpairs : d * N ≤ (prefixCount A N : ℝ) * prefixCount B N :=
    hsum.trans (by exact_mod_cast prefixCount_add_le_mul A B N)
  have hsq := pow_le_pow_left₀ (mul_nonneg hd (Nat.cast_nonneg N)) hpairs 2
  rw [mul_pow, mul_pow] at hsq
  have hprod := hsq.trans (mul_le_mul_of_nonneg_left hthin (sq_nonneg _))
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hK).mpr
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN)
  linarith only [hprod]

/-- If the representation cap on `B` is positive, any scale satisfying
`(m+1)d²/(2M) > 10` gives the explicit square-mass coefficient `1/(4·4^m)` for `A`. -/
theorem eventually_le_fourfoldSquareMass_of_add_of_sumRep_le (A B : Set ℕ) {d : ℝ}
    (hd : 0 ≤ d) (hdens : d < (A + B).lowerDensity) {M : ℕ} (hM : 0 < M)
    (hcap : ∀ s, sumRep B s ≤ M) (m : ℕ)
    (hm : 10 < ((m : ℝ) + 1) * (d ^ 2 / (2 * M))) :
    ∀ᶠ X : ℕ in atTop, (X : ℝ) / (4 * 4 ^ m) ≤ (fourfoldSquareMass A X : ℝ) := by
  apply eventually_le_fourfoldSquareMass_of_prefixCount_sq A _ m hm
  apply eventually_mul_le_prefixCount_sq_of_add A B hd hdens (mul_pos (by norm_num) (Nat.cast_pos.mpr hM))
  refine Eventually.of_forall fun N => ?_
  have h := prefixCount_sq_le_of_sumRep_le B M N (fun s _ => hcap s)
  exact_mod_cast (show (prefixCount B N) ^ 2 ≤ 2 * M * N by
    simpa only [Nat.mul_right_comm] using h)

/-- Positive lower density of `A + B` and a cap on representations within `B`
force linear fourfold square mass within `A` at every sufficiently large cutoff. -/
theorem exists_pos_eventually_le_fourfoldSquareMass_of_add (A B : Set ℕ) {M : ℕ}
    (hdens : 0 < (A + B).lowerDensity) (hcap : ∀ s, sumRep B s ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ (fourfoldSquareMass A X : ℝ) := by
  obtain ⟨d, hd, hdens'⟩ := exists_between hdens
  let α := d ^ 2 / (2 * ((M + 1 : ℕ) : ℝ))
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (10 / α)
  have hscale : 10 < ((m : ℝ) + 1) * α := by linarith only [(div_lt_iff₀ hα).mp hm, hα]
  refine ⟨(4 * 4 ^ m : ℝ)⁻¹, by positivity, ?_⟩
  simpa only [div_eq_inv_mul] using
    eventually_le_fourfoldSquareMass_of_add_of_sumRep_le A B hd.le hdens' (Nat.succ_pos M)
      (fun s => (hcap s).trans (Nat.le_succ M)) m hscale

end ErdosSwarm.Erdos28
