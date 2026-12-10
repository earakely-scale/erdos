import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# Deletion probabilities for the 93/100 row of Erdős #530

The briefs H1, T2 and T3 of `PLAN.md`, with the statements of `Plan.lean`. The leaf
estimate applies the graph tail from `Erdos530Gap78` at the rational tilt `1 + 1/1015`
(T2, T3). For a host of size `⌊N/q⌋`, the binomial survivor count takes its most likely
value at `N` (H1). The proofs follow Gap94's `Probability.lean` with this row's `δ`, `κ`,
`η` and final record fraction `f_l`. The proof is in
`experiments/erdos530/upper-slope2/NOTES.md`, §6.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset MeasureTheory ErdosSwarm.Erdos530Gap

noncomputable section

open private log_cubic_bounds from ErdosSwarm.Erdos530Gap78.Parameters in
/-- T2. The tilt exponent exceeds the rate, using Gap78's logarithm enclosures. -/
theorem tilt_rate :
    rate ≤ (kappa - finalFrac) * Real.log tilt - (1 + eta) * Real.log (1 + q * (tilt - 1)) := by
  have ht : 984736661 / 10 ^ 12 ≤ Real.log tilt :=
    le_trans (by norm_num [tilt]) (log_cubic_bounds (z := tilt) (by norm_num [tilt])
      (by norm_num [tilt])).1
  have hA : Real.log (1 + q * (tilt - 1)) ≤ 851475561 / 10 ^ 12 :=
    (log_cubic_bounds (z := 1 + q * (tilt - 1)) (by norm_num [q, delta, tilt])
      (by norm_num [q, delta, tilt])).2.trans (by norm_num [q, delta, tilt])
  have hpos : 0 ≤ kappa - finalFrac := by
    norm_num [kappa, q, delta, gamma, finalFrac, capA, lastLevel]
  calc rate ≤ (kappa - finalFrac) * (984736661 / 10 ^ 12) -
          (1 + eta) * (851475561 / 10 ^ 12) := by
        norm_num [rate, kappa, q, delta, gamma, eta, finalFrac, capA, lastLevel]
       _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left ht hpos)
         (mul_le_mul_of_nonneg_left hA (by norm_num [eta]))

/-- T3. The accepted graph tail at the rational tilt. -/
theorem leaf_tail (_h : Erdos530Gap78.IndepTail) (_ht : type_of% @tilt_rate) :
    LeafTail := by
  classical
  intro M hm U hU G a hwidth
  let t := (kappa - finalFrac) * m M
  let A := 1 - q + q * tilt
  let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
  have hA : 0 < A := by norm_num [A, q, delta, tilt]
  have hB : 0 < B := by norm_num [B, q, delta, tilt]
  have hy : 1 < tilt := by norm_num [tilt]
  have hy₀ := zero_lt_one.trans hy
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg (by norm_num [A, q, delta, tilt])
  have hlogRatio : Real.log (B / A) ≤ (delta : ℝ) * Real.log A := calc
    Real.log (B / A) ≤ B / A - 1 := Real.log_le_sub_one_of_pos (div_pos hB hA)
    _ = (delta : ℝ) * (1 - A⁻¹) := by norm_num [A, B, q, delta, tilt]
    _ ≤ (delta : ℝ) * Real.log A :=
      mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hA) delta.2.1
  have hdiff : 0 ≤ (U.card : ℝ) - a := by
    obtain ⟨J, hJU, _, hcard⟩ := Erdos530Gap78.exists_indep_card_eq G U
    exact sub_nonneg.mpr (Nat.cast_le.mpr (hcard ▸ card_le_card hJU))
  apply (_h hU G delta (by norm_num [delta]) (by norm_num [delta]) hy t).trans
  change tilt ^ (-t) * (A ^ 2 / B) ^ (G.induce (U : Set ℕ)).indepNum *
    (B / A) ^ U.card ≤ Real.exp (-rate * m M)
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have hsplit : Real.log (A ^ 2 / B) = Real.log A - Real.log (B / A) := by
    rw [Real.log_div (pow_pos hA 2).ne' hB.ne', Real.log_pow, Real.log_div hB.ne' hA.ne']
    push_cast
    ring
  calc
    _ = -t * Real.log tilt + a * Real.log A + ((U.card : ℝ) - a) * Real.log (B / A) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow hy₀, Real.log_pow, Real.log_pow, hsplit]
      dsimp only [a]
      ring
    _ ≤ -t * Real.log tilt + (a + (delta : ℝ) * ((U.card : ℝ) - a)) * Real.log A := by
      linarith only [mul_le_mul_of_nonneg_left hlogRatio hdiff]
    _ ≤ -t * Real.log tilt + ((1 + eta) * m M) * Real.log A := by gcongr
    _ ≤ -rate * m M := by
      have hrate := mul_le_mul_of_nonneg_right _ht (Real.sqrt_nonneg M)
      have hAeq : 1 + q * (tilt - 1) = A := by dsimp [A]; ring
      rw [hAeq] at hrate
      dsimp only [t]
      linarith only [hrate]

/-- Probability of retaining exactly `k` of the `M` points. -/
private def binomialMass (M k : ℕ) : ℝ :=
  q ^ k * (delta : ℝ) ^ (M - k) * M.choose k

private theorem survivor_card_mass (M k : ℕ) :
    (deletionLaw (host M) delta).real {ω | (survivors M ω).card = k} = binomialMass M k := by
  classical
  let family := (host M).powersetCard k
  let μ := deletionLaw (host M) delta
  have hpre : (survivors M) ⁻¹' (family : Set (Finset ℕ)) = {ω | (survivors M ω).card = k} := by
    ext ω
    change survivors M ω ∈ (host M).powersetCard k ↔ (survivors M ω).card = k
    exact mem_powersetCard.trans (and_iff_right sdiff_subset)
  have hcard : (host M).card = M := by simp [host, Nat.card_Icc]
  calc
    _ = μ.real ((survivors M) ⁻¹' (family : Set (Finset ℕ))) := by rw [hpre]
    _ = ∑ S ∈ family, μ.real ((survivors M) ⁻¹' {S}) :=
      (sum_measureReal_preimage_singleton family (fun _ _ => (Set.toFinite _).measurableSet)).symm
    _ = ∑ _S ∈ family, q ^ k * (delta : ℝ) ^ (M - k) := by
      apply sum_congr rfl
      intro S hS
      obtain ⟨hsub, hSk⟩ := mem_powersetCard.mp hS
      simpa only [μ, survivors, Set.preimage, Set.mem_singleton_iff, q, hSk, hcard] using
        Erdos530Gap78.prob_retained_eq (Subset.rfl : host M ⊆ host M) hsub delta
    _ = binomialMass M k := by
      simp [binomialMass, family, hcard, nsmul_eq_mul, mul_comm]

/-- The sign change of consecutive binomial masses occurs at `(M+1)q`. -/
private theorem binomialMass_step {M k : ℕ} (hk : k < M) :
    (binomialMass M (k + 1) - binomialMass M k) * ((k : ℝ) + 1) =
      q ^ k * (delta : ℝ) ^ (M - (k + 1)) * M.choose k * (((M : ℝ) + 1) * q - (k + 1)) := by
  have hchoose : (M.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = M.choose k * ((M : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq M k
  have hrem : M - k = M - (k + 1) + 1 := by omega
  unfold binomialMass
  rw [hrem, pow_succ (delta : ℝ), pow_succ q]
  calc
    _ = q ^ k * (delta : ℝ) ^ (M - (k + 1)) *
        (q * (M.choose (k + 1) * ((k : ℝ) + 1)) -
          (delta : ℝ) * M.choose k * (k + 1)) := by ring
    _ = _ := by rw [hchoose]; unfold q; ring

/-- H1. Gap94's `exact_size_mass` with this `δ`; its proof only uses `0 < q < 1`.
For `M = ⌊N/q⌋`, the mode of the survivor count is `N` and its mass is at least the
average of the `M+1` possible masses. -/
theorem exact_size_mass (N : ℕ) :
    let M := host93 N
    1 / ((M : ℝ) + 1) ≤ (deletionLaw (host M) delta).real {ω | (survivors M ω).card = N} := by
  intro M
  have hq : 0 < q := by norm_num [q, delta]
  have hq₁ : q < 1 := by norm_num [q, delta]
  have hd : 0 ≤ (delta : ℝ) := delta.2.1
  have hNM : N ≤ M := Nat.le_floor <| (le_div_iff₀ hq).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg N) hq₁.le)
  have hlo : (N : ℝ) < ((M : ℝ) + 1) * q :=
    (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
  have hhi : ((M : ℝ) + 1) * q < (N : ℝ) + 1 := by
    have hfloor : (M : ℝ) * q ≤ N := (le_div_iff₀ hq).mp (Nat.floor_le (by positivity))
    linarith only [hfloor, hq₁]
  have hup : MonotoneOn (binomialMass M) (Set.Iic N) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro k _ _ hk
    change k + 1 ≤ N at hk
    change binomialMass M k ≤ binomialMass M (k + 1)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left (b := (k : ℝ) + 1) _ (by positivity)
    rw [binomialMass_step (lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans hNM))]
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (hk'.trans hlo.le))
  have hdown : AntitoneOn (binomialMass M) (Set.Icc N M) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro k _ hk hk'
    change binomialMass M (k + 1) ≤ binomialMass M k
    apply sub_nonpos.mp
    apply nonpos_of_mul_nonpos_left (b := (k : ℝ) + 1) _ (by positivity)
    rw [binomialMass_step (show k < M from hk'.2)]
    have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (by linarith))
  have hsum : (∑ k ∈ range (M + 1), binomialMass M k) = 1 := by
    simp only [binomialMass, ← add_pow, q, sub_add_cancel, one_pow]
  rw [survivor_card_mass, div_le_iff₀ (by positivity)]
  calc
    (1 : ℝ) = ∑ k ∈ range (M + 1), binomialMass M k := hsum.symm
    _ ≤ ∑ _k ∈ range (M + 1), binomialMass M N := by
      apply sum_le_sum
      intro k hk
      have hkM : k ≤ M := Nat.le_of_lt_succ (mem_range.mp hk)
      rcases le_total k N with h | h
      · exact hup h (le_refl N) h
      · exact hdown ⟨le_refl N, hNM⟩ ⟨h, hkM⟩ h
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

end

end ErdosSwarm.Erdos530Gap93
