import FormalConjectures.ErdosProblems.«929»

/-!
# Erdős Problem 929: the trivial bound `S k ≤ k + 1`

Every `n ≡ 1 (mod (k + 1)!)` works: then `n + i ≡ 1 + i`, and `1 + i ∈ [2, k + 1]` has a prime
factor `≤ k + 1`, which divides `(k + 1)!`. The admissible set for `x = k + 1` is periodic modulo
`(k + 1)!`, and a periodic set has natural density `count / period`, positive here since it
contains `1`.
-/

open Filter Topology _root_.Erdos929

namespace ErdosSwarm.Erdos929

/-- A predicate on `ℕ` with period `M > 0` has natural density `Nat.count p M / M`. -/
lemma hasDensity_of_periodic {p : ℕ → Prop} [DecidablePred p] {M : ℕ} (hM : 0 < M)
    (hp : Function.Periodic p M) :
    {n : ℕ | p n}.HasDensity ((Nat.count p M : ℝ) / M) := by
  have hcount : ∀ q r, Nat.count p (q * M + r) = q * Nat.count p M + Nat.count p r := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro r
      have h : (q + 1) * M + r = M + (q * M + r) := by ring
      have hshift : ∀ k, p (M + k) ↔ p k := fun k => by rw [add_comm]; exact Iff.of_eq (hp k)
      rw [h, Nat.count_add]
      simp only [hshift]
      rw [ih]; ring
  have hncard : ∀ b : ℕ, ({n : ℕ | p n} ∩ Set.univ ∩ Set.Iio b).ncard = Nat.count p b := by
    intro b
    rw [Nat.count_eq_card_filter_range, ← Set.ncard_coe_finset]
    congr 1; ext x; simp [and_comm]
  have hb : ∀ b : ℕ, (Set.univ ∩ Set.Iio b).ncard = b := by
    intro b; simp
  unfold Set.HasDensity Set.partialDensity
  simp only [hncard, hb]
  set c := Nat.count p M
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcM : c ≤ M := Nat.count_le p
  have key : ∀ b : ℕ, |(Nat.count p b : ℝ) - b * c / M| ≤ M := by
    intro b
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < M ∧ b = q * M + r :=
      ⟨b / M, b % M, Nat.mod_lt _ hM, (Nat.div_add_mod' b M).symm⟩
    rw [hcount]
    have h1 : (Nat.count p r : ℝ) ≤ r := by exact_mod_cast Nat.count_le p
    have hr' : (r : ℝ) < M := by exact_mod_cast hr
    have heq : ((q : ℝ) * M + r) * c / M = q * c + r * c / M := by field_simp
    have h3 : (r : ℝ) * c / M ≤ r := by
      rw [div_le_iff₀ hMr]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcM) (by positivity)
    have h4 : 0 ≤ (r : ℝ) * c / M := by positivity
    have h5 : (0 : ℝ) ≤ Nat.count p r := by positivity
    push_cast
    rw [heq, abs_le]
    constructor <;> linarith
  have hlim : Tendsto (fun b : ℕ => ((Nat.count p b : ℝ) - b * c / M) / b) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun b : ℕ => (M : ℝ) / b) (fun b => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key b) (Nat.cast_nonneg _)
  have hlim' := hlim.const_add ((c : ℝ) / M)
  rw [add_zero] at hlim'
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  have : (b : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma allHaveSmallPrimeFactor_one (k : ℕ) : AllHaveSmallPrimeFactor (k + 1) k 1 := by
  intro i hi
  simp only [Finset.mem_Icc] at hi
  exact ⟨(1 + i).minFac, Nat.minFac_prime (by omega),
    (Nat.minFac_le (by omega)).trans (by omega), Nat.minFac_dvd _⟩

lemma periodic (k : ℕ) :
    Function.Periodic (AllHaveSmallPrimeFactor (k + 1) k) (k + 1).factorial := by
  intro n
  apply propext
  unfold AllHaveSmallPrimeFactor
  refine forall₂_congr fun i _ => exists_congr fun p =>
    and_congr_right fun hp => and_congr_right fun hpk => ?_
  have h : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hpk
  rw [show n + (k + 1).factorial + i = (n + i) + (k + 1).factorial by ring]
  exact Nat.dvd_add_left h

theorem trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  classical
  apply S_le
  have hM : 0 < 2 * (k + 1).factorial := by positivity
  refine ⟨_, ?_, hasDensity_of_periodic hM ((periodic k).nat_mul 2)⟩
  have h1 : 1 < 2 * (k + 1).factorial := by
    have := Nat.factorial_pos (k + 1); omega
  have : 0 < Nat.count (AllHaveSmallPrimeFactor (k + 1) k) (2 * (k + 1).factorial) :=
by
    rw [Nat.count_eq_card_filter_range]
    exact Finset.card_pos.mpr
      ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, allHaveSmallPrimeFactor_one k⟩⟩
  positivity

end ErdosSwarm.Erdos929
