import ErdosSwarm.Erdos69AffineModel
import ErdosSwarm.Erdos69Comparison
import ErdosSwarm.Erdos69LargePrimes

/-!
# Quantitative bound on an affine prime-factor phase average

The error from omitted primes and the finite CRT error are separated from
the contraction of the independent model.
-/

namespace ErdosSwarm.Erdos69

open Finset
open scoped ArithmeticFunction.omega

private theorem count_affine_primeFactors_split {n b Q t Y : ℕ} (hb : 0 < b)
    (hn : n = b + Q * t) :
    (ω n : ℝ) =
      ((b.primeFactors.filter fun p ↦ p ∣ Q).card : ℝ) +
      (∑ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ Q), if p ∣ n then 1 else 0) +
      (largePrimeCount Y Q n : ℝ) := by
  classical
  have hn0 : n ≠ 0 := by rw [hn]; omega
  have hb0 : b ≠ 0 := hb.ne'
  have hfix : n.primeFactors.filter (fun p ↦ p ∣ Q) =
      b.primeFactors.filter (fun p ↦ p ∣ Q) := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hn0, Nat.mem_primeFactors_of_ne_zero hb0]
    constructor
    · rintro ⟨⟨hp, hpn⟩, hpQ⟩
      have hpn' : p ∣ b + Q * t := by simpa only [hn] using hpn
      exact ⟨⟨hp, (Nat.dvd_add_left (dvd_mul_of_dvd_left hpQ t)).mp hpn'⟩, hpQ⟩
    · rintro ⟨⟨hp, hpb⟩, hpQ⟩
      refine ⟨⟨hp, ?_⟩, hpQ⟩
      rw [hn]
      exact dvd_add hpb (dvd_mul_of_dvd_left hpQ t)
  have hsmall : (n.primeFactors.filter fun p ↦ p ≤ Y ∧ ¬ p ∣ Q).card =
      ∑ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ Q), if p ∣ n then (1 : ℕ) else 0 := by
    rw [← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext p
    simp only [mem_filter, Nat.mem_primeFactors_of_ne_zero hn0, Nat.mem_primesLE]
    tauto
  have hpart := card_filter_add_card_filter_not (s := n.primeFactors) (p := fun p ↦ p ∣ Q)
  have hrest := card_filter_add_card_filter_not
    (s := n.primeFactors.filter (fun p ↦ ¬ p ∣ Q)) (p := fun p ↦ p ≤ Y)
  have hsmall' : (n.primeFactors.filter (fun p ↦ ¬ p ∣ Q)).filter (fun p ↦ p ≤ Y) =
      n.primeFactors.filter (fun p ↦ p ≤ Y ∧ ¬ p ∣ Q) := by simp [filter_filter, and_comm]
  have hlarge' : ((n.primeFactors.filter (fun p ↦ ¬ p ∣ Q)).filter (fun p ↦ ¬ p ≤ Y)).card =
      largePrimeCount Y Q n := by simp [filter_filter, largePrimeCount, and_comm]
  rw [hfix] at hpart
  rw [hsmall', hlarge', hsmall] at hrest
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]
  exact_mod_cast (show n.primeFactors.card =
    (b.primeFactors.filter fun p ↦ p ∣ Q).card +
      (∑ p ∈ (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ Q), if p ∣ n then (1 : ℕ) else 0) +
      largePrimeCount Y Q n by omega)

/-- Bound the full affine phase average using the reciprocal masses at three scales. -/
theorem norm_affine_primeFactor_average_le {ι : Type*} (s : Finset ι) (v : ι → ℕ)
    (w : ι → ℝ) {x Q M Y Z r : ℕ} (hx : 0 < x) (hM : 0 < M)
    (hcap : ∀ i ∈ s, ∀ t < M, x + v i + Q * t ≤ M ^ 2)
    (hQ0 : 0 < Q) (hQ : Q ≤ Z) (hZ : 1 ≤ Z) (hv : ∀ i ∈ s, v i + 1 ≤ Z)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hmin : ∀ i ∈ s, i ≠ i₀ → v i₀ < v i)
    (hw : 0 ≤ w i₀) (hw' : w i₀ ≤ 1 / 2)
    {W : ℝ} (hW : (∑ i ∈ s, |w i|) ≤ W) :
    let L := 2 * Real.pi * W
    let A := ∑ p ∈ Nat.primesLE Y, (p : ℝ)⁻¹
    let B := ∑ p ∈ (Ioc Z Y).filter Nat.Prime, (p : ℝ)⁻¹
    let C := ∑ p ∈ (Ioc Y M).filter Nat.Prime, (p : ℝ)⁻¹
    ‖(∑ t ∈ range M, binaryPhase
        (∑ i ∈ s, w i * (ω (x + v i + Q * t) : ℝ))) / (M : ℂ)‖ ≤
      Real.exp (-(4 * (w i₀) ^ 2 * B)) +
      2 * (Real.exp (2 * L * A) / (2 : ℝ) ^ r) +
      (1 + Y * L) ^ r * Real.exp 1 / M + L * (C + 3) := by
  classical
  dsimp only
  let L := 2 * Real.pi * W
  let A := ∑ p ∈ Nat.primesLE Y, (p : ℝ)⁻¹
  let B := ∑ p ∈ (Ioc Z Y).filter Nat.Prime, (p : ℝ)⁻¹
  let C := ∑ p ∈ (Ioc Y M).filter Nat.Prime, (p : ℝ)⁻¹
  let S := (Nat.primesLE Y).filter (fun p ↦ ¬ p ∣ Q)
  let p (k : ℕ) := max k 1
  have hp (k : ℕ) : 0 < p k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hprime (k : ℕ) (hk : k ∈ S) : k.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hk).1).2
  have hpk (k : ℕ) (hk : k ∈ S) : p k = k := max_eq_left (hprime k hk).one_lt.le
  have hcop (k : ℕ) (hk : k ∈ S) : (p k).Coprime Q := by
    rw [hpk k hk]
    exact (hprime k hk).coprime_iff_not_dvd.mpr (mem_filter.mp hk).2
  let z (k : ℕ) (u : Fin (p k)) := affineLocalPhase s v w x Q (p k) u.val
  let l (k : ℕ) := ∑ u, ‖z k u - 1‖
  let avg (f : ℕ → ℂ) := (∑ t ∈ range M, f t) / (M : ℂ)
  let e (t : ℕ) := ∏ k ∈ S, z k (residueFin t (p k) (hp k))
  let orig (t : ℕ) := binaryPhase (∑ i ∈ s, w i * (ω (x + v i + Q * t) : ℝ))
  have hrM : 0 < (M : ℝ) := by exact_mod_cast hM
  have hW0 : 0 ≤ W := (sum_nonneg fun _ _ ↦ abs_nonneg _).trans hW
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hl (k : ℕ) (hk : k ∈ S) : l k ≤ L :=
    (sum_norm_affineLocalPhase_sub_one_le s v w x (hp k) (hcop k hk)).trans
      (mul_le_mul_of_nonneg_left hW (by positivity))
  have hpair : (S : Set ℕ).Pairwise fun i j ↦ (p i).Coprime (p j) := by
    intro i hi j hj hij
    rw [hpk i hi, hpk j hj]
    exact (hprime i hi).coprime_iff_not_dvd.mpr
      (fun h ↦ hij ((Nat.prime_dvd_prime_iff_eq (hprime i hi) (hprime j hj)).mp h))
  have hD : (1 : ℝ) ≤ 1 + (Y : ℝ) * L := by
    linarith [mul_nonneg (Nat.cast_nonneg Y) hL0]
  have hcrt := norm_residue_product_sub_independent_le S p hp hpair z
    (fun _ _ _ ↦ (norm_binaryPhase _).le) hM r hD
  have hmass : (∑ k ∈ S, l k / (p k : ℝ)) ≤ L * A := calc
    _ ≤ ∑ k ∈ S, L / (p k : ℝ) := sum_le_sum fun k hk ↦
      div_le_div_of_nonneg_right (hl k hk) (Nat.cast_nonneg _)
    _ = L * ∑ k ∈ S, (k : ℝ)⁻¹ := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk ↦ by rw [hpk k hk, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)) hL0
  have hcard : (S.card : ℝ) ≤ Y := by
    exact_mod_cast (card_le_card (show S ⊆ Icc 1 Y by
      intro k hk
      exact mem_Icc.mpr ⟨(hprime k hk).one_lt.le, (Nat.mem_primesLE.mp (mem_filter.mp hk).1).1⟩)).trans
      (by simp)
  have hlau : (∑ k ∈ S, l k) ≤ Y * L := calc
    _ ≤ ∑ _k ∈ S, L := sum_le_sum hl
    _ = (S.card : ℝ) * L := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hL0
  have hexp : (∑ k ∈ S, l k) / (1 + Y * L) ≤ 1 := by
    apply (div_le_one (show 0 < 1 + (Y : ℝ) * L by positivity)).mpr
    linarith
  have hcrt' : ‖avg e - (∏ k ∈ S, localAverage (z k))‖ ≤
      2 * (Real.exp (2 * L * A) / (2 : ℝ) ^ r) +
      (1 + Y * L) ^ r * Real.exp 1 / M := by
    apply hcrt.trans
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
    · apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 2 * (L * A) := mul_le_mul_of_nonneg_left hmass (by norm_num)
        _ = _ := by ring
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)) hrM.le
  let G := (Ioc Z Y).filter Nat.Prime
  have hGS : G ⊆ S := by
    intro k hk
    obtain ⟨hky, hkp⟩ := mem_filter.mp hk
    have hkz := (mem_Ioc.mp hky).1
    apply mem_filter.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hky).2, hkp⟩, ?_⟩
    intro hdiv
    exact (not_le_of_gt hkz) ((Nat.le_of_dvd hQ0 hdiv).trans hQ)
  let d (k : ℕ) := if k ∈ G then 4 * (w i₀) ^ 2 / (k : ℝ) else 0
  have hmodel : ‖∏ k ∈ S, localAverage (z k)‖ ≤ Real.exp (-(4 * (w i₀) ^ 2 * B)) := by
    have h := norm_prod_le_exp_neg_of_local_defect S (fun k ↦ localAverage (z k)) d (by
      intro k hk
      by_cases hg : k ∈ G
      · have hz := (mem_Ioc.mp (mem_filter.mp hg).1).1
        have hpk' : 1 < p k := by rw [hpk k hk]; omega
        have hv' (i : ι) (hi : i ∈ s) : v i + 1 < p k := by rw [hpk k hk]; exact (hv i hi).trans_lt hz
        have hkbound : ‖localAverage (z k)‖ ≤ 1 - 4 * (w i₀) ^ 2 / (p k : ℝ) :=
          norm_affineLocalAverage_le s v w x hpk' (hcop k hk) i₀ hi₀ hv' hmin hw hw'
        simpa only [d, if_pos hg, hpk k hk] using hkbound
      · dsimp only [d]
        rw [if_neg hg, sub_zero]
        exact norm_localAverage_le _ (fun _ ↦ (norm_binaryPhase _).le))
    have hd : (∑ k ∈ S, d k) = 4 * (w i₀) ^ 2 * B := by
      simp only [d, ← sum_filter, B, G, mul_sum, div_eq_mul_inv]
      rw [filter_mem_eq_inter, inter_eq_right.mpr hGS]
    rwa [hd] at h
  let fixed := binaryPhase (∑ i ∈ s, w i * (((x + v i).primeFactors.filter fun k ↦ k ∣ Q).card : ℝ))
  have he (t : ℕ) : e t =
      binaryPhase (∑ i ∈ s, w i * ∑ k ∈ S, if k ∣ x + v i + Q * t then 1 else 0) := by
    have hsum : (∑ i ∈ s, w i * ∑ k ∈ S, if k ∣ x + v i + Q * t then (1 : ℝ) else 0) =
        ∑ k ∈ S, ∑ i ∈ s, if k ∣ x + v i + Q * t then w i else 0 := by
      simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
    rw [hsum, binaryPhase_sum]
    apply prod_congr rfl
    intro k hk
    have hmod := affineLocalPhase_mod s v w x Q (p k) t
    dsimp [z, residueFin]
    rw [hmod, hpk k hk, affineLocalPhase]
  have hdiff (t : ℕ) : ‖orig t - fixed * e t‖ ≤
      (2 * Real.pi) * ∑ i ∈ s, |w i| * (largePrimeCount Y Q (x + v i + Q * t) : ℝ) := by
    dsimp only [orig]
    rw [he]
    dsimp only [fixed]
    rw [← binaryPhase_add]
    apply (norm_binaryPhase_sub_le _ _).trans
    have hsplit (i : ι) := count_affine_primeFactors_split (Y := Y)
      (show 0 < x + v i by omega) (rfl : x + v i + Q * t = _)
    simp_rw [hsplit, mul_add, sum_add_distrib]
    rw [add_sub_cancel_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro i _
    rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (largePrimeCount Y Q (x + v i + Q * t) : ℝ) by positivity)]
  have herror : ‖avg orig - fixed * avg e‖ ≤ L * (C + 3) := by
    simp only [avg]
    rw [← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib, norm_div, Complex.norm_natCast]
    apply (div_le_iff₀ hrM).mpr
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ t ∈ range M, (2 * Real.pi) * ∑ i ∈ s, |w i| *
          (largePrimeCount Y Q (x + v i + Q * t) : ℝ) := sum_le_sum fun t _ ↦ hdiff t
      _ = (2 * Real.pi) * ∑ i ∈ s, |w i| *
          ∑ t ∈ range M, (largePrimeCount Y Q (x + v i + Q * t) : ℝ) := by
        rw [← mul_sum, sum_comm (s := range M) (t := s)]
        congr 1
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
      _ ≤ (2 * Real.pi) * ∑ i ∈ s, |w i| * ((C + 3) * M) := by
        gcongr with i hi
        exact (div_le_iff₀ hrM).mp
          (sum_largePrimeCount_le (show 0 < x + v i by omega) hM (hcap i hi))
      _ ≤ _ := by
        rw [← sum_mul]
        have hc0 : 0 ≤ C + 3 := by dsimp [C]; positivity
        unfold L
        nlinarith only [mul_le_mul_of_nonneg_right hW (show 0 ≤ (2 * Real.pi) * ((C + 3) * M) by positivity)]
  have hA := norm_le_norm_add_norm_sub (fixed * avg e) (avg orig)
  rw [norm_mul, show ‖fixed‖ = 1 from norm_binaryPhase _, one_mul] at hA
  have hB := norm_le_norm_add_norm_sub (∏ k ∈ S, localAverage (z k)) (avg e)
  rw [norm_sub_rev (fixed * avg e) (avg orig)] at hA
  rw [norm_sub_rev (∏ k ∈ S, localAverage (z k)) (avg e)] at hB
  change ‖avg orig‖ ≤ Real.exp (-(4 * (w i₀) ^ 2 * B)) +
    2 * (Real.exp (2 * L * A) / (2 : ℝ) ^ r) +
    (1 + Y * L) ^ r * Real.exp 1 / M + L * (C + 3)
  linarith only [hA, hB, hmodel, herror, hcrt']

end ErdosSwarm.Erdos69
