import ErdosSwarm.Erdos955AliquotRatio
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient

/-!
# Short intervals for the aliquot ratio over a squarefree part of a period

For an odd squarefree modulus `Q`, the ratios `s(d) / d` of distinct divisors
are at least `1 / Q` apart. Fixing a residue modulo a coprime factor `D`
multiplies all the abundancy indices `1 + s(d) / d` by the same factor,
which is at least one. A shorter interval therefore selects at most one gcd
class modulo `Q` for each residue modulo `D`.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)
open scoped ArithmeticFunction.sigma Classical

-- In the integer Q * σ(d) / d each prime p of Q contributes p+1 if p ∣ d,
-- and p otherwise. The largest prime divides the product exactly in the latter case.
private theorem choices_eq_of_prod_eq (P U V : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p)
    (heq : P.prod (U.piecewise (· + 1) id) = P.prod (V.piecewise (· + 1) id)) :
    ∀ p ∈ P, p ∈ U ↔ p ∈ V := by
  induction P using induction_on_max with
  | empty => simp
  | insert p P hmax ih =>
    have hnot : p ∉ P := fun h => (lt_irrefl p) (hmax p h)
    obtain ⟨hp, hodd⟩ := hP p (mem_insert_self p P)
    have hrest (T : Finset ℕ) : ¬p ∣ P.prod (T.piecewise (· + 1) id) := by
      intro hdvd
      obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
      have hlt := hmax q hq
      obtain ⟨hqprime, hqodd⟩ := hP q (mem_insert_of_mem hq)
      have hgap : q + 1 < p := by
        have := Nat.odd_iff.mp hodd
        have := Nat.odd_iff.mp hqodd
        omega
      by_cases h : q ∈ T
      · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos q) hgap (by simpa [piecewise, h] using hdiv)
      · exact Nat.not_dvd_of_pos_of_lt hqprime.pos hlt (by simpa [piecewise, h] using hdiv)
    have hdiv (T : Finset ℕ) : p ∣ (insert p P).prod (T.piecewise (· + 1) id) ↔ p ∉ T := by
      rw [prod_insert hnot, hp.dvd_mul, or_iff_left (hrest T)]
      by_cases h : p ∈ T <;> simp [piecewise, h, hp.not_dvd_one]
    have hmem : p ∈ U ↔ p ∈ V := by
      have h := (hdiv U).symm.trans (heq ▸ hdiv V)
      tauto
    have hfactor : U.piecewise (· + 1) id p = V.piecewise (· + 1) id p := by
      simp [piecewise, hmem]
    rw [prod_insert hnot, prod_insert hnot, hfactor] at heq
    have hpos : 0 < V.piecewise (· + 1) id p := by
      by_cases h : p ∈ V <;> simp [piecewise, h, hp.pos]
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hmem
    · exact ih (fun q h => hP q (mem_insert_of_mem h)) (Nat.mul_left_cancel hpos heq) q hq

private theorem scaled_sigma_eq_prod {d Q : ℕ} (hQ : Squarefree Q) (hd : d ∣ Q) :
    σ 1 d * (Q / d) = Q.primeFactors.prod (d.primeFactors.piecewise (· + 1) id) := by
  have hdsq := hQ.squarefree_of_dvd hd
  have hsub := Nat.primeFactors_mono hd hQ.ne_zero
  have hσ : σ 1 d = ∏ p ∈ d.primeFactors, (p + 1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hdsq.ne_zero]
    apply prod_congr rfl
    intro p hp
    rw [Nat.factorization_eq_one_of_squarefree hdsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
    simp [sum_range_succ, add_comm]
  rw [prod_piecewise, inter_eq_right.mpr hsub, hσ]
  congr 1
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hdsq] using
    (Nat.prod_primeFactors_sdiff_of_squarefree hQ hsub).symm

private theorem aliquotRatio_add_one_eq_sigma_div {n : ℕ} (hn : 0 < n) :
    aliquotRatio n + 1 = (σ 1 n : ℝ) / n := by
  rw [sigma_one_eq_s_add, Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr hn.ne')]
  rfl

/-- Distinct divisors of an odd squarefree modulus have aliquot ratios at
least its reciprocal apart. -/
theorem one_div_le_abs_sub_aliquotRatio_of_dvd {Q d e : ℕ} (hQ : Squarefree Q)
    (hodd : Odd Q) (hd : d ∣ Q) (he : e ∣ Q) (hne : d ≠ e) :
    1 / (Q : ℝ) ≤ |aliquotRatio d - aliquotRatio e| := by
  let w (a : ℕ) := σ 1 a * (Q / a)
  have hwe : w d ≠ w e := by
    intro h
    change σ 1 d * (Q / d) = σ 1 e * (Q / e) at h
    rw [scaled_sigma_eq_prod hQ hd, scaled_sigma_eq_prod hQ he] at h
    have hchoices := choices_eq_of_prod_eq _ _ _ (fun p (hp : p ∈ Q.primeFactors) =>
      ⟨Nat.prime_of_mem_primeFactors hp, hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)⟩) h
    have heq : d.primeFactors = e.primeFactors := by
      ext p
      by_cases hp : p ∈ Q.primeFactors
      · exact hchoices p hp
      · exact ⟨fun h => (hp (Nat.primeFactors_mono hd hQ.ne_zero h)).elim,
          fun h => (hp (Nat.primeFactors_mono he hQ.ne_zero h)).elim⟩
    apply hne
    simpa only [Nat.prod_primeFactors_of_squarefree (hQ.squarefree_of_dvd hd),
      Nat.prod_primeFactors_of_squarefree (hQ.squarefree_of_dvd he)] using
      congrArg (fun T : Finset ℕ => ∏ p ∈ T, p) heq
  have hQpos := Nat.pos_of_ne_zero hQ.ne_zero
  have hscale (a : ℕ) (ha : a ∣ Q) : (aliquotRatio a + 1) * Q = (w a : ℝ) := by
    rw [aliquotRatio_add_one_eq_sigma_div (Nat.pos_of_dvd_of_pos ha hQpos)]
    simp only [w, Nat.cast_mul, Nat.cast_div_charZero ha]
    ring
  have hgap : (1 : ℝ) ≤ |(w d : ℝ) - w e| := by
    rcases lt_or_gt_of_ne hwe with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h.le))]
      linarith only [show (w d : ℝ) + 1 ≤ w e by exact_mod_cast h]
    · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le))]
      linarith only [show (w e : ℝ) + 1 ≤ w d by exact_mod_cast h]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hQpos)).mpr
  calc
    1 ≤ |(w d : ℝ) - w e| := hgap
    _ = |(aliquotRatio d - aliquotRatio e) * Q| := by
      congr 1
      linarith only [hscale d hd, hscale e he]
    _ = _ := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Q : 0 ≤ (Q : ℝ))]

private theorem aliquotRatio_add_one_gcd_mul {D Q : ℕ} (hD : 0 < D) (hQ : 0 < Q)
    (hcop : D.Coprime Q) (n : ℕ) :
    aliquotRatio ((D * Q).gcd n) + 1 =
      (aliquotRatio (D.gcd n) + 1) * (aliquotRatio (Q.gcd n) + 1) := by
  have hc : (D.gcd n).Coprime (Q.gcd n) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)).coprime_dvd_right (Nat.gcd_dvd_left _ _)
  have hgd := Nat.gcd_pos_of_pos_left n hD
  have hgq := Nat.gcd_pos_of_pos_left n hQ
  rw [Nat.gcd_comm (D * Q) n, hcop.gcd_mul n, Nat.gcd_comm n D, Nat.gcd_comm n Q,
    aliquotRatio_add_one_eq_sigma_div (Nat.mul_pos hgd hgq), aliquotRatio_add_one_eq_sigma_div hgd,
    aliquotRatio_add_one_eq_sigma_div hgq,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, Nat.cast_mul, Nat.cast_mul]
  ring

-- Two inputs with the same residue modulo D and different Q-gcds stay separated
-- after multiplying the two abundancy indices by their common D-part.
private theorem gcd_eq_of_aliquotRatio_mem_Icc {D Q n m : ℕ} (hD : 0 < D)
    (hQ : Squarefree Q) (hodd : Odd Q) (hcop : D.Coprime Q) (hmod : n ≡ m [MOD D])
    {u v : ℝ} (hwidth : v - u < 1 / (Q : ℝ))
    (hn : aliquotRatio ((D * Q).gcd n) ∈ Set.Icc u v)
    (hm : aliquotRatio ((D * Q).gcd m) ∈ Set.Icc u v) : Q.gcd n = Q.gcd m := by
  by_contra hne
  have hQpos := Nat.pos_of_ne_zero hQ.ne_zero
  have hgd : D.gcd n = D.gcd m := by simpa only [Nat.gcd_comm D] using hmod.gcd_eq
  let c := aliquotRatio (D.gcd m) + 1
  have hc : 1 ≤ c := le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hn' := aliquotRatio_add_one_gcd_mul hD hQpos hcop n
  rw [hgd] at hn'
  have hdiff : aliquotRatio ((D * Q).gcd n) - aliquotRatio ((D * Q).gcd m) =
      c * (aliquotRatio (Q.gcd n) - aliquotRatio (Q.gcd m)) := by
    dsimp only [c]
    linarith only [hn', aliquotRatio_add_one_gcd_mul hD hQpos hcop m]
  apply (not_le_of_gt hwidth)
  calc
    _ ≤ |aliquotRatio (Q.gcd n) - aliquotRatio (Q.gcd m)| :=
      one_div_le_abs_sub_aliquotRatio_of_dvd hQ hodd
        (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _) hne
    _ ≤ c * |aliquotRatio (Q.gcd n) - aliquotRatio (Q.gcd m)| :=
      le_mul_of_one_le_left (abs_nonneg _) hc
    _ = |aliquotRatio ((D * Q).gcd n) - aliquotRatio ((D * Q).gcd m)| := by
      rw [hdiff, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    _ ≤ v - u := abs_sub_le_iff.mpr ⟨by linarith only [hn.2, hm.1], by linarith only [hm.2, hn.1]⟩

/-- A closed interval of width less than `1 / Q` contains the gcd-ratios
of at most `D * Q.totient` inputs in one period, for odd squarefree `Q`
coprime to `D`. -/
theorem card_gcd_aliquotRatio_mem_Icc_le {D Q : ℕ} (hD : 0 < D) (hQ : Squarefree Q)
    (hodd : Odd Q) (hcop : D.Coprime Q) {u v : ℝ} (hwidth : v - u < 1 / (Q : ℝ)) :
    ((range (D * Q)).filter (fun n => aliquotRatio ((D * Q).gcd n) ∈ Set.Icc u v)).card
      ≤ D * Q.totient := by
  let A := (range (D * Q)).filter (fun n => aliquotRatio ((D * Q).gcd n) ∈ Set.Icc u v)
  change A.card ≤ _
  have hQpos := Nat.pos_of_ne_zero hQ.ne_zero
  rw [mul_comm D, ← card_range D]
  apply card_le_mul_card_image_of_maps_to (f := fun n => n % D)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hD))
  intro a _
  let F := A.filter fun n => n % D = a
  change F.card ≤ Q.totient
  rcases F.eq_empty_or_nonempty with hF | ⟨m, hm⟩
  · simp [hF]
  let d := Q.gcd m
  have hd : d ∣ Q := Nat.gcd_dvd_left _ _
  have hinfo {n : ℕ} (hn : n ∈ F) :
      n < D * Q ∧ aliquotRatio ((D * Q).gcd n) ∈ Set.Icc u v ∧ n % D = a := by
    obtain ⟨hA, hmod⟩ := mem_filter.mp hn
    obtain ⟨hlt, hI⟩ := mem_filter.mp hA
    exact ⟨mem_range.mp hlt, hI, hmod⟩
  calc
    F.card ≤ ((range Q).filter (fun z => Q.gcd z = d)).card := by
      apply card_le_card_of_injOn (fun n => n % Q)
      · intro n hn
        have hmod : n ≡ m [MOD D] := (hinfo hn).2.2.trans (hinfo hm).2.2.symm
        refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hQpos), ?_⟩
        rw [Nat.gcd_comm Q (n % Q), ← Nat.gcd_rec]
        exact gcd_eq_of_aliquotRatio_mem_Icc hD hQ hodd hcop hmod hwidth
          (hinfo hn).2.1 (hinfo hm).2.1
      · intro n hn n' hn' heq
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(hinfo hn).2.2.trans (hinfo hn').2.2.symm, heq⟩) (hinfo hn).1 (hinfo hn').1
    _ = (Q / d).totient := (Nat.totient_div_of_dvd hd).symm
    _ ≤ Q.totient := Nat.le_of_dvd (Nat.totient_pos.mpr hQpos)
      (Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd hd))

end ErdosSwarm.Erdos955
