import ErdosSwarm.Erdos955AliquotRatioIntervals
import ErdosSwarm.Erdos955PrimeDivisorSieve

/-!
# Upper density of short intervals for the aliquot ratio

For a finite set of odd primes with product `Q`, remove the primes that
divide an input exactly once. The remaining cofactor survives the
exponent-one sieve. For any fixed positive cofactor the possible aliquot
ratios are at least `1 / Q` apart. Thus an interval of smaller width
contains at most one input per cofactor, at every cutoff.
-/

namespace ErdosSwarm.Erdos955

open Finset Filter
open scoped Topology

/-- Divide out each member of the sieving set that divides the input exactly once. -/
def exponentOneCofactor (S : Finset ℕ) (n : ℕ) : ℕ :=
  n / ∏ p ∈ S.filter (fun p => p ∣ n ∧ ¬p ^ 2 ∣ n), p

private theorem exponentOneCofactor_spec (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    ∃ d, d ∣ (∏ p ∈ S, p) ∧ d * exponentOneCofactor S n = n ∧
      d.Coprime (exponentOneCofactor S n) ∧
        ∀ p ∈ S, p ∣ exponentOneCofactor S n → p ^ 2 ∣ exponentOneCofactor S n := by
  let T := S.filter fun p => p ∣ n ∧ ¬p ^ 2 ∣ n
  let d := ∏ p ∈ T, p
  let m := exponentOneCofactor S n
  have hT : T ⊆ S := filter_subset _ _
  have hd : d ∣ n := by
    apply prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS p (hT hp)) (hS q (hT hq))).mpr hpq)
    · exact fun p hp => (mem_filter.mp hp).2.1
  have hdm : d * m = n := Nat.mul_div_cancel' hd
  have hcop : d.Coprime m := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (hS p (hT hp)).coprime_iff_not_dvd.mpr
    intro hpm
    apply (mem_filter.mp hp).2.2
    rw [← hdm, pow_two]
    exact Nat.mul_dvd_mul (dvd_prod_of_mem id hp) hpm
  refine ⟨d, prod_dvd_prod_of_subset T S id hT, hdm, hcop, ?_⟩
  intro p hp hpm
  have hpd : p.Coprime d := hcop.symm.coprime_dvd_left hpm
  apply (hpd.pow_left 2).dvd_of_dvd_mul_left
  rw [hdm]
  by_contra hsq
  have hpn : p ∣ n := hdm ▸ dvd_mul_of_dvd_right hpm d
  have hpT : p ∈ T := mem_filter.mpr ⟨hp, hpn, hsq⟩
  exact (hS p hp).coprime_iff_not_dvd.mp hpd (dvd_prod_of_mem id hpT)

-- Multiplying by a fixed coprime cofactor scales differences of ratios by 1 + s(m)/m.
private theorem aliquotRatio_add_one_mul {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hcop : d.Coprime m) :
    aliquotRatio (d * m) + 1 = (aliquotRatio d + 1) * (aliquotRatio m + 1) := by
  simp only [aliquotRatio, s_mul_of_coprime hcop, sigma_one_eq_s_add, Nat.cast_mul, Nat.cast_add]
  field_simp [Nat.cast_ne_zero.mpr hd.ne', Nat.cast_ne_zero.mpr hm.ne']
  ring

private theorem abs_sub_aliquotRatio_le_mul {d e m : ℕ} (hd : 0 < d) (he : 0 < e)
    (hm : 0 < m) (hdm : d.Coprime m) (hem : e.Coprime m) :
    |aliquotRatio d - aliquotRatio e| ≤ |aliquotRatio (d * m) - aliquotRatio (e * m)| := by
  have hc : 1 ≤ aliquotRatio m + 1 := le_add_of_nonneg_left (by unfold aliquotRatio; positivity)
  have hdiff : aliquotRatio (d * m) - aliquotRatio (e * m) =
      (aliquotRatio d - aliquotRatio e) * (aliquotRatio m + 1) := by
    linarith only [aliquotRatio_add_one_mul hd hm hdm, aliquotRatio_add_one_mul he hm hem]
  rw [hdiff, abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
  exact le_mul_of_one_le_right (abs_nonneg _) hc

open scoped Classical in
/-- At each strict cutoff, a closed interval of diameter below `1 / ∏ p ∈ S, p`
contains ratios of at most as many inputs as survive the exponent-one sieve. -/
theorem card_aliquotRatio_shortInterval_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Odd p)
    (X : ℕ) (t η : ℝ) (hwidth : 2 * η < 1 / ((∏ p ∈ S, p : ℕ) : ℝ)) :
    ((range X).filter (fun n => |aliquotRatio n - t| ≤ η)).card ≤
      ((range X).filter (fun m => ∀ p ∈ S, p ∣ m → p ^ 2 ∣ m)).card := by
  let Q := ∏ p ∈ S, p
  have hQ : Squarefree Q := squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hpq)) (fun p hp => (hS p hp).1.squarefree)
  have hodd : Odd Q := Nat.coprime_two_left.mp <| Nat.coprime_prod_right_iff.mpr
    (fun p hp => (hS p hp).2.coprime_two_left)
  have hspec := exponentOneCofactor_spec S (fun p hp => (hS p hp).1)
  apply card_le_card_of_injOn (exponentOneCofactor S)
  · intro n hn
    obtain ⟨_, _, _, _, hsurv⟩ := hspec n
    exact mem_filter.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt
      (mem_range.mp (mem_filter.mp hn).1)), hsurv⟩
  · intro n hn n' hn' hcof
    obtain ⟨d, hd, hdm, hc, _⟩ := hspec n
    obtain ⟨e, he, hem, hc', _⟩ := hspec n'
    rw [hcof] at hdm hc
    rcases (exponentOneCofactor S n').eq_zero_or_pos with hz | hm
    · simp only [hz, Nat.mul_zero] at hdm hem
      exact hdm.symm.trans hem
    by_cases hde : d = e
    · exact hdm.symm.trans (hde ▸ hem)
    have hpos := Nat.pos_of_ne_zero hQ.ne_zero
    have hsep := one_div_le_abs_sub_aliquotRatio_of_dvd hQ hodd hd he hde
    have hmul := abs_sub_aliquotRatio_le_mul (Nat.pos_of_dvd_of_pos hd hpos)
      (Nat.pos_of_dvd_of_pos he hpos) hm hc hc'
    rw [hdm, hem] at hmul
    have hdist : |aliquotRatio n - aliquotRatio n'| ≤ 2 * η := calc
      _ ≤ |aliquotRatio n - t| + |t - aliquotRatio n'| := abs_sub_le _ _ _
      _ ≤ η + η := add_le_add (mem_filter.mp hn).2 (abs_sub_comm t _ ▸ (mem_filter.mp hn').2)
      _ = _ := (two_mul _).symm
    exact (hwidth.not_ge ((hsep.trans hmul).trans hdist)).elim

/-- For every positive density tolerance, a single positive radius works for
the closed interval about every real centre. -/
theorem exists_radius_upperDensity_aliquotRatio_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, {n : ℕ | |aliquotRatio n - t| ≤ η}.upperDensity < δ := by
  classical
  obtain ⟨S, hS, b, hb, hden⟩ := exists_finset_no_prime_divides_once_density_lt
    (P := {p : ℕ | p.Prime}) (fun _ hp => hp) (fun Y B => by
      obtain ⟨S, hS, hs⟩ := exists_finset_prime_reciprocals_in_residueClass_gt
        (m := 1) (a := 1) (by decide) isUnit_one Y B
      exact ⟨S, fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩, hs⟩) 2 hδ
  let Q := ∏ p ∈ S, p
  have hpr (p) (hp : p ∈ S) : p.Prime ∧ Odd p :=
    ⟨(hS p hp).1, (hS p hp).1.odd_of_ne_two (hS p hp).2.ne'⟩
  have hQ : 0 < Q := prod_pos fun p hp => (hpr p hp).1.pos
  have hgap : 0 < 1 / (Q : ℝ) := by positivity
  let η := (1 / (Q : ℝ)) / 4
  refine ⟨η, by dsimp only [η]; positivity, fun t => ?_⟩
  have hw : 2 * η < 1 / (Q : ℝ) := by dsimp only [η]; linarith only [hgap]
  apply lt_of_le_of_lt _ hb
  unfold Set.upperDensity
  refine (limsup_le_limsup ?_ (isCoboundedUnder_le_of_le atTop (x := 0) fun X => by positivity)
    hden.isBoundedUnder_le).trans_eq hden.limsup_eq
  apply Eventually.of_forall
  intro X
  simp only [partialDensity_eq_filter, Set.mem_ofPred_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_aliquotRatio_shortInterval_le S hpr X t η hw)) (Nat.cast_nonneg X)

end ErdosSwarm.Erdos955
