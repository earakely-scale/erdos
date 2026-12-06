import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A uniform upper sieve for translated intervals

To count large primes in a translated interval, test divisibility by the
squarefree integers through a smaller cutoff. The local weight at a prime
`p` is `1/p - 1` on its multiples and `1/p` elsewhere. Its mean is zero.
The Chinese remainder theorem factors the second moments over complete
periods. An incomplete period costs at most its length, uniformly in the
start of the interval. Through cutoff `R`, these errors sum to at most
`R^4`. The sum of the squarefree reciprocals through `R` is at least
half the harmonic sum. Taking `R = ⌊Y^(1/8)⌋` yields the prime bound
`16 H / log Y + √Y` for the cofactor argument in Erdős problem 955.
-/

namespace ErdosSwarm.Erdos955

open Finset
open scoped Classical

private def sieveDivisors (R : ℕ) : Finset ℕ := (Icc 1 R).filter Squarefree

private noncomputable def sieveMass (R : ℕ) : ℝ :=
  ∑ d ∈ sieveDivisors R, (d : ℝ)⁻¹

private theorem one_le_sieveMass {R : ℕ} (hR : 1 ≤ R) : 1 ≤ sieveMass R := by
  have h := single_le_sum (f := fun d : ℕ => (d : ℝ)⁻¹) (fun d _ => by positivity)
    (show 1 ∈ sieveDivisors R by simp [sieveDivisors, hR])
  simpa [sieveMass] using h

-- Write every positive integer as a square times a squarefree number.
private theorem harmonic_le_twice_sieveMass {R : ℕ} (hR : 1 ≤ R) :
    (harmonic R : ℝ) ≤ 2 * sieveMass R := by
  let pairs := Icc 1 R ×ˢ sieveDivisors R
  let value := fun t : ℕ × ℕ => t.1 ^ 2 * t.2
  have hcover : Icc 1 R ⊆ pairs.image value := by
    intro n hn
    obtain ⟨d, b, hb, hd⟩ := Nat.sq_mul_squarefree n
    have hpos := (mem_Icc.mp hn).1
    have hbn : b ∣ n := ⟨b * d, by rw [← hb]; ring⟩
    have hdn : d ∣ n := hb ▸ dvd_mul_left _ _
    have hbpos : 0 < b := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hb; omega
    exact mem_image.mpr ⟨(b, d), mem_product.mpr ⟨mem_Icc.mpr
      ⟨hbpos, (Nat.le_of_dvd hpos hbn).trans (mem_Icc.mp hn).2⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdn hpos,
        (Nat.le_of_dvd hpos hdn).trans (mem_Icc.mp hn).2⟩, hd⟩⟩, hb⟩
  have htail := (sum_Ioc_inv_sq_le_sub (α := ℝ) (by decide : 1 ≠ 0) hR).trans
    (sub_le_self _ (by positivity))
  have hsq : ∑ b ∈ Icc 1 R, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
    rw [Icc_eq_cons_Ioc hR, sum_cons]
    norm_num at htail ⊢
    linarith
  calc
    (harmonic R : ℝ) = ∑ n ∈ Icc 1 R, (n : ℝ)⁻¹ := by
      simp [harmonic_eq_sum_Icc]
    _ ≤ ∑ n ∈ pairs.image value, (n : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
    _ ≤ ∑ t ∈ pairs, (value t : ℝ)⁻¹ := sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = (∑ b ∈ Icc 1 R, ((b : ℝ) ^ 2)⁻¹) * sieveMass R := by
      simp [pairs, value, sieveMass, sum_product, mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsq (by unfold sieveMass; positivity)

private theorem sum_mul_coprime_periods {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) {f g : ℕ → ℝ} (hf : Function.Periodic f a) (hg : Function.Periodic g b) :
    ∑ n ∈ range (a * b), f n * g n = (∑ n ∈ range a, f n) * ∑ n ∈ range b, g n := by
  calc
    _ = ∑ t ∈ range a ×ˢ range b, f t.1 * g t.2 := by
      apply sum_nbij (fun n : ℕ => (n % a, n % b))
      · intro n _
        exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), mem_range.mpr (Nat.mod_lt _ hb)⟩
      · intro n hn m hm h
        exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hab).mp
          ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩) (mem_range.mp hn) (mem_range.mp hm)
      · rintro ⟨i, j⟩ hij
        obtain ⟨hi, hj⟩ := mem_product.mp hij
        let n := Nat.chineseRemainder hab i j
        exact ⟨n, mem_range.mpr (Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'),
          Prod.ext (Eq.trans n.prop.1 (Nat.mod_eq_of_lt (mem_range.mp hi)))
            (Eq.trans n.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hj)))⟩
      · intro n _
        simp [hf.map_mod_nat, hg.map_mod_nat]
    _ = _ := by rw [sum_product, sum_mul]; simp only [mul_sum]

private theorem periodic_prime_product (P : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ p ∈ P, Function.Periodic (f p) p) :
    Function.Periodic (fun n => ∏ p ∈ P, f p n) (∏ p ∈ P, p) := by
  intro n
  apply prod_congr rfl
  intro p hp
  obtain ⟨k, hk⟩ := dvd_prod_of_mem id hp
  change (∏ q ∈ P, q) = p * k at hk
  rw [hk, mul_comm p k]
  exact ((hf p hp).nat_mul k) n

private theorem sum_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ P, Function.Periodic (f p) p) :
    ∑ n ∈ range (∏ p ∈ P, p), ∏ p ∈ P, f p n =
      ∏ p ∈ P, ∑ n ∈ range p, f p n := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hq (q) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have hper (q) (hq : q ∈ P) := hf q (mem_insert_of_mem hq)
    have hprime := hP p (mem_insert_self ..)
    have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
      fun q hmem => (Nat.coprime_primes hprime (hq q hmem)).mpr (fun heq => hp (heq ▸ hmem))
    simp only [prod_insert hp]
    rw [sum_mul_coprime_periods hprime.pos (prod_pos fun q hmem => (hq q hmem).pos)
      hcop (hf p (mem_insert_self ..)) (periodic_prime_product P f hper), ih hq hper]

private noncomputable def localWeight (p n : ℕ) : ℝ :=
  (p : ℝ)⁻¹ - if p ∣ n then 1 else 0

private theorem localWeight_periodic (p : ℕ) : Function.Periodic (localWeight p) p :=
  fun n => by simp [localWeight, Nat.dvd_add_left (dvd_refl p)]

private theorem abs_localWeight_le_one {p : ℕ} (hp : 0 < p) (n : ℕ) :
    |localWeight p n| ≤ 1 := by
  have hi : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  have hz : 0 ≤ (p : ℝ)⁻¹ := by positivity
  unfold localWeight
  split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem localWeight_sum {p : ℕ} (hp : 0 < p) :
    ∑ n ∈ range p, localWeight p n = 0 := by
  have hd (n : ℕ) (hn : n ∈ range p) : p ∣ n ↔ n = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (mem_range.mp hn)]
  simp only [localWeight, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [sum_congr rfl (fun n hn => if_congr (hd n hn) rfl rfl)]
  simp [hp, hp.ne']

private theorem localWeight_sum_sq_le {p : ℕ} (hp : 0 < p) :
    ∑ n ∈ range p, localWeight p n ^ 2 ≤ 1 := by
  have hd (n : ℕ) (hn : n ∈ range p) : p ∣ n ↔ n = 0 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt (mem_range.mp hn)]
  have hform (n : ℕ) (hn : n ∈ range p) : localWeight p n ^ 2 =
      ((p : ℝ)⁻¹) ^ 2 + (if n = 0 then 1 - 2 * (p : ℝ)⁻¹ else 0) := by
    simp only [localWeight, hd n hn]
    split_ifs <;> ring
  rw [sum_congr rfl hform, sum_add_distrib]
  simp [hp]
  have he : (p : ℝ) * (p : ℝ)⁻¹ ^ 2 = (p : ℝ)⁻¹ := by
    field_simp [Nat.cast_ne_zero.mpr hp.ne']
  rw [← inv_pow]
  linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) p)]

private noncomputable def divisorWeight (d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localWeight p n

private theorem abs_divisorWeight_le_one (d n : ℕ) : |divisorWeight d n| ≤ 1 := by
  rw [divisorWeight, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) fun p hp =>
    abs_localWeight_le_one (Nat.prime_of_mem_primeFactors hp).pos n

private theorem divisorWeight_of_rough {R d n : ℕ} (hd : Squarefree d) (hdR : d ≤ R)
    (hn : ∀ p : ℕ, p.Prime → p ≤ R → ¬p ∣ n) : divisorWeight d n = (d : ℝ)⁻¹ := by
  calc
    _ = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ := by
      apply prod_congr rfl
      intro p hp
      simp [localWeight, hn p (Nat.prime_of_mem_primeFactors hp)
        ((Nat.le_of_mem_primeFactors hp).trans hdR)]
    _ = _ := by rw [prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

private theorem sum_shift_period {P : ℕ} {f : ℕ → ℝ} (hf : Function.Periodic f P) (u : ℕ) :
    ∑ k ∈ range P, f (u + k) = ∑ k ∈ range P, f k := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h := (sum_range_succ (fun k => f (u + k)) P).symm.trans (sum_range_succ' _ P)
    simp only [Nat.add_zero, hf u] at h
    simpa only [Nat.succ_add, Nat.add_succ] using (add_right_cancel h).symm.trans ih

-- Peel off complete periods at the left. Only the final, shorter piece
-- uses the pointwise bound on the summands.
private theorem sum_translated_le {P : ℕ} (hP : 0 < P) {f : ℕ → ℝ}
    (hf : Function.Periodic f P) (hf₁ : ∀ n, f n ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hmean : ∑ k ∈ range P, f k ≤ P * b) (u H : ℕ) :
    ∑ n ∈ Ioc u (u + H), f n ≤ H * b + P := by
  have bound (L v : ℕ) : ∑ k ∈ range L, f (v + k) ≤ L * b + P := by
    induction L using Nat.strong_induction_on generalizing v with
    | h L ih =>
      by_cases hLP : L < P
      · calc
          _ ≤ ∑ _k ∈ range L, (1 : ℝ) := sum_le_sum fun k _ => hf₁ _
          _ ≤ (P : ℝ) := by simpa using (Nat.cast_le (α := ℝ)).mpr hLP.le
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
      · have hPL : P ≤ L := by omega
        calc
          _ = (∑ k ∈ range P, f (v + k)) +
                ∑ k ∈ range (L - P), f (v + P + k) := by
            conv_lhs => rw [show L = P + (L - P) by omega, sum_range_add]
            simp only [Nat.add_assoc]
          _ ≤ P * b + ((L - P : ℕ) * b + P) := add_le_add
            ((sum_shift_period hf v).le.trans hmean) (ih (L - P) (by omega) (v + P))
          _ = _ := by rw [Nat.cast_sub hPL]; ring
  rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sum_range]
  simpa only [Nat.add_sub_add_right, Nat.add_sub_cancel_left, Nat.add_comm] using bound H (u + 1)

private theorem diagonal_moment {d : ℕ} (hd : Squarefree d) (u H : ℕ) :
    ∑ n ∈ Ioc u (u + H), divisorWeight d n * divisorWeight d n ≤ H * (d : ℝ)⁻¹ + d := by
  have hp (p) (h : p ∈ d.primeFactors) := Nat.prime_of_mem_primeFactors h
  let f := fun p n => localWeight p n ^ 2
  have hper (p) (_ : p ∈ d.primeFactors) : Function.Periodic (f p) p :=
    fun n => congrArg (· ^ 2) (localWeight_periodic p n)
  have hdprod := Nat.prod_primeFactors_of_squarefree hd
  have hform (n : ℕ) : divisorWeight d n * divisorWeight d n =
      ∏ p ∈ d.primeFactors, f p n := by
    simp only [divisorWeight, f, sq, prod_mul_distrib]
  simp_rw [hform]
  have hperiod := periodic_prime_product _ f hper
  have hsum := sum_prime_product _ hp f hper
  rw [hdprod] at hperiod hsum
  refine sum_translated_le (Nat.pos_of_ne_zero hd.ne_zero) hperiod ?_ (by positivity) ?_ u H
  · intro n
    rw [← hform]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (abs_divisorWeight_le_one d n) (abs_nonneg _) (abs_divisorWeight_le_one d n)
  · rw [hsum, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd.ne_zero)]
    exact prod_le_one (fun p _ => sum_nonneg fun n _ => sq_nonneg _) fun p h =>
      localWeight_sum_sq_le (hp p h).pos

private noncomputable def pairWeight (S T : Finset ℕ) (p n : ℕ) : ℝ :=
  (if p ∈ S then localWeight p n else 1) * (if p ∈ T then localWeight p n else 1)

private theorem off_diagonal_moment {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (hne : d ≠ e) (u H : ℕ) :
    ∑ n ∈ Ioc u (u + H), divisorWeight d n * divisorWeight e n ≤ (d : ℝ) * e := by
  let S := d.primeFactors
  let T := e.primeFactors
  let P := ∏ p ∈ S ∪ T, p
  let f := pairWeight S T
  have hpr (p : ℕ) (hp : p ∈ S ∪ T) : p.Prime :=
    (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have hP : 0 < P := prod_pos (fun p hp => (hpr p hp).pos)
  have hper (p : ℕ) (_ : p ∈ S ∪ T) : Function.Periodic (f p) p := fun n => by
    simp only [f, pairWeight, localWeight_periodic p n]
  have hform (n : ℕ) : divisorWeight d n * divisorWeight e n = ∏ p ∈ S ∪ T, f p n := by
    simp only [f, pairWeight, prod_mul_distrib, prod_ite_mem,
      inter_eq_right.mpr (show S ⊆ S ∪ T from subset_union_left),
      inter_eq_right.mpr (show T ⊆ S ∪ T from subset_union_right)]
    rfl
  have hST : S ≠ T := fun h => hne <| (Nat.prod_primeFactors_of_squarefree hd).symm.trans
    ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree he))
  obtain ⟨p, h⟩ : ∃ p, ¬(p ∈ S ↔ p ∈ T) := by
    by_contra! hc
    exact hST (Finset.ext hc)
  have hzero : ∑ n ∈ range P, ∏ q ∈ S ∪ T, f q n = 0 := by
    rw [sum_prime_product _ hpr f hper]
    by_cases hs : p ∈ S
    · have ht : p ∉ T := fun ht => h (iff_of_true hs ht)
      apply prod_eq_zero (mem_union_left T hs)
      simpa [f, pairWeight, hs, ht] using localWeight_sum (hpr p (mem_union_left _ hs)).pos
    · have ht : p ∈ T := by by_contra hn; exact h (iff_of_false hs hn)
      apply prod_eq_zero (mem_union_right S ht)
      simpa [f, pairWeight, hs, ht] using localWeight_sum (hpr p (mem_union_right _ ht)).pos
  have hdiv : P ∣ d * e := by
    simpa only [P, S, T, Nat.primeFactors_mul hd.ne_zero he.ne_zero] using
      Nat.prod_primeFactors_dvd (d * e)
  have hupper (n : ℕ) : (∏ p ∈ S ∪ T, f p n) ≤ 1 := by
    rw [← hform]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_one₀ (abs_divisorWeight_le_one d n) (abs_nonneg _) (abs_divisorWeight_le_one e n)
  have hbound := sum_translated_le hP (periodic_prime_product _ f hper) hupper
    (le_refl (0 : ℝ)) (by simp [hzero]) u H
  simp_rw [hform]
  exact (by simpa using hbound : _ ≤ (P : ℝ)).trans
    (by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hd.ne_zero)
      (Nat.pos_of_ne_zero he.ne_zero)) hdiv)

-- Off the diagonal only the incomplete-period errors survive. There are
-- at most R² pairs and every period is at most R².
private theorem sum_sieveWeight_sq_le {R : ℕ} (hR : 1 ≤ R) (u H : ℕ) :
    ∑ n ∈ Ioc u (u + H), (∑ d ∈ sieveDivisors R, divisorWeight d n) ^ 2 ≤
      H * sieveMass R + (R : ℝ) ^ 4 := by
  let D := sieveDivisors R
  have hcard : D.card ≤ R := (card_le_card (filter_subset Squarefree (Icc 1 R))).trans
    (by simp)
  have hpair (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
      ∑ n ∈ Ioc u (u + H), divisorWeight d n * divisorWeight e n ≤
        (if e = d then H * (d : ℝ)⁻¹ else 0) + (R : ℝ) ^ 2 := by
    obtain ⟨hdI, hds⟩ := mem_filter.mp hd
    obtain ⟨heI, hes⟩ := mem_filter.mp he
    have hdr : (d : ℝ) ≤ R := Nat.cast_le.mpr (mem_Icc.mp hdI).2
    have her : (e : ℝ) ≤ R := Nat.cast_le.mpr (mem_Icc.mp heI).2
    split_ifs with h
    · subst e
      apply (diagonal_moment hds u H).trans
      exact add_le_add le_rfl (hdr.trans (le_self_pow₀
        (by exact_mod_cast hR) (by decide : (2 : ℕ) ≠ 0)))
    · rw [zero_add, sq]
      exact (off_diagonal_moment hds hes (Ne.symm h) u H).trans
        (mul_le_mul hdr her (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hrow (d : ℕ) (hd : d ∈ D) :
      (∑ e ∈ D, ((if e = d then H * (d : ℝ)⁻¹ else 0) + (R : ℝ) ^ 2)) =
        H * (d : ℝ)⁻¹ + D.card * (R : ℝ) ^ 2 := by simp [sum_add_distrib, hd]
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ n ∈ Ioc u (u + H), divisorWeight d n * divisorWeight e n := by
      change ∑ n ∈ Ioc u (u + H), (∑ d ∈ D, divisorWeight d n) ^ 2 = _
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      exact sum_congr rfl fun e _ => sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if e = d then H * (d : ℝ)⁻¹ else 0) + (R : ℝ) ^ 2) :=
      sum_le_sum fun d hd => sum_le_sum (hpair d hd)
    _ = H * sieveMass R + (D.card : ℝ) * (D.card * (R : ℝ) ^ 2) := by
      rw [sum_congr rfl hrow, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (R : ℝ) * (R * (R : ℝ) ^ 2) := by gcongr
        _ = _ := by ring

/-- At any start, the number of integers in `(u,u+H]` with no prime
divisor at most `R` is bounded by the harmonic main term and a
fourth-power error. The same estimate covers the integer one. -/
theorem card_rough_translated_interval_le {R : ℕ} (hR : 1 ≤ R) (u H : ℕ) :
    (((Ioc u (u + H)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ R → ¬p ∣ n).card : ℝ) ≤
      2 * H / Real.log ((R : ℝ) + 1) + (R : ℝ) ^ 4 := by
  let S := (Ioc u (u + H)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ R → ¬p ∣ n
  let F := fun n => ∑ d ∈ sieveDivisors R, divisorWeight d n
  have hF (n : ℕ) (hn : n ∈ S) : F n = sieveMass R :=
    sum_congr rfl fun _ hd => divisorWeight_of_rough (mem_filter.mp hd).2
      (mem_Icc.mp (mem_filter.mp hd).1).2 (mem_filter.mp hn).2
  have hG := one_le_sieveMass hR
  have hG₀ := zero_lt_one.trans_le hG
  have hlog := (log_add_one_le_harmonic R).trans (harmonic_le_twice_sieveMass hR)
  rw [Nat.cast_add_one] at hlog
  have hr : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hlog₀ : 0 < Real.log ((R : ℝ) + 1) := Real.log_pos (by linarith)
  have hmass : (S.card : ℝ) * sieveMass R ^ 2 ≤ H * sieveMass R + (R : ℝ) ^ 4 := calc
    _ = ∑ n ∈ S, F n ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun n hn => by rw [hF n hn]
    _ ≤ ∑ n ∈ Ioc u (u + H), F n ^ 2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := sum_sieveWeight_sq_le hR u H
  calc
    (S.card : ℝ) ≤ (H * sieveMass R + (R : ℝ) ^ 4) / sieveMass R ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hG₀)).mpr hmass
    _ = H / sieveMass R + (R : ℝ) ^ 4 / sieveMass R ^ 2 := by
      rw [add_div]; field_simp
    _ ≤ _ := by
      apply add_le_add _ (div_le_self (by positivity) (one_le_pow₀ hG))
      apply (div_le_div_iff₀ hG₀ hlog₀).mpr
      linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H)]

/-- At any translated interval, the integers avoiding all prime divisors
through `Y` obey the square-root error bound used for primes above `Y`. -/
theorem card_rough_translated_interval_le_sqrt {Y : ℕ} (hY : 2 ≤ Y) (u H : ℕ) :
    (((Ioc u (u + H)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ n).card : ℝ) ≤
      16 * H / Real.log Y + Real.sqrt Y := by
  let R := ⌊(Y : ℝ) ^ (1 / 8 : ℝ)⌋₊
  have hy : 1 < (Y : ℝ) := by exact_mod_cast hY
  have hy₀ := zero_lt_one.trans hy
  have hR : 1 ≤ R := Nat.le_floor (by
    simpa using Real.one_le_rpow hy.le (by norm_num : 0 ≤ (1 / 8 : ℝ)))
  have hRY : R ≤ Y := Nat.floor_le_of_le
    (Real.rpow_le_self_of_one_le hy.le (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hcover : (Ioc u (u + H)).filter (fun n => ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ n) ⊆
      (Ioc u (u + H)).filter fun n => ∀ p : ℕ, p.Prime → p ≤ R → ¬p ∣ n := by
    intro n hn
    obtain ⟨hI, hrough⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hI, fun p hp hpR => hrough p hp (hpR.trans hRY)⟩
  have hlog : Real.log Y / 8 ≤ Real.log ((R : ℝ) + 1) := calc
    _ = Real.log ((Y : ℝ) ^ (1 / 8 : ℝ)) := by rw [Real.log_rpow hy₀]; ring
    _ ≤ _ := Real.log_le_log (Real.rpow_pos_of_pos hy₀ _) (Nat.lt_floor_add_one _).le
  have hpow : (R : ℝ) ^ 4 ≤ Real.sqrt Y := calc
    _ ≤ ((Y : ℝ) ^ (1 / 8 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_mul_natCast hy₀.le, Real.sqrt_eq_rpow]; norm_num
  apply (Nat.cast_le.mpr (card_le_card hcover)).trans
    ((card_rough_translated_interval_le hR u H).trans _)
  refine add_le_add ?_ hpow
  have hly := Real.log_pos hy
  apply (div_le_div_iff₀ (by linarith only [hly, hlog]) hly).mpr
  linarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H)]

/-- Uniformly over natural starts and lengths, primes strictly above `Y`
in the half-open interval `(u,u+H]` have count at most
`16 H / log Y + √Y`. This includes length zero and every cutoff `Y ≥ 2`. -/
theorem card_prime_translated_interval_le {Y : ℕ} (hY : 2 ≤ Y) (u H : ℕ) :
    (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p).card : ℝ) ≤
      16 * H / Real.log Y + Real.sqrt Y := by
  apply le_trans _ (card_rough_translated_interval_le_sqrt hY u H)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  obtain ⟨hnI, hprime, hYn⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnI, fun p hp hpY hpn => ?_⟩
  exact hYn.not_ge ((Nat.prime_dvd_prime_iff_eq hp hprime).mp hpn ▸ hpY)

/-- A single constant and cutoff work simultaneously for every translated
interval and every larger prime threshold. One can take `C = 16` and `Y₀ = 2`. -/
theorem exists_prime_translated_interval_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 2 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y → ∀ u H : ℕ,
      (((Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p).card : ℝ) ≤
        C * ((H : ℝ) / Real.log Y + Real.sqrt Y) := by
  refine ⟨16, by norm_num, 2, le_rfl, fun Y hY u H =>
    (card_prime_translated_interval_le hY u H).trans ?_⟩
  rw [mul_add, ← mul_div_assoc]
  linarith [Real.sqrt_nonneg (Y : ℝ)]

end ErdosSwarm.Erdos955
