import ErdosSwarm.Erdos148Monotone

/-!
# Erdős #148: `4 F k ≤ F (k + 1)` for `k ≥ 2`, so `F k ≥ 4 ^ (k - 3)` for `k ≥ 3`

For FC's `Erdos148.F k`, the number of `k`-element sets of positive integers whose reciprocals sum
to `1`:

* `not_isPrimePow_sup`: the largest element `m` of a solution with at least two elements is not a
  prime power. If `m = p ^ e` with `e ≥ 1`, every other element `n < p ^ e` has `v_p (1 / n) > -e`,
  so `v_p (1) = v_p (1 / m) = -e`, which is false.
* `splitDiv S d`: for `d ∣ m²` with `d < m`, replace `m` by `m + d` and `m (m + d) / d`, using
  `1 / m = 1 / (m + d) + 1 / (m (m + d) / d)`. The two new elements are the two largest, `s` and
  `L`, and `m (s + L) = s L`, so `(S, d)` is recovered from the image.
* `sum_card_splitDivisors_le`: summing over all solutions `S` of size `k`, the number of
  divisors `d` of `m_S²` below `m_S` is at most `F (k + 1)`.
* `four_le_card_splitDivisors`: `m` has two primes `p < q`, so `1, p, q, p²` are four such divisors.
* `four_mul_F_le`: `4 F k ≤ F (k + 1)` for `k ≥ 2`; `four_pow_le_F`: `4 ^ (k - 3) ≤ F k` for
  `k ≥ 3`. With `F 6 = 2320` this gives `F 7 ≥ 9280`.
* `four_pow_mul_F_le` iterates the growth bound from any `k ≥ 2`, giving `4 ^ r * F k ≤ F (k + r)`.

This exponential bound is far below Konyagin's doubly exponential lower bound
(`Erdos148.erdos_148.variants.lower_bound`).
-/

namespace ErdosSwarm.Erdos148

open Finset

private theorem sup_mem' {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  obtain ⟨x, hx, hxs⟩ := Finset.exists_mem_eq_sup S hS id
  rw [hxs]; exact hx

private theorem two_le_sup' {S : Finset ℕ} (hS : 2 ≤ S.card) (h0 : 0 ∉ S) : 2 ≤ S.sup id := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h => h0 (h ▸ ha)
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun h => h0 (h ▸ hb)
  have hla : a ≤ S.sup id := Finset.le_sup (f := id) ha
  have hlb : b ≤ S.sup id := Finset.le_sup (f := id) hb
  omega

/-- The largest element of a representation of `1` by at least two distinct unit fractions is
not a prime power. -/
theorem not_isPrimePow_sup {S : Finset ℕ} (hS : 2 ≤ S.card) (h0 : 0 ∉ S)
    (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1) : ¬ IsPrimePow (S.sup id) := by
  rintro ⟨p, e, hp, he, hpe⟩
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have := Fact.mk hp'
  set m := S.sup id with hm
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hmS : m ∈ S := sup_mem' hne
  have hm0 : m ≠ 0 := fun h => h0 (h ▸ hmS)
  have hS' : (S.erase m).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hmS]; omega
  let G : ℕ → ℚ := fun i => if i = 0 then 1 else 1 / i
  have hG : ∀ i, 0 < G i := by
    intro i
    by_cases hi : i = 0
    · simp [G, hi]
    · have : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
      simp only [G, hi, if_false]; positivity
  have hvalm : padicValRat p (1 / (m : ℚ)) = -(e : ℤ) := by
    rw [one_div, padicValRat.inv, padicValRat.of_nat, ← hpe, padicValNat.prime_pow]
  have hGm : G m = 1 / (m : ℚ) := by simp [G, hm0]
  have hlt : padicValRat p (G m) < padicValRat p (∑ i ∈ S.erase m, G i) := by
    apply padicValRat.lt_sum_of_lt hS' _ hG
    intro i hi
    have hiS := Finset.mem_of_mem_erase hi
    have hi0 : i ≠ 0 := fun h => h0 (h ▸ hiS)
    have him : i < m :=
      lt_of_le_of_ne (Finset.le_sup (f := id) hiS) (Finset.ne_of_mem_erase hi)
    have hv : padicValNat p i < e := by
      by_contra hcon
      rw [not_lt] at hcon
      have h1 : p ^ e ∣ i :=
        (pow_dvd_pow p hcon).trans pow_padicValNat_dvd
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) h1
      omega
    rw [hGm, hvalm]
    simp only [G, hi0, if_false]
    rw [one_div, padicValRat.inv, padicValRat.of_nat]
    omega
  have hsumG : ∑ i ∈ S.erase m, G i = ∑ i ∈ S.erase m, (1 : ℚ) / i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi0 : i ≠ 0 := fun h => h0 (h ▸ Finset.mem_of_mem_erase hi)
    simp [G, hi0]
  rw [hGm, hsumG] at hlt
  have htot : 1 / (m : ℚ) + ∑ i ∈ S.erase m, (1 : ℚ) / i = 1 := by
    rw [Finset.add_sum_erase S (fun n => (1 : ℚ) / n) hmS]; exact hsum
  have hmq : (1 : ℚ) / m ≠ 0 := by
    have : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    positivity
  have hrest : ∑ i ∈ S.erase m, (1 : ℚ) / i ≠ 0 := by
    intro h
    rw [h, add_zero] at htot
    rw [htot, padicValRat.one] at hvalm
    omega
  have key := padicValRat.add_eq_of_lt (p := p) (by rw [htot]; norm_num) hmq hrest hlt
  rw [htot, padicValRat.one, hvalm] at key
  omega

/-- Replace the largest element `m` of `S` by `m + d` and `m (m + d) / d`. -/
def splitDiv (S : Finset ℕ) (d : ℕ) : Finset ℕ :=
  insert (S.sup id + d) (insert (S.sup id * (S.sup id + d) / d) (S.erase (S.sup id)))

/-- The divisors `d` of `m²` with `d < m`, where `m` is the largest element of `S`. -/
def splitDivisors (S : Finset ℕ) : Finset ℕ :=
  ((S.sup id) ^ 2).divisors.filter (· < S.sup id)

/-- Arithmetic facts behind `splitDiv`: with `L = m (m + d) / d` we have `L d = m (m + d)` and
`m + d < L`. -/
private theorem split_arith {m d : ℕ} (hd : d ∈ (m ^ 2).divisors.filter (· < m)) :
    0 < d ∧ d < m ∧ m * (m + d) / d * d = m * (m + d) ∧ m + d < m * (m + d) / d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdvd, hm2⟩, hdm⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h => by
    rw [h, zero_dvd_iff] at hdvd; exact hm2 hdvd
  have hdvd' : d ∣ m * (m + d) := by
    have : m * (m + d) = m ^ 2 + m * d := by ring
    rw [this]; exact dvd_add hdvd (dvd_mul_left d m)
  have hL := Nat.div_mul_cancel hdvd'
  refine ⟨hd0, hdm, hL, ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have : m * (m + d) / d * d ≤ (m + d) * d := Nat.mul_le_mul_right d hcon
  rw [hL] at this
  have : (m + d) * d < m * (m + d) := by nlinarith
  omega

private theorem splitDiv_mem {k : ℕ} {S : Finset ℕ}
    (hS : S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1) {d : ℕ} (hd : d ∈ splitDivisors S) :
    splitDiv S d ∈ {S : Finset ℕ | S.card = k + 1 ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1} := by
  obtain ⟨hcard, h0, hsum⟩ := hS
  set m := S.sup id with hm
  obtain ⟨hd0, hdm, hLd, hLgt⟩ := split_arith hd
  set L := m * (m + d) / d with hLdef
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h] at hm
    simp at hm
    omega
  have hmS : m ∈ S := sup_mem' hne
  have hle : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_sup (f := id) hx
  have hA : L ∉ S.erase m := by
    intro h
    have := hle _ (Finset.mem_of_mem_erase h)
    omega
  have hB : m + d ∉ insert L (S.erase m) := by
    simp only [Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨by omega, fun h => ?_⟩
    have := hle _ h.2
    omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [splitDiv, ← hm, ← hLdef]
    rw [Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem hA,
      Finset.card_erase_of_mem hmS, hcard]
    have : 1 ≤ k := by
      rw [← hcard]; exact Finset.card_pos.mpr hne
    omega
  · simp only [splitDiv, ← hm, ← hLdef, Finset.mem_insert, Finset.mem_erase, not_or]
    refine ⟨by omega, by omega, fun h => h0 h.2⟩
  · simp only [splitDiv, ← hm, ← hLdef]
    rw [Finset.sum_insert hB, Finset.sum_insert hA]
    rw [← Finset.add_sum_erase S _ hmS] at hsum
    have hmq : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd0
    have hLq : (L : ℚ) * d = m * (m + d) := by exact_mod_cast hLd
    have hLq' : (L : ℚ) = m * (m + d) / d := by
      rw [eq_div_iff hdq.ne']; exact hLq
    have key : (1 : ℚ) / ((m : ℚ) + d) + 1 / (L : ℚ) = 1 / (m : ℚ) := by
      rw [hLq']
      have hmd : (m : ℚ) + d ≠ 0 := by positivity
      field_simp
    push_cast at hsum ⊢
    linarith

private theorem sup_splitDiv {S : Finset ℕ} {d : ℕ} (hd : d ∈ splitDivisors S) :
    (splitDiv S d).sup id = S.sup id * (S.sup id + d) / d ∧
      ((splitDiv S d).erase (S.sup id * (S.sup id + d) / d)).sup id = S.sup id + d := by
  set m := S.sup id with hm
  obtain ⟨hd0, hdm, hLd, hLgt⟩ := split_arith hd
  set L := m * (m + d) / d with hLdef
  have hle : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_sup (f := id) hx
  constructor
  · apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      simp only [splitDiv, ← hm, ← hLdef, Finset.mem_insert, Finset.mem_erase] at hb
      rcases hb with rfl | rfl | ⟨_, hb⟩
      · simp only [id]; omega
      · exact le_rfl
      · have := hle b hb
        simp only [id]; omega
    · exact Finset.le_sup (f := id) (by simp [splitDiv, ← hm, ← hLdef])
  · apply le_antisymm
    · apply Finset.sup_le
      intro b hb
      simp only [splitDiv, ← hm, ← hLdef, Finset.mem_erase, Finset.mem_insert] at hb
      obtain ⟨hbL, hb⟩ := hb
      rcases hb with rfl | rfl | ⟨_, hb⟩
      · exact le_rfl
      · exact absurd rfl hbL
      · have := hle b hb
        simp only [id]; omega
    · apply Finset.le_sup (f := id)
      simp only [splitDiv, ← hm, ← hLdef, Finset.mem_erase, Finset.mem_insert, true_or, and_true]
      omega

private theorem splitDiv_recover {S : Finset ℕ} {d : ℕ} (hd : d ∈ splitDivisors S) :
    ((splitDiv S d).erase (S.sup id * (S.sup id + d) / d)).erase (S.sup id + d) =
      S.erase (S.sup id) := by
  set m := S.sup id with hm
  obtain ⟨hd0, hdm, hLd, hLgt⟩ := split_arith hd
  set L := m * (m + d) / d with hLdef
  have hle : ∀ x ∈ S, x ≤ m := fun x hx => Finset.le_sup (f := id) hx
  ext x
  simp only [splitDiv, ← hm, ← hLdef, Finset.mem_erase, Finset.mem_insert]
  constructor
  · rintro ⟨hx1, hx2, (rfl | rfl | ⟨hx3, hx4⟩)⟩
    · exact absurd rfl hx1
    · exact absurd rfl hx2
    · exact ⟨hx3, hx4⟩
  · rintro ⟨hx3, hx4⟩
    have := hle x hx4
    exact ⟨by omega, by omega, Or.inr (Or.inr ⟨hx3, hx4⟩)⟩

private theorem splitDiv_injOn (k : ℕ) :
    Set.InjOn (fun x : (_ : Finset ℕ) × ℕ => splitDiv x.1 x.2)
      ↑((solutionSet_finite k).toFinset.sigma splitDivisors) := by
  rintro ⟨S, d⟩ hSd ⟨T, d'⟩ hTd hST
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Set.Finite.coe_toFinset,
    Finset.mem_coe] at hSd hTd
  simp only at hST
  obtain ⟨⟨hS, h0, -⟩, hd⟩ := hSd
  obtain ⟨⟨hT, h0', -⟩, hd'⟩ := hTd
  obtain ⟨hsupS, hsecS⟩ := sup_splitDiv hd
  obtain ⟨hsupT, hsecT⟩ := sup_splitDiv hd'
  obtain ⟨hd0, -, hLS, -⟩ := split_arith hd
  obtain ⟨-, -, hLT, -⟩ := split_arith hd'
  set m := S.sup id with hm
  set m' := T.sup id with hm'
  set L := m * (m + d) / d with hL
  set L' := m' * (m' + d') / d' with hL'
  have hLL : L = L' := by rw [← hsupS, ← hsupT, hST]
  have hss : m + d = m' + d' := by rw [← hsecS, ← hsecT, hST, hLL]
  have e1 : m * (L + (m + d)) = L * (m + d) := by
    calc m * (L + (m + d)) = L * m + m * (m + d) := by ring
      _ = L * m + L * d := by rw [hLS]
      _ = L * (m + d) := by ring
  have e2 : m' * (L + (m + d)) = L * (m + d) := by
    rw [hss, hLL]
    calc m' * (L' + (m' + d')) = L' * m' + m' * (m' + d') := by ring
      _ = L' * m' + L' * d' := by rw [hLT]
      _ = L' * (m' + d') := by ring
  have hpos : 0 < L + (m + d) := by omega
  have hmm : m = m' := Nat.eq_of_mul_eq_mul_right hpos (e1.trans e2.symm)
  have hdd : d = d' := by
    rw [hmm] at hss
    exact Nat.add_left_cancel hss
  subst hdd
  have hneS : S.Nonempty := Finset.card_pos.mp (by
    obtain ⟨-, h, -, -⟩ := split_arith hd
    by_contra hc
    rw [Nat.pos_iff_ne_zero, not_not, Finset.card_eq_zero] at hc
    rw [hc] at hm; simp at hm; omega)
  have hneT : T.Nonempty := Finset.card_pos.mp (by
    obtain ⟨-, h, -, -⟩ := split_arith hd'
    by_contra hc
    rw [Nat.pos_iff_ne_zero, not_not, Finset.card_eq_zero] at hc
    rw [hc] at hm'; simp at hm'; omega)
  have hE : S.erase m = T.erase m' := by
    rw [← splitDiv_recover hd, ← splitDiv_recover hd', hST]
    simp only [← hm, ← hm', ← hL', hmm]
  have hmS : m ∈ S := sup_mem' hneS
  have hmT : m' ∈ T := sup_mem' hneT
  simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
  rw [← Finset.insert_erase hmS, ← Finset.insert_erase hmT, hE, hmm]

/-- Summing, over all `k`-element representations `S` of `1`, the number of divisors `d` of
`m_S²` below the largest element `m_S` gives at most `F (k + 1)`. -/
theorem sum_card_splitDivisors_le (k : ℕ) :
    ∑ S ∈ (solutionSet_finite k).toFinset, (splitDivisors S).card ≤ Erdos148.F (k + 1) := by
  rw [← Finset.card_sigma, Erdos148.F, Set.ncard_eq_toFinset_card _ (solutionSet_finite (k + 1))]
  refine Finset.card_le_card_of_injOn (fun x => splitDiv x.1 x.2) ?_ (splitDiv_injOn k)
  rintro ⟨S, d⟩ hSd
  simp only [Finset.coe_sigma, Set.mem_sigma_iff, Set.Finite.coe_toFinset, Finset.mem_coe] at hSd
  simp only [Set.Finite.coe_toFinset]
  exact splitDiv_mem hSd.1 hSd.2

/-- For a representation of `1` with at least two elements, the largest element `m` has at least
four divisors `d ∣ m²` with `d < m`, namely `1, p, q, p²` for primes `p < q` dividing `m`. -/
theorem four_le_card_splitDivisors {S : Finset ℕ} (hS : 2 ≤ S.card) (h0 : 0 ∉ S)
    (hsum : ∑ n ∈ S, (1 : ℚ) / n = 1) : 4 ≤ (splitDivisors S).card := by
  have h2 := two_le_sup' hS h0
  have hnp := not_isPrimePow_sup hS h0 hsum
  set m := S.sup id with hm
  rw [Nat.not_isPrimePow_iff_nontrivial_of_two_le h2] at hnp
  have main : ∀ p q : ℕ, p.Prime → q.Prime → p < q → p ∣ m → q ∣ m →
      4 ≤ (splitDivisors S).card := by
    intro p q hp hq hpq hpm hqm
    have hp2 := hp.two_le
    have hpqm : p * q ∣ m :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr hpq.ne) hpm hqm
    have hpqle : p * q ≤ m := Nat.le_of_dvd (by omega) hpqm
    have hqp2 : q ≠ p ^ 2 := by
      intro h
      have : p ∣ q := ⟨p, by rw [h]; ring⟩
      rcases (Nat.Prime.eq_one_or_self_of_dvd hq p this) with h1 | h1 <;> omega
    have hm2 : m ^ 2 ≠ 0 := by positivity
    have hsub : ({1, p, q, p ^ 2} : Finset ℕ) ⊆ splitDivisors S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [splitDivisors, ← hm, Finset.mem_filter, Nat.mem_divisors]
      have hmsq : m ∣ m ^ 2 := dvd_pow_self m two_ne_zero
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨⟨one_dvd _, hm2⟩, by nlinarith⟩
      · exact ⟨⟨hpm.trans hmsq, hm2⟩, by nlinarith⟩
      · exact ⟨⟨hqm.trans hmsq, hm2⟩, by nlinarith⟩
      · exact ⟨⟨pow_dvd_pow_of_dvd hpm 2, hm2⟩, by nlinarith⟩
    have hcard : ({1, p, q, p ^ 2} : Finset ℕ).card = 4 := by
      have hpp : p < p ^ 2 := by nlinarith
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair hqp2]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by omega, by omega⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨by omega, by omega, by nlinarith⟩
    exact hcard ▸ Finset.card_le_card hsub
  obtain ⟨p, hp, q, hq, hpq⟩ := hnp
  rw [Finset.mem_coe, Nat.mem_primeFactors] at hp hq
  rcases lt_or_gt_of_ne hpq with h | h
  · exact main p q hp.1 hq.1 h hp.2.1 hq.2.1
  · exact main q p hq.1 hp.1 h hq.2.1 hp.2.1

/-- `4 F k ≤ F (k + 1)` for every `k ≥ 2`. -/
theorem four_mul_F_le (k : ℕ) (hk : 2 ≤ k) : 4 * Erdos148.F k ≤ Erdos148.F (k + 1) := by
  refine le_trans ?_ (sum_card_splitDivisors_le k)
  have hF : Erdos148.F k = (solutionSet_finite k).toFinset.card := by
    rw [Erdos148.F, Set.ncard_eq_toFinset_card _ (solutionSet_finite k)]
  rw [hF, mul_comm, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro S hS
  rw [Set.Finite.mem_toFinset] at hS
  obtain ⟨hcard, h0, hsum⟩ := hS
  exact four_le_card_splitDivisors (hcard ▸ hk) h0 hsum

/-- Each of the next `r` steps multiplies the lower bound for `F k` by four. -/
theorem four_pow_mul_F_le (k r : ℕ) (hk : 2 ≤ k) :
    4 ^ r * _root_.Erdos148.F k ≤ _root_.Erdos148.F (k + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 4 ih).trans (four_mul_F_le (k + r) (by omega))

/-- `4 ^ (k - 3) ≤ F k` for every `k ≥ 3`: an exponential lower bound. -/
theorem four_pow_le_F (k : ℕ) (hk : 3 ≤ k) : 4 ^ (k - 3) ≤ Erdos148.F k := by
  induction k, hk using Nat.le_induction with
  | base => rw [Erdos148.F_three]; norm_num
  | succ n hn ih =>
    have := four_mul_F_le n (by omega)
    rw [show n + 1 - 3 = n - 3 + 1 by omega, pow_succ]
    omega

end ErdosSwarm.Erdos148
