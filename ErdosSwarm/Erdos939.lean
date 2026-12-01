import FormalConjectures.ErdosProblems.«939»

/-!
# Erdős Problem 939

The construction for exponents at least six uses the odd terms of a binomial
expansion, as in the construction recorded in the discussion of
<https://www.erdosproblems.com/forum/thread/939>.
-/

namespace ErdosSwarm.Erdos939

open Nat Finset
open scoped BigOperators

private theorem full_pow (r a : ℕ) : r.Full (a ^ r) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdvd) r

private theorem full_term {r q B c j : ℕ} (hj : 0 < j) (hc : c ∣ B) :
    r.Full (c * (q ^ r) ^ (r - j) * (B ^ r) ^ j) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hB (h : p ∣ B) : p ^ r ∣ (B ^ r) ^ j :=
    (pow_dvd_pow_of_dvd h r).trans (by
      simpa only [pow_one] using pow_dvd_pow (B ^ r) (show 1 ≤ j by omega))
  have hq (h : p ∣ (q ^ r) ^ (r - j)) :
      p ^ r ∣ (q ^ r) ^ (r - j) := by
    have hpos : 0 < r - j := by
      by_contra! hn
      simp [show r - j = 0 by omega, hprime.not_dvd_one] at h
    have hbase := hprime.dvd_of_dvd_pow (hprime.dvd_of_dvd_pow h)
    exact (pow_dvd_pow_of_dvd hbase r).trans (by
      simpa only [pow_one] using pow_dvd_pow (q ^ r) (show 1 ≤ r - j by omega))
  rcases hprime.dvd_mul.mp hdvd with h | h
  · rcases hprime.dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_right (hB (h.trans hc)) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hq h) _) _
  · exact dvd_mul_of_dvd_right (hB (hprime.dvd_of_dvd_pow
      (hprime.dvd_of_dvd_pow h))) _

private theorem odd_binomial (r X Y d : ℕ) (h : d * Y ≤ X) :
    (X - d * Y) ^ r +
        ∑ j ∈ (range (r + 1)).filter Odd,
          (2 * r.choose j * d ^ j) * X ^ (r - j) * Y ^ j =
      (X + d * Y) ^ r := by
  zify [h]
  rw [← eq_sub_iff_add_eq']
  let x : ℤ := X
  let y : ℤ := d * (Y : ℤ)
  calc
    _ = ∑ j ∈ range (r + 1),
        (y ^ j * x ^ (r - j) * (r.choose j : ℤ) -
          (-y) ^ j * x ^ (r - j) * (r.choose j : ℤ)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : Odd j
      · simp [hj, hj.neg_pow, x, y, mul_pow]
        ring
      · have he : Even j := Nat.not_odd_iff_even.mp hj
        simp [hj, he.neg_pow]
    _ = _ := by
      rw [sum_sub_distrib, ← add_pow, ← add_pow, add_comm y x, add_comm (-y) x,
        ← sub_eq_add_neg]

private theorem odd_range (r : ℕ) :
    (range (r + 1)).filter Odd =
      (range ((r + 1) / 2)).image (fun i => 2 * i + 1) := by
  ext j
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hj, i, hi⟩
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by omega, ⟨i, by omega⟩⟩

/-- A binomial decomposition with distinct exponent-coefficient pairs gives
powerful summands with arbitrarily large total. -/
private theorem exists_of_coefficients {r d : ℕ} (hr : 1 ≤ r) (hd : 0 < d)
    (T : Finset (ℕ × ℕ)) (hne : T.Nonempty) (hcard : T.card + 1 = r - 2)
    (hT : ∀ a ∈ T, 0 < a.1 ∧ a.1 ≤ r ∧ 0 < a.2)
    (hsum : ∀ X Y : ℕ, d * Y ≤ X →
      (X - d * Y) ^ r + ∑ a ∈ T, a.2 * X ^ (r - a.1) * Y ^ a.1 = (X + d * Y) ^ r)
    (K : ℕ) : ∃ S ∈ _root_.Erdos939.Erdos939Sums r, K < ∑ s ∈ S, s := by
  classical
  let B := (max d (T.sup Prod.snd)).factorial
  have hB : 0 < B := factorial_pos _
  have hdB : d ∣ B := dvd_factorial hd (le_max_left _ _)
  have hcB (a : ℕ × ℕ) (ha : a ∈ T) : a.2 ∣ B :=
    dvd_factorial (hT a ha).2.2 ((le_sup ha).trans (le_max_right _ _))
  obtain ⟨q, hqK, hq⟩ := exists_infinite_primes (max K (d * B ^ r + B + 2) + 1)
  have hqB : B < q := by omega
  have hqnd : ¬ q ∣ B := fun h => (not_le_of_gt hqB) (Nat.le_of_dvd hB h)
  let X := q ^ r
  let Y := B ^ r
  have hqX : q ≤ X := Nat.le_self_pow (by omega) q
  have hXY : d * Y + 1 < X := by
    dsimp [Y]
    omega
  let base := (X - d * Y) ^ r
  let term (a : ℕ × ℕ) := a.2 * X ^ (r - a.1) * Y ^ a.1
  have hX : 0 < X := pow_pos hq.pos _
  have hY : 0 < Y := pow_pos hB _
  have hpos (a : ℕ × ℕ) (ha : a ∈ T) : 0 < term a :=
    Nat.mul_pos (Nat.mul_pos (hT a ha).2.2 (pow_pos hX _)) (pow_pos hY _)
  have hv (a : ℕ × ℕ) (ha : a ∈ T) : (term a).factorization q = r * (r - a.1) := by
    have hnc : ¬ q ∣ a.2 := fun h => hqnd (h.trans (hcB a ha))
    have hc0 := Nat.factorization_eq_zero_of_not_dvd hnc
    have hB0 := Nat.factorization_eq_zero_of_not_dvd hqnd
    unfold term X Y
    rw [Nat.factorization_mul (Nat.mul_ne_zero (hT a ha).2.2.ne' (pow_ne_zero _ hX.ne'))
        (pow_ne_zero _ hY.ne'),
      Nat.factorization_mul (hT a ha).2.2.ne' (pow_ne_zero _ hX.ne'),
      Finsupp.add_apply, Finsupp.add_apply, hc0, ← pow_mul, Nat.factorization_pow_self hq,
      ← pow_mul, Nat.factorization_pow, Finsupp.smul_apply, hB0]
    simp
  have hinj : Set.InjOn term (↑T : Set (ℕ × ℕ)) := by
    intro a ha b hb heq
    have hval := (hv a ha).symm.trans ((congrArg (fun n : ℕ => n.factorization q) heq).trans (hv b hb))
    have hsub := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) hval
    have hj : a.1 = b.1 := by have := (hT a ha).2.1; have := (hT b hb).2.1; omega
    have hc : a.2 = b.2 := by
      unfold term at heq
      rw [← hj] at heq
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hX _)
        (Nat.eq_of_mul_eq_mul_right (pow_pos hY _) heq)
    exact Prod.ext hj hc
  have hbase : 1 < base :=
    one_lt_pow₀ (by omega : 1 < X - d * Y) (by omega)
  have hcop (a : ℕ × ℕ) (ha : a ∈ T) : Nat.Coprime base (term a) := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpa
    have hdiff : p ∣ X - d * Y := hp.dvd_of_dvd_pow hpb
    have hB_not (hpq : p ∣ q) : ¬ p ∣ B := by
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp hpq]
    have hterm : p ∣ q ∨ p ∣ B := by
      rcases hp.dvd_mul.mp hpa with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inr (h.trans (hcB a ha))
        · exact Or.inl (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
      · exact Or.inr (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
    have hdecomp : X - d * Y + d * Y = X := Nat.sub_add_cancel (by omega)
    have hscaled (h : p ∣ B) : p ∣ d * Y :=
      dvd_mul_of_dvd_right (h.trans (dvd_pow_self _ (by omega))) d
    rcases hterm with h | h
    · have hXdiv : p ∣ X := h.trans (dvd_pow_self _ (by omega))
      have hdy : p ∣ d * Y := (Nat.dvd_add_iff_right hdiff).mpr (by
        rw [hdecomp]
        exact hXdiv)
      exact hB_not h ((hp.dvd_mul.mp hdy).elim (fun h' => h'.trans hdB)
        (fun h' => hp.dvd_of_dvd_pow h'))
    · have hXdiv : p ∣ X := by
        simpa only [hdecomp] using Nat.dvd_add hdiff (hscaled h)
      exact hB_not (hp.dvd_of_dvd_pow hXdiv) h
  have hnot : base ∉ T.image term := by
    intro h
    obtain ⟨a, ha, heq⟩ := mem_image.mp h
    have hh := hcop a ha
    rw [heq, Nat.coprime_self] at hh
    omega
  let S := insert base (T.image term)
  have htotal : ∑ s ∈ S, s = (X + d * Y) ^ r := by
    rw [sum_insert hnot, sum_image hinj]
    exact hsum X Y (by omega)
  refine ⟨S, ⟨?_, ?_, htotal.symm ▸ full_pow r (X + d * Y), ?_⟩, ?_⟩
  · rw [card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]
    exact hcard
  · obtain ⟨a, ha⟩ := hne
    have hb : S.gcd id ∣ base := gcd_dvd (mem_insert_self ..)
    have ht : S.gcd id ∣ term a := gcd_dvd (mem_insert_of_mem (mem_image_of_mem _ ha))
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hb ht).trans (dvd_of_eq (hcop a ha)))
  · intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact ⟨by omega, full_pow r (X - d * Y)⟩
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      exact ⟨hpos a ha, full_term (hT a ha).1 (hcB a ha)⟩
  · rw [htotal]
    exact (show K < X + d * Y by omega).trans_le (Nat.le_self_pow (by omega) _)

/-- The coefficient at exponent one can be split into enough distinct positive
coefficients to obtain exactly `r - 2` summands. -/
private theorem exists_coefficients (r : ℕ) (hr : 6 ≤ r) :
    ∃ T : Finset (ℕ × ℕ), T.Nonempty ∧ T.card + 1 = r - 2 ∧
      (∀ a ∈ T, 0 < a.1 ∧ a.1 ≤ r ∧ 0 < a.2) ∧
      ∀ X Y : ℕ, r ^ 2 * Y ≤ X →
        (X - r ^ 2 * Y) ^ r + ∑ a ∈ T, a.2 * X ^ (r - a.1) * Y ^ a.1 =
          (X + r ^ 2 * Y) ^ r := by
  classical
  let L := (r + 1) / 2
  let t := r - 2 - L
  have ht : 1 ≤ t := by dsimp [t, L]; omega
  have htr : t ≤ r := by dsimp [t]; omega
  let d := r ^ 2
  let C := 2 * r * d
  let s := ∑ i ∈ range (t - 1), (i + 1)
  have hs : s ≤ t * t := by
    calc
      s ≤ ∑ _i ∈ range (t - 1), t := by
        apply sum_le_sum
        intro i hi
        have := mem_range.mp hi
        omega
      _ ≤ t * t := by
        simpa using Nat.mul_le_mul_right t (Nat.sub_le t 1)
  have hC : s + t < C := by
    have hrr : t * t ≤ r * r := Nat.mul_le_mul htr htr
    have hsq : r ≤ r * r := Nat.le_mul_of_pos_left r (by omega)
    have hmul : 2 * (r * r) < (2 * r) * (r * r) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    dsimp [C, d]
    rw [pow_two]
    omega
  let first (i : ℕ) : ℕ × ℕ := (1, i + 1)
  let last : ℕ × ℕ := (1, C - s)
  let rest (i : ℕ) : ℕ × ℕ :=
    (2 * i + 3, 2 * r.choose (2 * i + 3) * d ^ (2 * i + 3))
  let A := (range (t - 1)).image first
  let D := (range (L - 1)).image rest
  have hiA : Function.Injective first := by
    intro i j h
    have := congrArg Prod.snd h
    change i + 1 = j + 1 at this
    omega
  have hiD : Function.Injective rest := by
    intro i j h
    have := congrArg Prod.fst h
    change 2 * i + 3 = 2 * j + 3 at this
    omega
  have hl : last ∉ A := by
    rintro ha
    obtain ⟨i, hi, heq⟩ := mem_image.mp ha
    have := mem_range.mp hi
    have he := congrArg Prod.snd heq
    change i + 1 = C - s at he
    omega
  have hdisj : Disjoint (insert last A) D := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    rcases mem_insert.mp ha with he | he
    · have hh := congrArg Prod.fst he
      change 2 * j + 3 = 1 at hh
      omega
    · obtain ⟨i, _, h⟩ := mem_image.mp he
      have hh := congrArg Prod.fst h
      change 1 = 2 * j + 3 at hh
      omega
  refine ⟨insert last A ∪ D, ⟨last, mem_union_left _ (mem_insert_self ..)⟩, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdisj, card_insert_of_notMem hl,
      card_image_of_injective _ hiA, card_image_of_injective _ hiD, card_range, card_range]
    dsimp [t, L]
    omega
  · intro a ha
    rcases mem_union.mp ha with ha | ha
    · rcases mem_insert.mp ha with rfl | ha
      · exact ⟨by simp [last], by simp [last]; omega, by change 0 < C - s; omega⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        simp [first]
        omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have hle : 2 * i + 3 ≤ r := by
        have := mem_range.mp hi
        dsimp [L] at this
        omega
      have hc := choose_pos hle
      exact ⟨by simp [rest], hle, by dsimp [rest, d]; positivity⟩
  · intro X Y hXY
    have hL : L = (L - 1) + 1 := by dsimp [L]; omega
    have hodd := odd_binomial r X Y d hXY
    rw [odd_range, sum_image (by
      intro i _ j _ h
      change 2 * i + 1 = 2 * j + 1 at h
      omega)] at hodd
    change _ + ∑ i ∈ range L, _ = _ at hodd
    rw [hL, sum_range_succ'] at hodd
    rw [sum_union hdisj, sum_insert hl, sum_image hiA.injOn, sum_image hiD.injOn]
    have hsplit :
        (C - s) * X ^ (r - 1) * Y ^ 1 +
            ∑ i ∈ range (t - 1), (i + 1) * X ^ (r - 1) * Y ^ 1 =
          C * X ^ (r - 1) * Y ^ 1 := by
      rw [← sum_mul, ← sum_mul]
      change (C - s) * X ^ (r - 1) * Y ^ 1 + s * X ^ (r - 1) * Y ^ 1 = _
      rw [← add_mul, ← add_mul, Nat.sub_add_cancel (by omega)]
    simp only [first, last, rest]
    rw [hsplit]
    convert hodd using 2
    simp only [C, Nat.mul_zero, zero_add, Nat.choose_one_right, pow_one]
    rw [add_comm]
    congr 1

open _root_.Erdos939 (Erdos939Sums)

/-- For every exponent at least six, the sums of the witnesses are unbounded. -/
theorem exists_sum_gt (r : ℕ) (hr : 6 ≤ r) (K : ℕ) :
    ∃ S ∈ Erdos939Sums r, K < ∑ s ∈ S, s := by
  obtain ⟨T, hne, hcard, hT, hsum⟩ := exists_coefficients r hr
  exact exists_of_coefficients (by omega) (by positivity : 0 < r ^ 2)
    T hne hcard hT hsum K

/-- For every exponent at least six there are infinitely many witness sets. -/
theorem infinite_of_six_le (r : ℕ) (hr : 6 ≤ r) : (Erdos939Sums r).Infinite := by
  intro hf
  obtain ⟨K, hK⟩ := (hf.image (fun S : Finset ℕ => ∑ s ∈ S, s)).bddAbove
  obtain ⟨S, hS, hgt⟩ := exists_sum_gt r hr K
  exact (not_le_of_gt hgt) (hK ⟨S, hS, rfl⟩)

private theorem full_mul {r a b : ℕ} (ha : r.Full a) (hb : r.Full b) : r.Full (a * b) := by
  intro p hp
  obtain ⟨hp, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hp.dvd_mul.mp hdiv with h | h
  · have hn : a ≠ 0 := fun he => hne (by simp [he])
    exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)) b
  · have hn : b ≠ 0 := fun he => hne (by simp [he])
    exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)) a

/-- Cambie's three summands give a witness at exponent five. -/
theorem five_nonempty : (Erdos939Sums 5).Nonempty := by
  let a : ℕ := 2 ^ 8 * 3 ^ 10 * 5 ^ 7
  let b : ℕ := 2 ^ 12 * 23 ^ 6
  let c : ℕ := 11 ^ 5 * 13 ^ 5
  let S : Finset ℕ := {a, b, c}
  have ha : a ≠ b := by norm_num [a, b]
  have hac : a ≠ c := by norm_num [a, c]
  have hbc : b ≠ c := by norm_num [b, c]
  have hp (x e : ℕ) (he : 5 ≤ e) : (5 : ℕ).Full (x ^ e) :=
    full_of_le_full 5 _ he (full_pow e x)
  refine ⟨S, ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [S, ha, hac, hbc]
  · have hb : S.gcd id ∣ b := gcd_dvd (mem_insert_of_mem (mem_insert_self ..))
    have hc : S.gcd id ∣ c :=
      gcd_dvd (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hcop : Nat.Coprime b c := by decide
    exact Nat.dvd_one.mp ((Nat.dvd_gcd hb hc).trans (dvd_of_eq hcop))
  · have hsum : a + (b + c) = 3 ^ 7 * 61 ^ 5 := by norm_num [a, b, c]
    have hsumS : ∑ s ∈ S, s = a + (b + c) := by
      simp [S, ha, hac, hbc]
    rw [hsumS, hsum]
    exact full_mul (hp 3 7 (by decide)) (full_pow 5 61)
  · intro n hn
    simp only [S, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact ⟨by norm_num [a], full_mul (full_mul (hp 2 8 (by decide)) (hp 3 10 (by decide)))
        (hp 5 7 (by decide))⟩
    · exact ⟨by norm_num [b], full_mul (hp 2 12 (by decide)) (hp 23 6 (by decide))⟩
    · exact ⟨by norm_num [c], full_mul (full_pow 5 11) (full_pow 5 13)⟩

/-- The existence question for all exponents reduces to the case `r = 4`. -/
theorem existence_iff_four :
    (∀ r ≥ 4, (Erdos939Sums r).Nonempty) ↔ (Erdos939Sums 4).Nonempty := by
  refine ⟨fun h => h 4 le_rfl, ?_⟩
  intro h r hr
  rcases show r = 4 ∨ r = 5 ∨ 6 ≤ r by omega with rfl | rfl | h6
  · exact h
  · exact five_nonempty
  · exact (infinite_of_six_le r h6).nonempty

end ErdosSwarm.Erdos939
