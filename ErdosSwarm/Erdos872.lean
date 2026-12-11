import FormalConjectures.ErdosProblems.«872»

/-!
# Erdős #872 `variants.prime_question`: a maximal primitive subset of `{2, …, n}` has at least
`π(n)` elements

FC `Erdos872.erdos_872.variants.prime_question` states that every maximal primitive
`A ⊆ {2, …, n}` (no element divides another) has at least as many elements as there are primes in
`{2, …, n}`. The argument is the one in FC's docstring (old-bielefelder, May 2026; also
Elsakhawy 2023, Theorem 2.3(i)).

* For a prime `q ≤ n` let `Q = q ^ log_q n` be the largest power of `q` that is `≤ n`. Then
  `n < q · Q ≤ Q · Q` (`lt_topPow_mul_self`).
* Maximality gives an `a ∈ A` comparable with `Q`, that is `a ∣ Q` or `Q ∣ a`
  (`exists_comparable`).
* No `a ∈ A` is comparable with the top powers `Q`, `R` of two different primes `q ≠ r`
  (`not_comparable_two`). If `a ∣ Q` then the least prime factor of `a` is `q`, which divides
  neither `R` nor any divisor of `R`, and `r ∣ R ∣ a ∣ Q` is impossible as well. If `Q ∣ a` and
  `R ∣ a`, then `Q · R ∣ a ≤ n`, while `n · n < (Q · Q) · (R · R)` gives `n < Q · R`.
* So choosing a comparable `a` for each prime is injective, and `π(n) ≤ |A|`.
-/

namespace ErdosSwarm.Erdos872

/-- The largest power of `q` that is at most `n`. -/
def topPow (q n : ℕ) : ℕ := q ^ Nat.log q n

theorem topPow_le {q n : ℕ} (hn : n ≠ 0) : topPow q n ≤ n := Nat.pow_log_le_self q hn

/-- For a prime `q ≤ n`, `q ≤ topPow q n`. -/
theorem le_topPow {q n : ℕ} (hq : q.Prime) (hqn : q ≤ n) : q ≤ topPow q n := by
  have h1 : 1 ≤ Nat.log q n := Nat.log_pos hq.one_lt hqn
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ Nat.log q n := Nat.pow_le_pow_right hq.pos h1

/-- For a prime `q ≤ n`, `n < topPow q n * topPow q n`. -/
theorem lt_topPow_mul_self {q n : ℕ} (hq : q.Prime) (hqn : q ≤ n) :
    n < topPow q n * topPow q n := by
  have h1 : n < q ^ (Nat.log q n).succ := Nat.lt_pow_succ_log_self hq.one_lt n
  have h2 : q ^ (Nat.log q n).succ = q * topPow q n := by
    rw [topPow, pow_succ, mul_comm]
  calc n < q * topPow q n := h2 ▸ h1
    _ ≤ topPow q n * topPow q n := Nat.mul_le_mul_right _ (le_topPow hq hqn)

/-- `a` and `m` are comparable under divisibility. -/
def Comparable (a m : ℕ) : Prop := a ∣ m ∨ m ∣ a

/-- In a maximal primitive `A`, every `m ∈ {2, …, n}` is comparable with some `a ∈ A`. -/
theorem exists_comparable {n : ℕ} {A : Finset ℕ} (hA : Maximal (_root_.Erdos872.IsPrimitive n) A) {m : ℕ}
    (hm : m ∈ Finset.Icc 2 n) : ∃ a ∈ A, Comparable a m := by
  by_cases hmA : m ∈ A
  · exact ⟨m, hmA, Or.inl dvd_rfl⟩
  by_contra hcon
  push Not at hcon
  have hprim : _root_.Erdos872.IsPrimitive n (insert m A) := by
    refine ⟨Finset.insert_subset hm hA.1.1, ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact fun h => hcon b hb (Or.inr h)
    · exact fun h => hcon a ha (Or.inl h)
    · exact hA.1.2 a ha b hb hab
  exact hmA (hA.2 hprim (Finset.subset_insert m A) (Finset.mem_insert_self m A))

/-- No `a` with `2 ≤ a ≤ n` is comparable with the top powers of two different primes `≤ n`. -/
theorem not_comparable_two {n q r a : ℕ} (hq : q.Prime) (hr : r.Prime) (hqn : q ≤ n)
    (hrn : r ≤ n) (hqr : q ≠ r) (ha2 : 2 ≤ a) (han : a ≤ n)
    (hQ : Comparable a (topPow q n)) (hR : Comparable a (topPow r n)) : False := by
  have hlq : 1 ≤ Nat.log q n := Nat.log_pos hq.one_lt hqn
  have hlr : 1 ≤ Nat.log r n := Nat.log_pos hr.one_lt hrn
  have hqQ : q ∣ topPow q n := dvd_pow_self q (by omega)
  have hrR : r ∣ topPow r n := dvd_pow_self r (by omega)
  -- a prime dividing a power of `q` is `q`
  have eq_q : ∀ p : ℕ, p.Prime → p ∣ topPow q n → p = q := fun p hp h =>
    (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)
  have eq_r : ∀ p : ℕ, p.Prime → p ∣ topPow r n → p = r := fun p hp h =>
    (Nat.prime_dvd_prime_iff_eq hp hr).1 (hp.dvd_of_dvd_pow h)
  have hmin : (Nat.minFac a).Prime := Nat.minFac_prime (by omega)
  have hmina : Nat.minFac a ∣ a := Nat.minFac_dvd a
  rcases hQ with hQ | hQ <;> rcases hR with hR | hR
  · exact hqr ((eq_q _ hmin (hmina.trans hQ)).symm.trans (eq_r _ hmin (hmina.trans hR)))
  · exact hqr (eq_q r hr (hrR.trans (hR.trans hQ))).symm
  · exact hqr (eq_r q hq (hqQ.trans (hQ.trans hR)))
  · have hcop : Nat.Coprime (topPow q n) (topPow r n) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hr).2 hqr)
    have hdvd : topPow q n * topPow r n ∣ a := hcop.mul_dvd_of_dvd_of_dvd hQ hR
    have hle : topPow q n * topPow r n ≤ n := (Nat.le_of_dvd (by omega) hdvd).trans han
    have h1 := lt_topPow_mul_self hq hqn
    have h2 := lt_topPow_mul_self hr hrn
    have h3 : n * n < (topPow q n * topPow r n) * (topPow q n * topPow r n) := by
      calc n * n < (topPow q n * topPow q n) * (topPow r n * topPow r n) :=
            Nat.mul_lt_mul'' h1 h2
        _ = (topPow q n * topPow r n) * (topPow q n * topPow r n) := by ring
    exact absurd (Nat.mul_self_lt_mul_self_iff.1 h3) (not_lt.2 hle)

/-- Erdős #872 `variants.prime_question`. -/
theorem prime_question : type_of% @_root_.Erdos872.erdos_872.variants.prime_question := by
  intro n hn A hA
  classical
  have hex : ∀ q ∈ (Finset.Icc 2 n).filter Nat.Prime, ∃ a ∈ A, Comparable a (topPow q n) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    refine exists_comparable hA ?_
    rw [Finset.mem_Icc]
    exact ⟨hq.1.1.trans (le_topPow hq.2 hq.1.2), topPow_le (by omega)⟩
  choose! f hfA hfc using hex
  refine Finset.card_le_card_of_injOn f (fun q hq => hfA q hq) ?_
  intro q hq r hr hqr
  by_contra hne
  have hq' := Finset.mem_coe.1 hq
  have hr' := Finset.mem_coe.1 hr
  rw [Finset.mem_filter, Finset.mem_Icc] at hq' hr'
  have haA := hA.1.1 (hfA q (Finset.mem_coe.1 hq))
  rw [Finset.mem_Icc] at haA
  have hc := hfc r (Finset.mem_coe.1 hr)
  rw [← hqr] at hc
  exact not_comparable_two hq'.2 hr'.2 hq'.1.2 hr'.1.2 hne haA.1 haA.2 (hfc q (Finset.mem_coe.1 hq)) hc

end ErdosSwarm.Erdos872
