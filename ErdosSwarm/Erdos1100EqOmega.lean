import FormalConjectures.ErdosProblems.«1100»

/-!
# Erdős #1100: `τ⊥(n) = ω(n)` for some squarefree `n` with `ω(n) = k`, for every `k`

`τ⊥(n)` counts the pairs of consecutive divisors of `n` that are coprime. Erdős and Hall note
equality `τ⊥(n) = ω(n)` when `n = p₁ ⋯ p_k` with `pᵢ > p₁ ⋯ p_{i-1}`. Here such `n` are built by
induction, adding each time a prime larger than the product so far. The bound `ω(n) ≤ τ⊥(n)` is
the upstream `erdos_1100.variants.omega_le`. For the other direction, the larger member of a
coprime pair of consecutive divisors of such `n` is prime, so the pairs inject into the prime
factors of `n`.
-/

open scoped ArithmeticFunction.omega

namespace ErdosSwarm.Erdos1100

open _root_.Erdos1100

/-- Every prime factor `p` of `n` exceeds every divisor of `n` whose prime factors are all
smaller than `p`. For squarefree `n` this says `p` exceeds the product of the smaller prime
factors of `n`. -/
def Spread (n : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∀ e, e ∣ n → (∀ q, q.Prime → q ∣ e → q < p) → e < p

/-- For every `k` there is a squarefree `n` with `ω(n) = k` and the spread property. -/
theorem exists_spread (k : ℕ) : ∃ n, 0 < n ∧ Squarefree n ∧ ω n = k ∧ Spread n := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, squarefree_one, by simp, fun p hp hpn => ?_⟩
    exact absurd (Nat.le_of_dvd one_pos hpn) (by have := hp.two_le; omega)
  | succ k ih =>
    obtain ⟨n, hn0, hsq, hω, hS⟩ := ih
    obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
    have hcop : Nat.Coprime n p :=
      Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (Nat.not_dvd_of_pos_of_lt hn0 (by omega)))
    refine ⟨n * p, Nat.mul_pos hn0 hp.pos, Nat.squarefree_mul_iff.mpr ⟨hcop, hsq, hp.squarefree⟩,
      ?_, ?_⟩
    · rw [ArithmeticFunction.cardDistinctFactors_mul hcop, hω,
        ArithmeticFunction.cardDistinctFactors_apply_prime hp]
    · intro q hq hqn e he hlt
      have hq' : q ∣ n ∨ q = p := by
        rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
        · exact Or.inl h
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      have hqp : q ≤ p := by
        rcases hq' with h | h
        · have := Nat.le_of_dvd hn0 h; omega
        · omega
      have hpe : ¬ p ∣ e := fun h => absurd (hlt p hp h) (by omega)
      have hen : e ∣ n :=
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe)).dvd_of_dvd_mul_right he
      rcases hq' with h | h
      · exact hS q hq h e hen hlt
      · have := Nat.le_of_dvd hn0 hen; omega

/-- If `d < d'` are coprime divisors of a spread `n` with no divisor strictly between them,
then `d'` is prime. -/
theorem prime_of_coprime_consecutive {n : ℕ} (hn : 0 < n) (hS : Spread n) {d d' : ℕ}
    (hd : d ∣ n) (hd' : d' ∣ n) (hlt : d < d') (hcop : Nat.Coprime d d')
    (hgap : ∀ e, e ∣ n → d < e → d' ≤ e) : d'.Prime := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hd'0 : 0 < d' := by omega
  have hne : d'.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨hq, hqd', -⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hne)
  set q := d'.primeFactors.max' hne
  have hqn : q ∣ n := hqd'.trans hd'
  have hle : ∀ r, r.Prime → r ∣ d' → r ≤ q := fun r hr hrd =>
    Finset.le_max' _ r (Nat.mem_primeFactors.mpr ⟨hr, hrd, hd'0.ne'⟩)
  have hdq : ∀ r, r.Prime → r ∣ d → r < q := by
    intro r hr hrd
    by_contra hcon
    rcases (not_lt.mp hcon).lt_or_eq with h | h
    · have h1 : d' < r :=
        hS r hr (hrd.trans hd) d' hd' fun s hs hsd => (hle s hs hsd).trans_lt h
      have h2 : r ≤ d := Nat.le_of_dvd hd0 hrd
      omega
    · have h1 : r ∣ Nat.gcd d d' := Nat.dvd_gcd hrd (h ▸ hqd')
      rw [hcop.gcd_eq_one] at h1
      exact hr.ne_one (Nat.dvd_one.mp h1)
  have h3 : d < q := hS q hq hqn d hd hdq
  have h4 : q ≤ d' := Nat.le_of_dvd hd'0 hqd'
  have h5 : d' ≤ q := hgap q hqn h3
  rw [le_antisymm h5 h4]
  exact hq

/-- For spread `n`, `τ⊥(n) ≤ ω(n)`: the larger divisor of each coprime consecutive pair is a
prime factor of `n`, and distinct pairs give distinct larger divisors. -/
theorem tauPerp_le_omega {n : ℕ} (hn : 0 < n) (hS : Spread n) : tauPerp n ≤ ω n := by
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  have hω : ω n = n.primeFactors.card := by
    rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
    rfl
  rw [hω]
  let S := Finset.univ.filter fun i : Fin (n.divisors.card - 1) ↦
    Nat.Coprime (Nat.nth (· ∣ n) i) (Nat.nth (· ∣ n) ((i : ℕ) + 1))
  show S.card ≤ _
  refine Finset.card_le_card_of_injOn (fun i => Nat.nth (· ∣ n) ((i : ℕ) + 1)) ?_ ?_
  · intro i hi
    have hcop := (Finset.mem_filter.mp hi).2
    have hi1 : (i : ℕ) + 1 < hf.toFinset.card := by have := i.isLt; omega
    have hi0 : (i : ℕ) < hf.toFinset.card := by omega
    have hd : Nat.nth (· ∣ n) i ∣ n := Nat.nth_mem_of_lt_card hf hi0
    have hd' : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := Nat.nth_mem_of_lt_card hf hi1
    have hlt : Nat.nth (· ∣ n) i < Nat.nth (· ∣ n) ((i : ℕ) + 1) :=
      Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self _) hi1
    have hgap : ∀ e, e ∣ n → Nat.nth (· ∣ n) i < e → Nat.nth (· ∣ n) ((i : ℕ) + 1) ≤ e := by
      intro e he hde
      have hc : Nat.count (· ∣ n) e < hf.toFinset.card := Nat.count_lt_card hf he
      have hne : Nat.nth (· ∣ n) (Nat.count (· ∣ n) e) = e := Nat.nth_count (p := (· ∣ n)) he
      rcases lt_or_ge (Nat.count (· ∣ n) e) ((i : ℕ) + 1) with h | h
      · exfalso
        rcases (Nat.lt_succ_iff.mp h).lt_or_eq with h' | h'
        · have := Nat.nth_lt_nth_of_lt_card hf h' hi0
          omega
        · rw [h'] at hne
          omega
      · rcases h.lt_or_eq with h' | h'
        · have := Nat.nth_lt_nth_of_lt_card hf h' hc
          omega
        · rw [← h'] at hne
          omega
    exact Nat.mem_primeFactors.mpr
      ⟨prime_of_coprime_consecutive hn hS hd hd' hlt hcop hgap, hd', hn.ne'⟩
  · intro i _ j _ hij
    simp only at hij
    have hi := i.isLt
    have hj := j.isLt
    by_contra hne
    have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · have := Nat.nth_lt_nth_of_lt_card hf (show (i : ℕ) + 1 < j + 1 by omega)
        (show (j : ℕ) + 1 < hf.toFinset.card by omega)
      omega
    · have := Nat.nth_lt_nth_of_lt_card hf (show (j : ℕ) + 1 < i + 1 by omega)
        (show (i : ℕ) + 1 < hf.toFinset.card by omega)
      omega

/-- Erdős–Hall: for every `k` some squarefree `n` with `ω(n) = k` has `τ⊥(n) = k`. -/
theorem eq_omega (k : ℕ) : ∃ n : ℕ, Squarefree n ∧ ω n = k ∧ tauPerp n = k := by
  obtain ⟨n, hn, hsq, hω, hS⟩ := exists_spread k
  refine ⟨n, hsq, hω, ?_⟩
  rw [← hω]
  exact le_antisymm (tauPerp_le_omega hn hS) (erdos_1100.variants.omega_le n hn)

end ErdosSwarm.Erdos1100
