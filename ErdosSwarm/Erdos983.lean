import FormalConjectures.ErdosProblems.«983»

/-!
# Erdős Problem 983: the Erdős–Straus upper bound `f(π(n)+1, n) ≤ 2π(√n)+1`

We prove `Erdos983.erdos_983.variants.upper_bound`.

Write `s = π(⌊√n⌋)`. If `π(n) ≤ 2s+1`, the bound follows from the trivial `f(k,n) ≤ π(n)`.
Otherwise take `r = 2s+1`. Every `a ≤ n` has at most one prime factor `q > √n`. Let `S₀` be the
primes `≤ √n`, `m` the number of `S₀`-smooth elements of `A` and `c_q = #{a ∈ A : q ∣ a}` for
the primes `√n < q ≤ n`; then `m + ∑ c_q = |A| = π(n)+1`. Choose `T`: `s+1` primes with
`c_q ≥ 2` if there are that many, else all of them and primes with `c_q = 1` up to `s+1`
(`exists_heavy_subfamily`). Every element counted in `m + ∑_{q ∈ T} c_q ≥ 2s+2` is
`S₀ ∪ T`-smooth, and `S₀ ∪ T` is padded with further primes to exactly `2s+1` primes.
-/

namespace ErdosSwarm.Erdos983

open Finset

/-- Choose at most `t` members of `L` whose classes are large: either all of `L`'s total mass,
twice `t`, or the total mass minus `|L| - t`. -/
theorem exists_heavy_subfamily (L : Finset ℕ) (F : ℕ → Finset ℕ) (t : ℕ) :
    ∃ T ⊆ L, T.card ≤ t ∧
      min (∑ q ∈ L, (F q).card) (min (2 * t) (∑ q ∈ L, (F q).card + t - L.card)) ≤
        ∑ q ∈ T, (F q).card := by
  classical
  set P := L.filter (fun q => 2 ≤ (F q).card) with hPdef
  set Q := L.filter (fun q => ¬ 2 ≤ (F q).card) with hQdef
  set O := Q.filter (fun q => (F q).card = 1) with hOdef
  have hPQ : P.card + Q.card = L.card := card_filter_add_card_filter_not _
  have hOQ : O.card ≤ Q.card := card_filter_le _ _
  have hPsub : P ⊆ L := filter_subset _ _
  have hOsub : O ⊆ L := (filter_subset _ _).trans (filter_subset _ _)
  have hdisj : Disjoint P O := by
    rw [disjoint_left]
    intro q hqP hqO
    have h1 := (mem_filter.mp hqP).2
    have h2 := (mem_filter.mp (mem_filter.mp hqO).1).2
    exact h2 h1
  have hsumO : ∀ O' ⊆ O, ∑ q ∈ O', (F q).card = O'.card := by
    intro O' hO'
    rw [sum_const_nat (m := 1) (fun q hq => (mem_filter.mp (hO' hq)).2), mul_one]
  have hsumL : ∑ q ∈ L, (F q).card = ∑ q ∈ P, (F q).card + O.card := by
    rw [← sum_filter_add_sum_filter_not L (fun q => 2 ≤ (F q).card)]
    congr 1
    rw [← sum_filter_add_sum_filter_not Q (fun q => (F q).card = 1), hsumO O le_rfl]
    have : ∑ q ∈ Q.filter (fun q => ¬ (F q).card = 1), (F q).card = 0 := by
      refine sum_eq_zero fun q hq => ?_
      have h1 := (mem_filter.mp hq).2
      have h2 := (mem_filter.mp (mem_filter.mp hq).1).2
      omega
    rw [this, add_zero]
  by_cases hP : t ≤ P.card
  · obtain ⟨T, hTP, hTc⟩ := exists_subset_card_eq hP
    refine ⟨T, hTP.trans hPsub, hTc.le, ?_⟩
    have : T.card • 2 ≤ ∑ q ∈ T, (F q).card :=
      card_nsmul_le_sum _ _ _ fun q hq => (mem_filter.mp (hTP hq)).2
    rw [smul_eq_mul, hTc] at this
    omega
  · push Not at hP
    by_cases hO : t - P.card ≤ O.card
    · obtain ⟨O', hO'O, hO'c⟩ := exists_subset_card_eq hO
      have hd' : Disjoint P O' := disjoint_of_subset_right hO'O hdisj
      refine ⟨P ∪ O', union_subset hPsub (hO'O.trans hOsub), ?_, ?_⟩
      · rw [card_union_of_disjoint hd']
        omega
      · rw [sum_union hd', hsumO O' hO'O, hsumL]
        omega
    · push Not at hO
      refine ⟨P ∪ O, union_subset hPsub hOsub, ?_, ?_⟩
      · rw [card_union_of_disjoint hdisj]
        omega
      · rw [sum_union hdisj, hsumO O le_rfl, hsumL]
        omega

/-- A finite set of primes extends to a set of exactly `r ≥ |S'|` primes. -/
theorem exists_primes_superset (S' : Finset ℕ) (hS' : ∀ p ∈ S', p.Prime) {r : ℕ}
    (hr : S'.card ≤ r) : ∃ S : Finset ℕ, S' ⊆ S ∧ S.card = r ∧ ∀ p ∈ S, p.Prime := by
  classical
  have hinf : ({p : ℕ | p.Prime} \ (S' : Set ℕ)).Infinite :=
    Nat.infinite_setOfPred_prime.sdiff S'.finite_toSet
  obtain ⟨X, hX, hXc⟩ := hinf.exists_subset_card_eq (r - S'.card)
  have hd : Disjoint S' X := by
    rw [disjoint_left]
    intro p hp hpX
    exact (hX hpX).2 hp
  refine ⟨S' ∪ X, subset_union_left, ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hXc]
    omega
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hS' p hp
    · exact (hX hp).1

/-- Two prime factors above `√n` of a positive `a ≤ n` are equal. -/
theorem eq_of_large_prime_dvd {n a p q : ℕ} (ha : a ≤ n) (ha0 : 0 < a) (hp : p.Prime)
    (hq : q.Prime) (hpa : p ∣ a) (hqa : q ∣ a) (hpn : Nat.sqrt n < p) (hqn : Nat.sqrt n < q) :
    p = q := by
  by_contra hne
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpq : p * q ≤ n := (Nat.le_of_dvd ha0 (hcop.mul_dvd_of_dvd_of_dvd hpa hqa)).trans ha
  have hlt := Nat.lt_succ_sqrt n
  have : Nat.succ (Nat.sqrt n) * Nat.succ (Nat.sqrt n) ≤ p * q := Nat.mul_le_mul hpn hqn
  omega

/-- The number of primes `≤ m`, as a filter of `range (m+1)`. -/
theorem card_primes_le (m : ℕ) :
    ((range (m + 1)).filter Nat.Prime).card = Nat.primeCounting m := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- **Erdős–Straus** [Er70b, p. 139, (14)]: `f(π(n)+1, n) ≤ 2π(√n)+1`. -/
theorem upper_bound (n : ℕ) :
    Erdos983.f (Nat.primeCounting n + 1) n ≤ 2 * Nat.primeCounting (Nat.sqrt n) + 1 := by
  classical
  set s := Nat.primeCounting (Nat.sqrt n) with hs
  by_cases hsmall : Nat.primeCounting n ≤ 2 * s + 1
  · exact (Erdos983.erdos_983.variants.le_primeCounting (Nat.lt_succ_self _)).trans hsmall
  push Not at hsmall
  apply Erdos983.f_le
  intro A hA hAk
  set S0 := (range (Nat.sqrt n + 1)).filter Nat.Prime with hS0
  set L := (range (n + 1)).filter (fun p => p.Prime ∧ Nat.sqrt n < p) with hL
  set F : ℕ → Finset ℕ := fun q => A.filter (fun a => q ∣ a) with hF
  have hS0card : S0.card = s := card_primes_le _
  have hsq : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
  -- the primes `≤ n` split into `S0` and `L`
  have hLcard : S0.card + L.card = Nat.primeCounting n := by
    rw [← card_primes_le n,
      ← card_filter_add_card_filter_not (s := (range (n + 1)).filter Nat.Prime)
        (fun p => p ≤ Nat.sqrt n)]
    congr 2
    · ext p; simp only [hS0, mem_filter, mem_range]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2⟩
    · ext p; simp only [hL, mem_filter, mem_range, not_le]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hApos : ∀ a ∈ A, 0 < a ∧ a ≤ n := fun a ha => by
    have := mem_Icc.mp (hA ha); omega
  -- an element of `A` divisible by a large prime is not `S0`-smooth
  have hnotsmooth : ∀ q ∈ L, ∀ a ∈ F q, ¬ ∀ p ∈ a.primeFactors, p ∈ S0 := by
    intro q hq a haq hsm
    have hqL := mem_filter.mp hq
    have haq' := mem_filter.mp haq
    have hmem : q ∈ a.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqL.2.1, haq'.2, (hApos a haq'.1).1.ne'⟩
    have := mem_filter.mp (hsm q hmem)
    have := mem_range.mp this.1
    omega
  -- the large-prime classes are disjoint
  have hdisjF : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → Disjoint (F x) (F y) := by
    intro x hx y hy hxy
    rw [disjoint_left]
    intro a hax hay
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have hax' := mem_filter.mp hax
    have hay' := (mem_filter.mp hay).2
    exact hxy (eq_of_large_prime_dvd (hApos a hax'.1).2 (hApos a hax'.1).1 hx'.2.1 hy'.2.1
      hax'.2 hay' hx'.2.2 hy'.2.2)
  -- `A` = smooth part + large-prime classes
  have hsplit : (A.filter fun a => ¬ ∀ p ∈ a.primeFactors, p ∈ S0) = L.biUnion F := by
    ext a
    simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨haA, hns⟩
      push Not at hns
      obtain ⟨p, hp, hpS0⟩ := hns
      have hp' := Nat.mem_primeFactors.mp hp
      have hpa : p ≤ a := Nat.le_of_dvd (hApos a haA).1 hp'.2.1
      have hpn : Nat.sqrt n < p := by
        by_contra h
        exact hpS0 (mem_filter.mpr ⟨mem_range.mpr (by omega), hp'.1⟩)
      exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by have := (hApos a haA).2; omega), hp'.1, hpn⟩,
        mem_filter.mpr ⟨haA, hp'.2.1⟩⟩
    · rintro ⟨q, hq, haq⟩
      exact ⟨(mem_filter.mp haq).1, hnotsmooth q hq a haq⟩
  have hAsplit : A.card = Erdos983.numSmooth A S0 + ∑ q ∈ L, (F q).card := by
    rw [Erdos983.numSmooth, ← card_biUnion (fun x hx y hy hxy => hdisjF x hx y hy hxy), ← hsplit]
    exact (card_filter_add_card_filter_not _).symm
  -- choose the heavy classes
  obtain ⟨T, hTL, hTc, hTsum⟩ := exists_heavy_subfamily L F (s + 1)
  have hS'card : (S0 ∪ T).card ≤ 2 * s + 1 := (card_union_le _ _).trans (by omega)
  have hS'prime : ∀ p ∈ S0 ∪ T, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (mem_filter.mp hp).2
    · exact (mem_filter.mp (hTL hp)).2.1
  obtain ⟨S, hS'S, hScard, hSprime⟩ := exists_primes_superset _ hS'prime hS'card
  refine ⟨S, hScard, hSprime, ?_⟩
  -- the smooth part and the chosen classes are `S`-smooth
  have hsub : (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S0) ∪ T.biUnion F ⊆
      A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S := by
    intro a ha
    rcases mem_union.mp ha with ha | ha
    · have ha' := mem_filter.mp ha
      exact mem_filter.mpr ⟨ha'.1, fun p hp => hS'S (mem_union_left _ (ha'.2 p hp))⟩
    · obtain ⟨q, hqT, haq⟩ := mem_biUnion.mp ha
      have haq' := mem_filter.mp haq
      have hq' := mem_filter.mp (hTL hqT)
      refine mem_filter.mpr ⟨haq'.1, fun p hp => ?_⟩
      have hp' := Nat.mem_primeFactors.mp hp
      by_cases hpn : p ≤ Nat.sqrt n
      · exact hS'S (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp'.1⟩))
      · have := eq_of_large_prime_dvd (hApos a haq'.1).2 (hApos a haq'.1).1 hp'.1 hq'.2.1
          hp'.2.1 haq'.2 (by omega) hq'.2.2
        subst this
        exact hS'S (mem_union_right _ hqT)
  have hdisj : Disjoint (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S0) (T.biUnion F) := by
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨q, hqT, haq⟩ := mem_biUnion.mp ha'
    exact hnotsmooth q (hTL hqT) a haq (mem_filter.mp ha).2
  have hcount := card_le_card hsub
  rw [card_union_of_disjoint hdisj,
    card_biUnion fun x hx y hy hxy => hdisjF x (hTL hx) y (hTL hy) hxy] at hcount
  have hm : Erdos983.numSmooth A S0 =
      (A.filter fun a => ∀ p ∈ a.primeFactors, p ∈ S0).card := rfl
  rw [Erdos983.numSmooth]
  rw [hAk, hm] at hAsplit
  omega

end ErdosSwarm.Erdos983
