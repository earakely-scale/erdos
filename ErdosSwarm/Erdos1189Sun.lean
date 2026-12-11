import FormalConjectures.ErdosProblems.«1189»

/-!
# Erdős Problem 1189, `variants.sun` and `parts.iv`

Sun (2007): for an odd prime `p`, the divisors `> 1` of `2 ^ (p - 1) * p` form an irreducible
covering set. Hence infinitely many `n` have this property (`parts.iv`).

The moduli are `2 ^ i` for `1 ≤ i ≤ p - 1` and `2 ^ i * p` for `i ≤ p - 1`.

Covering. Let `v = v₂(z + 1)`. If `v < p - 1`, then `z ≡ 2 ^ v - 1 (mod 2 ^ (v + 1))`.
Otherwise `z ≡ -1 (mod 2 ^ (p - 1))`, and with `j = z mod p` the modulus `2 ^ j * p` has the
residue `≡ -1 (mod 2 ^ j)` and `≡ j (mod p)`.

Irreducible. Suppose `N ⊆ M` is a covering set with residues `a`. Fix `r < p` and count the
`t < 2 ^ (p - 1)` for which `r + p t` is covered. A modulus `m` with `2 ^ i ∣ m` covers at most
`2 ^ (p - 1 - i)` of them, and a modulus `2 ^ i * p` covers none unless `a ≡ r (mod p)`. The
2-powers cover at most `2 ^ (p - 1) - 1`. So every class `r` needs its own modulus `2 ^ i * p`.
There are only `p` of those, so all of them lie in `N`, one in each class. The class of
`2 ^ (p - 1) * p` gets only `1` from it, so it needs every 2-power. Hence `N = M`.

* `mem_sunSet`: the elements of `M`.
* `isCoveringSet_sunSet`: `M` is a covering set.
* `card_filter_le`: the counting bound for one modulus.
* `not_isCoveringSet_of_ssubset`: no proper subset of `M` is a covering set.
* `sun`, `parts_iv`: the FC statements, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos1189

open Finset

/-- The moduli of Sun's covering set. -/
abbrev sunSet (p : ℕ) : Finset ℕ := (2 ^ (p - 1) * p).divisors.filter (1 < ·)

theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (i : ℕ) : ¬ p ∣ 2 ^ i := by
  intro h
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
  subst h2
  exact absurd hodd (by decide)

theorem mem_sunSet {p : ℕ} (hp : p.Prime) (hodd : Odd p) {m : ℕ} :
    m ∈ sunSet p ↔
      (∃ i, 1 ≤ i ∧ i ≤ p - 1 ∧ m = 2 ^ i) ∨ (∃ i, i ≤ p - 1 ∧ m = 2 ^ i * p) := by
  have hp0 : p ≠ 0 := hp.ne_zero
  simp only [sunSet, mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, h1⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hd
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hy
    rcases (Nat.dvd_prime hp).1 hz with rfl | rfl
    · left
      refine ⟨i, ?_, hi, by simp⟩
      rcases Nat.eq_zero_or_pos i with rfl | h
      · simp at h1
      · exact h
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi1, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨⟨Dvd.dvd.mul_right (pow_dvd_pow 2 hi) _, by positivity⟩,
        Nat.one_lt_two_pow (by omega)⟩
    · exact ⟨⟨mul_dvd_mul_right (pow_dvd_pow 2 hi) _, by positivity⟩,
        lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_left _ (by positivity))⟩

theorem coprime_two_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (i : ℕ) :
    Nat.Coprime (2 ^ i) p :=
  Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hp).2 (by
    rintro rfl; exact absurd hodd (by decide)))

/-- A residue that is `-1 (mod 2 ^ i)` and `i (mod p)`. -/
noncomputable def crt (p i : ℕ) : ℕ :=
  if h : Nat.Coprime (2 ^ i) p then Nat.chineseRemainder h (2 ^ i - 1) i else 0

/-- The residues of Sun's covering. -/
noncomputable def res (p m : ℕ) : ℤ :=
  if p ∣ m then (crt p (Nat.log 2 (m / p)) : ℤ) else 2 ^ (Nat.log 2 m - 1) - 1

theorem res_two_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) (i : ℕ) :
    res p (2 ^ i) = 2 ^ (i - 1) - 1 := by
  rw [res, if_neg (not_dvd_two_pow hp hodd i), Nat.log_pow (by norm_num)]

theorem res_two_pow_mul {p : ℕ} (hp : p.Prime) (i : ℕ) :
    res p (2 ^ i * p) = (crt p i : ℤ) := by
  rw [res, if_pos (dvd_mul_left _ _), Nat.mul_div_cancel _ hp.pos, Nat.log_pow (by norm_num)]

theorem isCoveringSet_sunSet {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Erdos1189.IsCoveringSet (sunSet p) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
  refine ⟨fun m hm => (mem_filter.1 hm).2, res p, fun z => ?_⟩
  by_cases hz : (2 : ℤ) ^ (p - 1) ∣ z + 1
  · -- the class `z ≡ -1 (mod 2 ^ (p - 1))`, covered by `2 ^ j * p` with `j = z mod p`
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    set j := (z % p).toNat with hj
    have hjz : (j : ℤ) = z % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
    have hjp : j < p := by
      have : (j : ℤ) < p := hjz ▸ Int.emod_lt_of_pos z hp0
      exact_mod_cast this
    refine ⟨2 ^ j * p, (mem_sunSet hp hodd).2 (Or.inr ⟨j, by omega, rfl⟩), ?_⟩
    rw [res_two_pow_mul hp, Int.modEq_iff_dvd]
    have hcop := coprime_two_pow hp hodd j
    have hc : crt p j = Nat.chineseRemainder hcop (2 ^ j - 1) j := by
      rw [crt, dif_pos hcop]
    have h1 := (Nat.chineseRemainder hcop (2 ^ j - 1) j).2.1
    have h2 := (Nat.chineseRemainder hcop (2 ^ j - 1) j).2.2
    rw [← hc] at h1 h2
    rw [Nat.modEq_iff_dvd] at h1 h2
    have h2j : (2 : ℤ) ^ j ∣ (crt p j : ℤ) - z := by
      have hd : (2 : ℤ) ^ j ∣ z + 1 := (pow_dvd_pow 2 (by omega)).trans hz
      have e : ((2 ^ j - 1 : ℕ) : ℤ) = 2 ^ j - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [e] at h1
      push_cast at h1
      have : (crt p j : ℤ) - z = -((2 ^ j - 1) - crt p j) + 2 ^ j - (z + 1) := by ring
      rw [this]
      exact dvd_sub (dvd_add (dvd_neg.2 h1) dvd_rfl) hd
    have hpj : (p : ℤ) ∣ (crt p j : ℤ) - z := by
      have : (crt p j : ℤ) - z = -((j : ℤ) - crt p j) - p * (z / p) := by
        rw [hjz, Int.emod_def]; ring
      rw [this]
      exact dvd_sub (dvd_neg.2 h2) (dvd_mul_right _ _)
    have hco : IsCoprime ((2 : ℤ) ^ j) (p : ℤ) := by
      have := Nat.isCoprime_iff_coprime.2 hcop
      exact_mod_cast this
    push_cast
    exact hco.mul_dvd h2j hpj
  · -- `v = v₂(z + 1) < p - 1`, covered by `2 ^ (v + 1)`
    have hex : ∃ v, ¬ (2 : ℤ) ^ (v + 1) ∣ z + 1 := ⟨p - 2, by rwa [show p - 2 + 1 = p - 1 by omega]⟩
    classical
    set v := Nat.find hex with hv
    have hnv : ¬ (2 : ℤ) ^ (v + 1) ∣ z + 1 := Nat.find_spec hex
    have hvle : v ≤ p - 2 := Nat.find_min' hex (by rwa [show p - 2 + 1 = p - 1 by omega])
    have hdv : (2 : ℤ) ^ v ∣ z + 1 := by
      rcases Nat.eq_zero_or_pos v with h0 | hpos
      · rw [h0]; exact one_dvd _
      · have := Nat.find_min hex (show v - 1 < v by omega)
        rw [show v - 1 + 1 = v by omega] at this
        exact not_not.1 this
    refine ⟨2 ^ (v + 1), (mem_sunSet hp hodd).2 (Or.inl ⟨v + 1, by omega, by omega, rfl⟩), ?_⟩
    rw [res_two_pow hp hodd, Int.modEq_iff_dvd, show v + 1 - 1 = v by omega]
    obtain ⟨q, hq⟩ := hdv
    have hq2 : ¬ (2 : ℤ) ∣ q := by
      rintro ⟨s, rfl⟩
      exact hnv ⟨s, by rw [hq, pow_succ]; ring⟩
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.1 (by rwa [even_iff_two_dvd])
    refine ⟨-k, ?_⟩
    push_cast
    have : (2 : ℤ) ^ v - 1 - z = 2 ^ v - (z + 1) := by ring
    rw [this, hq, hk, pow_succ]
    ring

/-- A modulus `m` with `2 ^ i ∣ m` covers at most `2 ^ (p - 1 - i)` of the numbers `r + p t`,
`t < 2 ^ (p - 1)`. -/
theorem card_filter_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) {i : ℕ} (hi : i ≤ p - 1) {m : ℕ}
    (hm : (2 : ℤ) ^ i ∣ m) (r : ℕ) (a : ℤ) :
    ((range (2 ^ (p - 1))).filter
      (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ a [ZMOD m])).card ≤ 2 ^ (p - 1 - i) := by
  have hL : 2 ^ (p - 1) = 2 ^ i * 2 ^ (p - 1 - i) := by
    rw [← pow_add]; congr 1; omega
  have hco : IsCoprime ((2 : ℤ) ^ i) (p : ℤ) := by
    have := Nat.isCoprime_iff_coprime.2 (coprime_two_pow hp hodd i)
    exact_mod_cast this
  calc _ ≤ (range (2 ^ (p - 1 - i))).card := by
        apply card_le_card_of_injOn (fun t => t / 2 ^ i)
        · intro t ht
          rw [mem_coe, mem_filter, mem_range, hL] at ht
          rw [mem_coe, mem_range]
          exact Nat.div_lt_of_lt_mul ht.1
        · intro t ht t' ht' he
          rw [mem_coe, mem_filter] at ht ht'
          have h := (ht.2.trans ht'.2.symm)
          rw [Int.modEq_iff_dvd] at h
          have h2 : (2 : ℤ) ^ i ∣ (t' - t : ℤ) * p := by
            have : ((r : ℤ) + p * t') - (r + p * t) = (t' - t : ℤ) * p := by ring
            rw [← this]; exact hm.trans h
          have h3 := hco.dvd_of_dvd_mul_right h2
          have h4 : t ≡ t' [MOD 2 ^ i] := (Nat.modEq_iff_dvd).2 (by exact_mod_cast h3)
          simp only at he
          rw [← Nat.div_add_mod t (2 ^ i), ← Nat.div_add_mod t' (2 ^ i), he, h4]
    _ = _ := card_range _

/-- A modulus `2 ^ i * p` covers no `r + p t` unless its residue is `≡ r (mod p)`. -/
theorem filter_eq_empty {p : ℕ} (i r : ℕ) (a : ℤ) (ha : ¬ a ≡ r [ZMOD p]) (L : ℕ) :
    ((range L).filter
      (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ a [ZMOD ((2 ^ i * p : ℕ) : ℤ)])) = ∅ := by
  refine filter_eq_empty_iff.2 fun t _ h => ha ?_
  push_cast at h
  have h1 : ((r : ℤ) + p * t) ≡ a [ZMOD p] := Int.ModEq.of_mul_left _ h
  have h2 : ((r : ℤ) + p * t) ≡ r [ZMOD p] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-t, by ring⟩
  exact h1.symm.trans h2

theorem geom_sum_Icc (n : ℕ) : ∑ i ∈ Icc 1 n, 2 ^ (n - i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero]
    have : ∑ i ∈ Icc 1 n, 2 ^ (n + 1 - i) = 2 * ∑ i ∈ Icc 1 n, 2 ^ (n - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_Icc] at hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ, mul_comm]
    rw [this, pow_succ]
    omega

/-- If a subset `N` of Sun's moduli is a covering set, it is all of them. -/
theorem subset_of_isCoveringSet {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : Finset ℕ}
    (hNM : N ⊆ sunSet p) (hN : Erdos1189.IsCoveringSet N) : sunSet p ⊆ N := by
  classical
  obtain ⟨-, a, ha⟩ := hN
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := hodd; have := hp.two_le; omega
  set L := 2 ^ (p - 1) with hLdef
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  let C : ℕ → ℕ → Finset ℕ := fun r m =>
    (range L).filter (fun t : ℕ => ((r : ℤ) + p * (t : ℤ)) ≡ a m [ZMOD m])
  have hcov : ∀ r, L ≤ ∑ m ∈ N, (C r m).card := by
    intro r
    calc L = (range L).card := (card_range _).symm
      _ ≤ (N.biUnion (C r)).card := card_le_card (fun t ht => by
            obtain ⟨m, hm, hm'⟩ := ha (r + p * t)
            exact mem_biUnion.2 ⟨m, hm, mem_filter.2 ⟨ht, hm'⟩⟩)
      _ ≤ _ := card_biUnion_le
  set A := (Icc 1 (p - 1)).filter (fun i => 2 ^ i ∈ N) with hA
  set Np := N.filter (fun m => p ∣ m) with hNp
  let K : ℕ → Finset ℕ := fun r => Np.filter (fun m => a m ≡ r [ZMOD p])
  -- the 2-powers and the `p`-moduli, separately
  have hsplit : ∀ r, L ≤ ∑ i ∈ A, 2 ^ (p - 1 - i) + ∑ m ∈ K r, (C r m).card := by
    intro r
    refine (hcov r).trans ?_
    rw [← sum_filter_not_add_sum_filter N (fun m => p ∣ m)]
    refine add_le_add ?_ ?_
    · calc ∑ m ∈ N.filter (fun m => ¬ p ∣ m), (C r m).card
            ≤ ∑ m ∈ A.image (fun i => 2 ^ i), (C r m).card := by
              apply sum_le_sum_of_subset
              intro m hm
              rw [mem_filter] at hm
              rcases (mem_sunSet hp hodd).1 (hNM hm.1) with ⟨i, hi1, hi, rfl⟩ | ⟨i, -, rfl⟩
              · exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨hi1, hi⟩, hm.1⟩, rfl⟩
              · exact absurd (dvd_mul_left _ _) hm.2
          _ = ∑ i ∈ A, (C r (2 ^ i)).card :=
              sum_image fun i _ j _ h => Nat.pow_right_injective le_rfl h
          _ ≤ _ := by
              apply sum_le_sum
              intro i hi
              rw [hA, mem_filter, mem_Icc] at hi
              exact card_filter_le hp hodd hi.1.2 (by push_cast; exact dvd_rfl) r _
    · apply le_of_eq
      symm
      apply sum_filter_of_ne
      intro m hm hne
      rw [hNp, mem_filter] at hm
      rcases (mem_sunSet hp hodd).1 (hNM hm.1) with ⟨i, -, -, rfl⟩ | ⟨i, -, rfl⟩
      · exact absurd hm.2 (not_dvd_two_pow hp hodd i)
      · by_contra hc
        exact hne (by simp only [C]; rw [filter_eq_empty i r _ hc L, card_empty])
  have hgeom : ∑ i ∈ Icc 1 (p - 1), 2 ^ (p - 1 - i) + 1 = L := geom_sum_Icc _
  have hAle : ∑ i ∈ A, 2 ^ (p - 1 - i) ≤ ∑ i ∈ Icc 1 (p - 1), 2 ^ (p - 1 - i) :=
    sum_le_sum_of_subset (filter_subset _ _)
  -- every class `r` has a `p`-modulus
  have hK : ∀ r, (K r).Nonempty := by
    intro r
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have := hsplit r
    rw [h, sum_empty] at this
    omega
  -- pigeonhole: all `p` of the `p`-moduli lie in `N`, one per class
  set Mp := (range p).image (fun i => 2 ^ i * p) with hMp
  have hNpMp : Np ⊆ Mp := by
    intro m hm
    rw [hNp, mem_filter] at hm
    rcases (mem_sunSet hp hodd).1 (hNM hm.1) with ⟨i, -, -, rfl⟩ | ⟨i, hi, rfl⟩
    · exact absurd hm.2 (not_dvd_two_pow hp hodd i)
    · exact mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩
  have hMpcard : Mp.card = p := by
    rw [hMp, card_image_of_injective _ (fun i j h => Nat.pow_right_injective le_rfl
      (Nat.eq_of_mul_eq_mul_right hp.pos h)), card_range]
  have hdisj : (↑(range p) : Set ℕ).PairwiseDisjoint K := by
    intro r hr r' hr' hne
    rw [Function.onFun, disjoint_left]
    intro m hm hm'
    simp only [K, mem_filter] at hm hm'
    have h := hm.2.symm.trans hm'.2
    rw [mem_coe, mem_range] at hr hr'
    apply hne
    have e1 : (r : ℤ) % p = r := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)
    have e2 : (r' : ℤ) % p = r' := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr')
    have : (r : ℤ) = r' := by rw [← e1, ← e2]; exact h
    exact_mod_cast this
  have hsumK : ∑ r ∈ range p, (K r).card ≤ p := by
    rw [← card_biUnion hdisj]
    calc _ ≤ Np.card := card_le_card (biUnion_subset.2 fun r _ => filter_subset _ _)
      _ ≤ Mp.card := card_le_card hNpMp
      _ = p := hMpcard
  have hNpeq : Np = Mp := eq_of_subset_of_card_le hNpMp (by
    rw [hMpcard]
    calc p = ∑ r ∈ range p, 1 := by simp
      _ ≤ ∑ r ∈ range p, (K r).card := sum_le_sum fun r _ => (hK r).card_pos
      _ ≤ Np.card := by
        rw [← card_biUnion hdisj]
        exact card_le_card (biUnion_subset.2 fun r _ => filter_subset _ _))
  set mstar := 2 ^ (p - 1) * p with hmstar
  have hmstarNp : mstar ∈ Np := by
    rw [hNpeq]; exact mem_image.2 ⟨p - 1, mem_range.2 (by omega), rfl⟩
  set rstar := (a mstar % p).toNat with hrstar
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hrz : (rstar : ℤ) = a mstar % p := Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have hrlt : rstar < p := by
    have : (rstar : ℤ) < p := hrz ▸ Int.emod_lt_of_pos _ hp0
    exact_mod_cast this
  have hmK : mstar ∈ K rstar := by
    simp only [K, mem_filter]
    exact ⟨hmstarNp, by rw [hrz]; exact (Int.mod_modEq _ _).symm⟩
  have hK1 : K rstar = {mstar} := by
    have hc : (K rstar).card ≤ 1 := by
      by_contra hc
      have h1 : ∑ r ∈ (range p).erase rstar, 1 ≤ ∑ r ∈ (range p).erase rstar, (K r).card :=
        sum_le_sum fun r _ => (hK r).card_pos
      have h2 := add_sum_erase (range p) (fun r => (K r).card) (mem_range.2 hrlt)
      rw [sum_const, card_erase_of_mem (mem_range.2 hrlt), card_range, smul_eq_mul,
        mul_one] at h1
      omega
    obtain ⟨x, hx⟩ := card_eq_one.1 (le_antisymm hc (card_pos.2 ⟨mstar, hmK⟩))
    rw [hx] at hmK ⊢
    rw [mem_singleton.1 hmK]
  -- that class gets only `1` from `2 ^ (p - 1) * p`, so it needs every 2-power
  have hlast := hsplit rstar
  rw [hK1, sum_singleton] at hlast
  have hcm : (C rstar mstar).card ≤ 1 := by
    have := card_filter_le hp hodd (le_refl (p - 1)) (m := mstar)
      (by rw [hmstar]; push_cast; exact dvd_mul_right _ _) rstar (a mstar)
    rwa [Nat.sub_self, pow_zero] at this
  have hAall : ∀ k ∈ Icc 1 (p - 1), 2 ^ k ∈ N := by
    intro k hk
    by_contra hkN
    have hkA : k ∉ A := fun h => hkN (mem_filter.1 h).2
    have := sum_le_sum_of_subset (f := fun i => 2 ^ (p - 1 - i))
      (insert_subset hk (filter_subset _ _) : insert k A ⊆ Icc 1 (p - 1))
    rw [sum_insert hkA] at this
    have : 1 ≤ 2 ^ (p - 1 - k) := Nat.one_le_two_pow
    omega
  intro m hm
  rcases (mem_sunSet hp hodd).1 hm with ⟨i, hi1, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact hAall i (mem_Icc.2 ⟨hi1, hi⟩)
  · have : 2 ^ i * p ∈ Np := by rw [hNpeq]; exact mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩
    exact (mem_filter.1 this).1

theorem not_isCoveringSet_of_ssubset {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : Finset ℕ}
    (hNM : N ⊂ sunSet p) : ¬ Erdos1189.IsCoveringSet N := fun hN =>
  (ssubset_def.1 hNM).2 (subset_of_isCoveringSet hp hodd (ssubset_def.1 hNM).1 hN)

/-- Sun (2007): `erdos_1189.variants.sun`. -/
theorem sun : type_of% @_root_.Erdos1189.erdos_1189.variants.sun :=
  fun _ hp hodd => ⟨isCoveringSet_sunSet hp hodd, fun _ hN => not_isCoveringSet_of_ssubset hp hodd hN⟩

/-- `erdos_1189.parts.iv`: infinitely many `n` (all `2 ^ (p - 1) * p`, `p` an odd prime). -/
theorem parts_iv : type_of% @_root_.Erdos1189.erdos_1189.parts.iv := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 3)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have h := hB (show 2 ^ (p - 1) * p ∈ _ from sun p hp hodd)
  have : p ≤ 2 ^ (p - 1) * p := Nat.le_mul_of_pos_left _ (by positivity)
  omega

end ErdosSwarm.Erdos1189
