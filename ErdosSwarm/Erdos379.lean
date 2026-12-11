import FormalConjectures.ErdosProblems.«379»

/-!
# Erdős #379: `limsup S(n) = ∞`

`S n` is the largest `s` such that every `C(n, k)`, `1 ≤ k < n`, is divisible by `p ^ s` for some
prime `p` (depending on `k`). We show `S (2 ^ a) ≥ s` for arbitrarily large `a`, by Kummer's
theorem (`padicValNat_choose`: the `p`-adic valuation of `C(n, k)` counts the carries when adding
`k` and `n - k` in base `p`).

Fix `s ≥ 1`, an odd prime `q > 2 ^ s`, and `a ≥ s` with `2 ^ a ≡ 1 [MOD q ^ s]`
(`a` a multiple of `φ(q ^ s)`). Let `n = 2 ^ a` and `1 ≤ k < n`.
* If `2 ^ (a - s + 1) ∤ k`, then `k % 2 ^ i ≠ 0 = n % 2 ^ i` for `a - s + 1 ≤ i ≤ a`: `s` base-2
  carries, so `2 ^ s ∣ C(n, k)`.
* Otherwise `k = j * 2 ^ (a - s + 1)` with `1 ≤ j < 2 ^ (s - 1)`. Then `q ∤ k`, and `k ≡ 1 [MOD q]`
  would give `j ≡ j * 2 ^ a = k * 2 ^ (s - 1) ≡ 2 ^ (s - 1) [MOD q]`, impossible as both are `< q`.
  So `k % q ≥ 2`, hence `k % q ^ i ≥ 2 > 1 = n % q ^ i` for `1 ≤ i ≤ s`: `s` base-`q` carries, so
  `q ^ s ∣ C(n, k)`.
-/

namespace ErdosSwarm.Erdos379

open Filter Finset Nat

/-- A carry at modulus `m`: if `n % m < k % m` and `k ≤ n`, then `m ≤ k % m + (n - k) % m`. -/
lemma carry {m n k : ℕ} (hkn : k ≤ n) (h : n % m < k % m) : m ≤ k % m + (n - k) % m := by
  by_contra hlt
  push Not at hlt
  have h1 : (k % m + (n - k) % m) % m = n % m := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' hkn]
  rw [Nat.mod_eq_of_lt hlt] at h1
  omega

/-- `s` consecutive carries in base `p` (at positions `c, …, c + s - 1`, `c ≥ 1`) give
`p ^ s ∣ C(n, k)` (Kummer). -/
lemma pow_dvd_choose_of_carries {p n k s c : ℕ} (hp : p.Prime) (hkn : k ≤ n) (hc : 1 ≤ c)
    (hcar : ∀ i ∈ Ico c (c + s), n % p ^ i < k % p ^ i) : p ^ s ∣ n.choose k := by
  have := Fact.mk hp
  have hv : s ≤ padicValNat p (n.choose k) := by
    rw [padicValNat_choose (b := max (log p n + 1) (c + s)) hkn (by omega)]
    calc s = #(Ico c (c + s)) := by simp
      _ ≤ _ := by
        refine card_le_card fun i hi => mem_filter.2 ⟨?_, carry hkn (hcar i hi)⟩
        have := mem_Ico.1 hi
        exact mem_Ico.2 ⟨by omega, by omega⟩
  exact (pow_dvd_pow p hv).trans pow_padicValNat_dvd

/-- The key step: for `n = 2 ^ a` with `2 ^ a ≡ 1 [MOD q ^ s]`, every `C(n, k)`, `1 ≤ k < n`, is
divisible by `2 ^ s` or by `q ^ s`. -/
lemma exists_pow_dvd_choose {s q a k : ℕ} (hs : 1 ≤ s) (hsa : s ≤ a) (hq : q.Prime)
    (hqs : 2 ^ s < q) (hmod : 2 ^ a ≡ 1 [MOD q ^ s]) (hk1 : 1 ≤ k) (hka : k < 2 ^ a) :
    ∃ p, p.Prime ∧ p ^ s ∣ (2 ^ a).choose k := by
  by_cases h2 : 2 ^ (a - s + 1) ∣ k
  · -- base `q`
    refine ⟨q, hq, pow_dvd_choose_of_carries (c := 1) hq hka.le le_rfl fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := h2
    have hi := mem_Ico.1 hi
    have hpow : 2 ^ (a - s + 1) * 2 ^ (s - 1) = 2 ^ a := by
      rw [← pow_add]; congr 1; omega
    have hj0 : 0 < j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hk1
      · exact h
    have hjs : j < 2 ^ (s - 1) := by
      by_contra! hj
      have := Nat.mul_le_mul_left (2 ^ (a - s + 1)) hj
      omega
    have hs1 : 2 ^ (s - 1) < q := by
      have : 2 ^ (s - 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hq2 : q ≠ 2 := by
      have : 2 ≤ 2 ^ s := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      omega
    -- `k % q ∉ {0, 1}`
    have hk0 : (2 ^ (a - s + 1) * j) % q ≠ 0 := by
      intro h0
      have hdvd := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h)
        exact hq2 this
      · have := Nat.le_of_dvd hj0 h
        omega
    have hk1' : (2 ^ (a - s + 1) * j) % q ≠ 1 := by
      intro h1
      have hmodq : 2 ^ a ≡ 1 [MOD q] := hmod.of_dvd (dvd_pow_self q (by omega))
      have e1 : 2 ^ (a - s + 1) * j * 2 ^ (s - 1) ≡ 1 * 2 ^ (s - 1) [MOD q] :=
        Nat.ModEq.mul_right _ (by
          change _ % q = 1 % q
          rw [h1, Nat.mod_eq_of_lt (by omega : 1 < q)])
      have e2 : 2 ^ (a - s + 1) * j * 2 ^ (s - 1) ≡ 1 * j [MOD q] := by
        have : 2 ^ (a - s + 1) * j * 2 ^ (s - 1) = 2 ^ a * j := by rw [← hpow]; ring
        rw [this]
        exact Nat.ModEq.mul_right _ hmodq
      have e3 : j ≡ 2 ^ (s - 1) [MOD q] := by
        rw [one_mul] at e1 e2
        exact e2.symm.trans e1
      have := Nat.ModEq.eq_of_lt_of_lt e3 (by omega) hs1
      omega
    have hkq : 2 ≤ (2 ^ (a - s + 1) * j) % q := by omega
    -- carries at positions `1, …, s`
    have hi0 : i ≠ 0 := by omega
    have hn : 2 ^ a % q ^ i = 1 := by
      have := (hmod.of_dvd (pow_dvd_pow q (by omega : i ≤ s)))
      change _ % q ^ i = 1 % q ^ i at this
      rw [this, Nat.mod_eq_of_lt]
      exact Nat.one_lt_pow hi0 hq.one_lt
    rw [hn]
    have hmm : (2 ^ (a - s + 1) * j) % q ^ i % q = (2 ^ (a - s + 1) * j) % q :=
      Nat.mod_mod_of_dvd _ (dvd_pow_self q hi0)
    have := Nat.mod_le ((2 ^ (a - s + 1) * j) % q ^ i) q
    omega
  · -- base `2`
    refine ⟨2, Nat.prime_two,
      pow_dvd_choose_of_carries (c := a - s + 1) Nat.prime_two hka.le (by omega) fun i hi => ?_⟩
    have hi := mem_Ico.1 hi
    rw [Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : i ≤ a))]
    refine Nat.pos_of_ne_zero fun h0 => h2 ?_
    exact (pow_dvd_pow 2 hi.1).trans (Nat.dvd_of_mod_eq_zero h0)

/-- If `n ≥ 2` and every `C(n, k)`, `1 ≤ k < n`, has a prime-power factor `p ^ s`, then
`s ≤ S n` (the set in `S` is bounded by `n`, using `k = 1`). -/
lemma le_S {n s : ℕ} (hn : 1 < n)
    (h : ∀ k ∈ Ico 1 n, ∃ p, p.Prime ∧ p ^ s ∣ n.choose k) : s ≤ Erdos379.S n := by
  refine le_csSup ⟨n, fun t ht => ?_⟩ h
  obtain ⟨p, hp, hdvd⟩ := ht 1 (mem_Ico.2 ⟨le_rfl, hn⟩)
  rw [Nat.choose_one_right] at hdvd
  have h1 := Nat.le_of_dvd (by omega) hdvd
  have h2 := Nat.lt_pow_self (n := t) hp.one_lt
  omega

/-- For each `s` and `N` there is `n ≥ N` with `s ≤ S n`. -/
lemma exists_le_S (s N : ℕ) : ∃ n ≥ N, s ≤ Erdos379.S n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨N, le_rfl, Nat.zero_le _⟩
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (2 ^ s + 1)
  have hq2 : q ≠ 2 := by
    have : 2 ≤ 2 ^ s := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    omega
  have hcop : Nat.Coprime 2 (q ^ s) :=
    Nat.Coprime.pow_right s ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have htot := Nat.ModEq.pow_totient hcop
  have hφ : 0 < φ (q ^ s) := Nat.totient_pos.2 (pow_pos hq.pos s)
  set a := φ (q ^ s) * (N + s) with ha
  have haN : N + s ≤ a := Nat.le_mul_of_pos_left _ hφ
  have hmod : 2 ^ a ≡ 1 [MOD q ^ s] := by
    rw [ha, pow_mul]
    simpa using htot.pow (N + s)
  refine ⟨2 ^ a, ?_, le_S (Nat.one_lt_two_pow (by omega)) fun k hk => ?_⟩
  · have := Nat.lt_two_pow_self (n := a)
    omega
  · have hk := mem_Ico.1 hk
    exact exists_pow_dvd_choose hs (by omega) hq (by omega) hmod hk.1 hk.2

/-- **Erdős #379.** `limsup S(n) = ∞`. -/
theorem erdos_379 : type_of% @_root_.Erdos379.erdos_379 := by
  refine top_le_iff.1 (ENat.forall_natCast_le_iff_le.1 fun s _ => ?_)
  refine le_limsup_of_frequently_le' (Filter.frequently_atTop.2 fun N => ?_)
  obtain ⟨n, hn, hs⟩ := exists_le_S s N
  exact ⟨n, hn, by exact_mod_cast hs⟩

end ErdosSwarm.Erdos379
