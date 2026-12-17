import FormalConjectures.ErdosProblems.«1000»

/-!
# Erdős #1000: if `liminf φ_A(k) / n_k = 0` then `limsup φ_A(k) / n_k = 1`

Formal Conjectures states `erdos_1000.variants.limsup_eq_one` (Erdős [Er64b]): for a strictly
increasing sequence `n` of positive integers, if `phiSeq n k / n k` has `liminf` equal to `0`, then
its `limsup` is `1`.

Proof. Write `r k = phiSeq n k / n k`, so `0 ≤ r k ≤ 1`.
* (`one_sub_inv_le_ratio`) If a prime `p` divides `n k` and no earlier term, take `m` with `p ∤ m`.
  Then `p` is coprime to `gcd m (n k)`, so `p ∣ n k / gcd m (n k)`, which therefore divides no
  earlier term. So `phiSeq n k` counts every such `m`, and `r k ≥ 1 - 1 / p`.
* Suppose `limsup r < 1`. Then `r k < b < 1` for all `k ≥ K`. Take `B > 1 / (1 - b)`. For `k ≥ K`,
  a prime `p ≥ B` dividing `n k` would give `r k ≥ 1 - 1 / p > b` if it divided no earlier term,
  so it divides an earlier term, and by strong induction some `n j` with `j < K`
  (`prime_dvd_lt_or_early`). So for `k ≥ K` the prime factors of `n k` lie in the finite set `S`
  of the primes below `B` and the prime factors of `n 0, …, n (K - 1)`.
* `phiSeq n k ≥ φ (n k)` (FC's `erdos_1000.variants.totient_le`), and
  `φ (n k) / n k = ∏_{p ∣ n k} (1 - 1 / p) ≥ ∏_{p ∈ S} (1 - 1 / p) = c > 0`.
  So `liminf r ≥ c > 0`, which contradicts the hypothesis.
-/

namespace ErdosSwarm.Erdos1000Limsup

open _root_.Erdos1000 Filter Topology

theorem pos_of_strictMono {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) (j : ℕ) : 0 < n j :=
  hn0.trans_le (hn.monotone (Nat.zero_le j))

theorem phiSeq_le (n : ℕ → ℕ) (k : ℕ) : phiSeq n k ≤ n k := by
  unfold phiSeq
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- At the first term, `phiSeq` counts every numerator from `1` to `n 0`. -/
theorem phiSeq_zero (n : ℕ → ℕ) : phiSeq n 0 = n 0 := by
  simp [phiSeq]

/-- The average of the first `N` ratios is nonnegative. -/
theorem phiAvg_nonneg (n : ℕ → ℕ) (N : ℕ) : 0 ≤ phiAvg n N := by
  unfold phiAvg
  positivity

/-- The average of the first `N` ratios is at most one. -/
theorem phiAvg_le_one (n : ℕ → ℕ) (N : ℕ) : phiAvg n N ≤ 1 := by
  unfold phiAvg
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
      Finset.sum_le_sum fun k _ =>
        div_le_one_of_le₀ (by exact_mod_cast phiSeq_le n k) (Nat.cast_nonneg _)
    _ = N := by simp

/-- If a prime `p` divides `n k` and no earlier term, then `n k - n k / p ≤ phiSeq n k`. -/
theorem sub_div_le_phiSeq (n : ℕ → ℕ) {k p : ℕ} (hp : p.Prime) (hpk : p ∣ n k)
    (hnew : ∀ j < k, ¬ p ∣ n j) : n k - n k / p ≤ phiSeq n k := by
  have hsub : (Finset.Icc 1 (n k)).filter (fun m => ¬ p ∣ m) ⊆
      (Finset.Icc 1 (n k)).filter
        (fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, fun j hj hdvd => hnew j hj ?_⟩
    have hcop : Nat.Coprime p (Nat.gcd m (n k)) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2
        (fun h => hm.2 (h.trans (Nat.gcd_dvd_left _ _)))
    have hq : p ∣ n k / Nat.gcd m (n k) :=
      hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)])
    exact hq.trans hdvd
  have hcard := Finset.card_le_card hsub
  have hdiv : ((Finset.Icc 1 (n k)).filter (fun m => p ∣ m)).card = n k / p := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (n k)) (fun m => p ∣ m)
  have hIcc : (Finset.Icc 1 (n k)).card = n k := by simp
  unfold phiSeq
  omega

/-- If a prime `p` divides `n k > 0` and no earlier term, then `1 - 1 / p ≤ phiSeq n k / n k`. -/
theorem one_sub_inv_le_ratio (n : ℕ → ℕ) {k p : ℕ} (hk : 0 < n k) (hp : p.Prime)
    (hpk : p ∣ n k) (hnew : ∀ j < k, ¬ p ∣ n j) :
    1 - 1 / (p : ℝ) ≤ (phiSeq n k : ℝ) / (n k : ℝ) := by
  have h := sub_div_le_phiSeq n hp hpk hnew
  have hle : n k / p ≤ n k := Nat.div_le_self _ _
  have hcast : ((n k - n k / p : ℕ) : ℝ) = (n k : ℝ) - ((n k / p : ℕ) : ℝ) := by
    push_cast [hle]
    ring
  have hdl : ((n k / p : ℕ) : ℝ) ≤ (n k : ℝ) / p := Nat.cast_div_le
  have h' : (n k : ℝ) - (n k : ℝ) / p ≤ phiSeq n k := by
    have : ((n k - n k / p : ℕ) : ℝ) ≤ phiSeq n k := by exact_mod_cast h
    linarith
  have hpos : (0 : ℝ) < n k := by exact_mod_cast hk
  rw [le_div_iff₀ hpos]
  have : (1 - 1 / (p : ℝ)) * n k = (n k : ℝ) - (n k : ℝ) / p := by ring
  linarith

/-- `φ (m) / m` is at least `∏_{p ∈ S} (1 - 1 / p)` when the prime factors of `m` lie in `S`. -/
theorem prod_le_totient_ratio {m : ℕ} (hm : 0 < m) {S : Finset ℕ}
    (hS : m.primeFactors ⊆ S) (hSp : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ (m.totient : ℝ) / m := by
  have hf0 : ∀ p ∈ S, 0 ≤ 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h1 : (1 : ℝ) < p := by exact_mod_cast (hSp p hp).one_lt
    have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hf1 : ∀ p ∈ S, 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    linarith
  have htot : (m.totient : ℝ) = m * ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors m
    have : ((m.totient : ℚ) : ℝ) = ((m * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [hq]
    push_cast at this
    exact this
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [htot, mul_div_cancel_left₀ _ hpos.ne', ← Finset.prod_sdiff hS]
  have hA : ∏ p ∈ S \ m.primeFactors, (1 - (p : ℝ)⁻¹) ≤ 1 :=
    Finset.prod_le_one (fun p hp => hf0 p (Finset.mem_sdiff.1 hp).1)
      (fun p hp => hf1 p (Finset.mem_sdiff.1 hp).1)
  have hP : 0 ≤ ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun p hp => hf0 p (hS hp))
  exact mul_le_of_le_one_left hP hA

/-- If `phiSeq n k / n k < b` for all `k ≥ K`, and `1 / (1 - b) < B`, then every prime factor of
`n k` (`k ≥ K`) is below `B` or divides one of `n 0, …, n (K - 1)`. -/
theorem prime_dvd_lt_or_early {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) {b : ℝ}
    (hb : b < 1) {K B : ℕ} (hB : 1 / (1 - b) < B)
    (hK : ∀ k ≥ K, (phiSeq n k : ℝ) / (n k : ℝ) < b) :
    ∀ k, K ≤ k → ∀ p, p.Prime → p ∣ n k → p < B ∨ ∃ j < K, p ∣ n j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk p hp hpk
    by_contra hcon
    push Not at hcon
    obtain ⟨hBp, hnoK⟩ := hcon
    have hnew : ∀ j < k, ¬ p ∣ n j := by
      intro j hj hpj
      by_cases hjK : j < K
      · exact hnoK j hjK hpj
      · rcases ih j hj (by omega) p hp hpj with h1 | ⟨i, hi, hpi⟩
        · omega
        · exact hnoK i hi hpi
    have h1 := one_sub_inv_le_ratio n (pos_of_strictMono hn hn0 k) hp hpk hnew
    have h2 := hK k hk
    have hb1 : (0 : ℝ) < 1 - b := by linarith
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hBp' : 1 / (1 - b) < (p : ℝ) := lt_of_lt_of_le hB (by exact_mod_cast hBp)
    have h3 : 1 / (p : ℝ) < 1 - b := (one_div_lt hppos hb1).2 hBp'
    linarith

/-- FC's `erdos_1000.variants.limsup_eq_one`. -/
theorem limsup_eq_one (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0)
    (h : atTop.liminf (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 0) :
    atTop.limsup (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) = 1 := by
  set r : ℕ → ℝ := fun k => (phiSeq n k : ℝ) / (n k : ℝ) with hr
  have hr0 : ∀ k, 0 ≤ r k := fun k => by positivity
  have hr1 : ∀ k, r k ≤ 1 := fun k =>
    div_le_one_of_le₀ (by exact_mod_cast phiSeq_le n k) (Nat.cast_nonneg _)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop r := isBoundedUnder_of ⟨1, hr1⟩
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop hr0) (Eventually.of_forall hr1)
  · by_contra hlt
    push Not at hlt
    obtain ⟨b, hb1, hb2⟩ := exists_between hlt
    obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hb1 hbdd)
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / (1 - b))
    have key := prime_dvd_lt_or_early hn hn0 hb2 hB hK
    let S : Finset ℕ := (Finset.range B).filter Nat.Prime ∪
      (Finset.range K).biUnion (fun j => (n j).primeFactors)
    have hSp : ∀ p ∈ S, p.Prime := by
      intro p hp
      rcases Finset.mem_union.1 hp with h1 | h1
      · exact (Finset.mem_filter.1 h1).2
      · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h1
        exact Nat.prime_of_mem_primeFactors hj
    have hS : ∀ k ≥ K, (n k).primeFactors ⊆ S := by
      intro k hk p hp
      have hp' := Nat.mem_primeFactors.1 hp
      rcases key k hk p hp'.1 hp'.2.1 with h1 | ⟨j, hj, hpj⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, hp'.1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
          Nat.mem_primeFactors.2 ⟨hp'.1, hpj, (pos_of_strictMono hn hn0 j).ne'⟩⟩)
    have hc : 0 < ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
      apply Finset.prod_pos
      intro p hp
      have h1 : (1 : ℝ) < p := by exact_mod_cast (hSp p hp).one_lt
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      linarith
    have hlow : ∀ k ≥ K, (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ r k := by
      intro k hk
      have hpos := pos_of_strictMono hn hn0 k
      have h1 := prod_le_totient_ratio hpos (hS k hk) hSp
      have h2 : ((n k).totient : ℝ) ≤ phiSeq n k := by
        exact_mod_cast erdos_1000.variants.totient_le n hn hn0 k
      have h3 : ((n k).totient : ℝ) / n k ≤ (phiSeq n k : ℝ) / n k :=
        div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
      exact h1.trans h3
    have hlim : (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ atTop.liminf r :=
      le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hr1) (eventually_atTop.2 ⟨K, hlow⟩)
    rw [hr] at hlim
    linarith

/-- For the sequence of all positive integers, `phiSeq` counts the reduced numerators. -/
theorem phiSeq_succ (k : ℕ) : phiSeq (fun k => k + 1) k = (k + 1).totient := by
  unfold phiSeq
  rw [← Nat.filter_coprime_Ico_eq_totient (k + 1) 1, Nat.add_comm 1 (k + 1),
    Finset.Ico_add_one_right_eq_Icc]
  apply congrArg Finset.card
  refine Finset.filter_congr fun m _ => ?_
  change (∀ j < k, ¬ (k + 1) / m.gcd (k + 1) ∣ j + 1) ↔ (k + 1).Coprime m
  rw [Nat.coprime_comm]
  constructor
  · intro h
    by_contra hcop
    change m.gcd (k + 1) ≠ 1 at hcop
    have hg := Nat.gcd_pos_of_pos_right m (Nat.succ_pos k)
    have hq := Nat.div_pos (Nat.gcd_le_right m (Nat.succ_pos k)) hg
    have hlt : (k + 1) / m.gcd (k + 1) < k + 1 :=
      Nat.div_lt_self (Nat.succ_pos k) (lt_of_le_of_ne hg hcop.symm)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [hj] at hlt
    exact h j (Nat.lt_of_succ_lt_succ hlt) (by rw [hj])
  · intro hm j hj
    rw [hm.gcd_eq_one, Nat.div_one]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (Nat.succ_lt_succ hj)

end ErdosSwarm.Erdos1000Limsup
