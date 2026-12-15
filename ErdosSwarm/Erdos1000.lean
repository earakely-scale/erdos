import FormalConjectures.ErdosProblems.«1000»

/-!
# Erdős #1000: `φ_A(k) / n_k` does not tend to `0`

Formal Conjectures states `erdos_1000.variants.not_tendsto_zero` (Erdős [Er64b]): for a strictly
increasing sequence `n` of positive integers, `phiSeq n k / n k` does not tend to `0`.

Proof. Let `L n k` be the lcm of `n 0, …, n (k - 1)`.
* If `n k ∣ L n k` for every `k ≥ K`, then `L n k = L n K` for `k ≥ K`, so `n k ≤ L n K`. This
  contradicts `StrictMono n`. Hence `¬ n k ∣ L n k` for infinitely many `k`
  (`frequently_not_dvd_L`).
* For such a `k` some prime `p` has `q = p ^ v_p(n k)` not dividing `L n k`. Take `m` with `p ∤ m`.
  Then `g = gcd m (n k)` is coprime to `q`, so `q ∣ n k / g`. If `n k / g ∣ n j` for some `j < k`,
  then `q ∣ n j ∣ L n k`, which is false. So `phiSeq n k` counts every `m ∈ [1, n k]` with `p ∤ m`,
  and `phiSeq n k ≥ n k - n k / p ≥ n k / 2` (`le_two_mul_phiSeq`).
So `phiSeq n k / n k ≥ 1 / 2` for infinitely many `k`.
-/

namespace ErdosSwarm.Erdos1000

open _root_.Erdos1000 Filter Topology

/-- The lcm of the first `k` terms of `n`. -/
def L (n : ℕ → ℕ) (k : ℕ) : ℕ := (Finset.range k).lcm n

theorem dvd_L (n : ℕ → ℕ) {j k : ℕ} (h : j < k) : n j ∣ L n k :=
  Finset.dvd_lcm (Finset.mem_range.2 h)

theorem L_succ (n : ℕ → ℕ) (k : ℕ) : L n (k + 1) = Nat.lcm (n k) (L n k) := by
  simp [L, Finset.range_add_one, Finset.lcm_insert]
  rfl

theorem pos_of_strictMono {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) (j : ℕ) : 0 < n j :=
  hn0.trans_le (hn.monotone (Nat.zero_le j))

theorem L_ne_zero {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) (k : ℕ) : L n k ≠ 0 := by
  simp only [L, ne_eq, Finset.lcm_eq_zero_iff, Finset.mem_range, not_exists,
    not_and]
  intro j _ h
  exact (pos_of_strictMono hn hn0 j).ne' h

/-- Infinitely many terms do not divide the lcm of the earlier terms. -/
theorem frequently_not_dvd_L {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) :
    ∃ᶠ k in atTop, ¬ n k ∣ L n k := by
  rw [Filter.frequently_atTop]
  by_contra h
  push Not at h
  obtain ⟨K, hK⟩ := h
  have hconst : ∀ i, L n (K + i) = L n K := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← add_assoc, L_succ, ih]
      have hd := hK (K + i) (by omega)
      rw [ih] at hd
      exact Nat.lcm_eq_right hd
  have hd := hK (K + (L n K + 1)) (by omega)
  rw [hconst] at hd
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (L_ne_zero hn hn0 K)) hd
  have hid := hn.id_le (K + (L n K + 1))
  simp only [id] at hid
  omega

/-- If `n k` does not divide the lcm of the earlier terms, then `n k ≤ 2 * phiSeq n k`. -/
theorem le_two_mul_phiSeq {n : ℕ → ℕ} (hn : StrictMono n) (hn0 : 0 < n 0) {k : ℕ}
    (hk : ¬ n k ∣ L n k) : n k ≤ 2 * phiSeq n k := by
  have hnk : n k ≠ 0 := (pos_of_strictMono hn hn0 k).ne'
  have hL : L n k ≠ 0 := L_ne_zero hn hn0 k
  rw [← Nat.factorization_le_iff_dvd hnk hL] at hk
  obtain ⟨p, hp⟩ : ∃ p, (L n k).factorization p < (n k).factorization p := by
    by_contra h
    push Not at h
    exact hk (Finsupp.le_def.2 h)
  have hpp : p.Prime := by
    by_contra hpp
    simp [Nat.factorization_eq_zero_of_not_prime _ hpp] at hp
  have hq : p ^ (n k).factorization p ∣ n k := Nat.ordProj_dvd (n k) p
  have hqL : ¬ p ^ (n k).factorization p ∣ L n k := by
    rw [hpp.pow_dvd_iff_le_factorization hL]
    omega
  have hsub : (Finset.Icc 1 (n k)).filter (fun m => ¬ p ∣ m) ⊆
      (Finset.Icc 1 (n k)).filter
        (fun m => ∀ j < k, ¬ (n k / Nat.gcd m (n k)) ∣ n j) := by
    intro m hm
    simp only [Finset.mem_filter] at hm ⊢
    refine ⟨hm.1, fun j hj hdvd => hqL ?_⟩
    have hcop : Nat.Coprime (p ^ (n k).factorization p) (Nat.gcd m (n k)) :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hpp).2
        (fun h => hm.2 (h.trans (Nat.gcd_dvd_left _ _))))
    have hq' : p ^ (n k).factorization p ∣ n k / Nat.gcd m (n k) :=
      hcop.dvd_of_dvd_mul_left (by rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)])
    exact (hq'.trans hdvd).trans (dvd_L n hj)
  have hcard := Finset.card_le_card hsub
  have hdiv : ((Finset.Icc 1 (n k)).filter (fun m => p ∣ m)).card = n k / p := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    rfl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.Icc 1 (n k)) (fun m => p ∣ m)
  have hIcc : (Finset.Icc 1 (n k)).card = n k := by simp
  have hp2 : n k / p ≤ n k / 2 := Nat.div_le_div_left hpp.two_le (by norm_num)
  unfold phiSeq
  omega

/-- FC's `erdos_1000.variants.not_tendsto_zero`. -/
theorem not_tendsto_zero (n : ℕ → ℕ) (hn : StrictMono n) (hn0 : 0 < n 0) :
    ¬ Tendsto (fun k : ℕ => (phiSeq n k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
  intro h
  have hev : ∀ᶠ k in atTop, (phiSeq n k : ℝ) / (n k : ℝ) < 1 / 2 :=
    h.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨k, hk, hk'⟩ := ((frequently_not_dvd_L hn hn0).and_eventually hev).exists
  have h2 := le_two_mul_phiSeq hn hn0 hk
  have hpos : (0 : ℝ) < n k := by exact_mod_cast pos_of_strictMono hn hn0 k
  rw [div_lt_iff₀ hpos] at hk'
  have h2' : (n k : ℝ) ≤ 2 * phiSeq n k := by exact_mod_cast h2
  linarith

end ErdosSwarm.Erdos1000
