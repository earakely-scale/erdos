import ErdosSwarm.Erdos494SelfridgeStraus

/-!
# Erdős #494: `A` is determined by its `k`-sums when a prime `p > k` divides `|A|`

FC `Erdos494.erdos_494.variants.card_divisible_by_prime_gt_k` (category `research solved`,
Selfridge–Straus [SeSt58]): if `0 < k < p` with `p` prime, `p ∣ n`, and the finite sets
`A, B ⊆ ℂ` with `|A| = |B| = n` have the same multiset of `k`-subset sums, then `A = B`.

Write `p_t(A) = ∑_{a ∈ A} a ^ t` and `S_i(t) = ∑_{s ⊆ A, |s| = i} (∑ s) ^ t`.

* **Newton-type identity** (`newton`). For `i ≥ 1`,
  `i S_i(t) = ∑_{j < i} (-1)^j W_{i-1-j}(j+1)`, where
  `W_m(j) = ∑_{|s| = m} ∑_{a ∈ A} (∑ s + j a) ^ t = ∑_{v ≤ t} C(t,v) j^(t-v) S_m(v) p_(t-v)`.
  Proof: split `a ∈ A` into `a ∉ s` and `a ∈ s`. The pairs `(s, a ∉ s)` correspond to the pairs
  `(s ∪ {a}, a)` (`sum_insert_bij`), so `W_m(j+1) = V_{m+1}(j) + V_m(j+1)` with
  `V_m(j) = ∑_{|s|=m} ∑_{a ∈ s} (∑ s + j a) ^ t`. The alternating sum telescopes to
  `V_i(0) = i S_i(t)`.
* **Induction on `t`.** Suppose `p_v(A) = p_v(B)` for all `v < t`, where `t ≥ 1`. Then the
  identity gives `S_i(u)(A) = S_i(u)(B)` for all `i` and all `u < t` (`S_lower_eq`). For `u = t`,
  only the terms `v = t` (`p_0 = n`) and `v = 0` (`S_m(0) = C(n, m)`) can differ, so
  `Δ_i = S_i(t)(A) - S_i(t)(B)` satisfies
  `i Δ_i = ∑_{j < i} (-1)^j (n Δ_{i-1-j} + C(n, i-1-j) (j+1)^t D)` with `D = p_t(A) - p_t(B)`.
  Hence `i! Δ_i = M_i D` for integers `M_i` (`coeffM`, `factorial_mul_delta`).
* **Mod `p`.** If `p ∣ n` then `p ∣ C(n, r)` for `0 < r < p`, so
  `M_k ≡ (-1)^(k-1) (k-1)! k^t ≢ 0 (mod p)` for `0 < k < p` (`coeffM_ne_zero`).
  The hypothesis gives `Δ_k = 0`, so `D = 0`.

All power sums agree, so `A = B` by `ErdosSwarm.Erdos494.eq_of_psum_eq` (the `k = 2` module).
-/

namespace ErdosSwarm.Erdos494.PrimeDivisor

open Finset

/-- `S A i t = ∑_{s ⊆ A, |s| = i} (∑ s) ^ t`. -/
noncomputable def S (A : Finset ℂ) (i t : ℕ) : ℂ := ∑ s ∈ A.powersetCard i, (s.sum id) ^ t

/-- `V A t m j = ∑_{|s| = m} ∑_{a ∈ s} (∑ s + j a) ^ t`. -/
noncomputable def V (A : Finset ℂ) (t m j : ℕ) : ℂ :=
  ∑ s ∈ A.powersetCard m, ∑ a ∈ s, (s.sum id + j * a) ^ t

/-- `W A t m j = ∑_{|s| = m} ∑_{a ∈ A} (∑ s + j a) ^ t`. -/
noncomputable def W (A : Finset ℂ) (t m j : ℕ) : ℂ :=
  ∑ s ∈ A.powersetCard m, ∑ a ∈ A, (s.sum id + j * a) ^ t

/-- Pairs `(s, a)` with `|s| = m`, `a ∈ A \ s` correspond to pairs `(s', a)` with `|s'| = m + 1`,
`a ∈ s'`, via `s' = insert a s`. -/
theorem sum_insert_bij (A : Finset ℂ) (m : ℕ) (g : Finset ℂ → ℂ → ℂ) :
    ∑ s ∈ A.powersetCard m, ∑ a ∈ A \ s, g (insert a s) a =
      ∑ s ∈ A.powersetCard (m + 1), ∑ a ∈ s, g s a := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun y _ => ⟨y.1.erase y.2, y.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hsA, hcard⟩, haA, has⟩ := h
    exact ⟨⟨Finset.insert_subset haA hsA, by rw [Finset.card_insert_of_notMem has, hcard]⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hsA, hcard⟩, has⟩ := h
    exact ⟨⟨(Finset.erase_subset _ _).trans hsA, by rw [Finset.card_erase_of_mem has, hcard]; rfl⟩,
      hsA has, Finset.notMem_erase _ _⟩
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨s, a⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨s, a⟩ _
    rfl

/-- `W_m(j+1) = V_{m+1}(j) + V_m(j+1)`. -/
theorem W_succ (A : Finset ℂ) (t m j : ℕ) :
    W A t m (j + 1) = V A t (m + 1) j + V A t m (j + 1) := by
  have hsplit : W A t m (j + 1) =
      ∑ s ∈ A.powersetCard m, ∑ a ∈ A \ s, (s.sum id + ((j + 1 : ℕ) : ℂ) * a) ^ t +
        V A t m (j + 1) := by
    rw [W, V, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    exact (Finset.sum_sdiff (Finset.mem_powersetCard.1 hs).1).symm
  rw [hsplit]
  congr 1
  have := sum_insert_bij A m (fun s a => (s.sum id + (j : ℂ) * a) ^ t)
  rw [V, ← this]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a ha => ?_
  have has : a ∉ s := (Finset.mem_sdiff.1 ha).2
  rw [Finset.sum_insert has]
  push_cast
  simp only [id]
  ring

theorem V_zero_right (A : Finset ℂ) (t m : ℕ) : V A t m 0 = m * S A m t := by
  rw [V, S, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(Finset.mem_powersetCard.1 hs).2.symm]
  simp

theorem V_zero_left (A : Finset ℂ) (t j : ℕ) : V A t 0 j = 0 := by
  simp [V]

/-- Binomial expansion of `W`. -/
theorem W_expand (A : Finset ℂ) (t m j : ℕ) :
    W A t m j = ∑ v ∈ range (t + 1),
      (t.choose v : ℂ) * (j : ℂ) ^ (t - v) * S A m v * psum A (t - v) := by
  rw [W]
  have hin : ∀ s ∈ A.powersetCard m, ∑ a ∈ A, (s.sum id + (j : ℂ) * a) ^ t =
      ∑ v ∈ range (t + 1), (t.choose v : ℂ) * (j : ℂ) ^ (t - v) * (s.sum id) ^ v *
        psum A (t - v) := by
    intro s _
    simp_rw [add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [psum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow]
    ring
  rw [Finset.sum_congr rfl hin, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [S, Finset.mul_sum, Finset.sum_mul]

/-- **Newton-type identity**: `i S_i(t) = ∑_{j < i} (-1)^j W_{i-1-j}(j+1)`. -/
theorem newton (A : Finset ℂ) (t i : ℕ) :
    (i : ℂ) * S A i t = ∑ j ∈ range i, (-1 : ℂ) ^ j * W A t (i - 1 - j) (j + 1) := by
  set f : ℕ → ℂ := fun j => (-1 : ℂ) ^ j * V A t (i - j) j with hf
  have hterm : ∀ j ∈ range i, (-1 : ℂ) ^ j * W A t (i - 1 - j) (j + 1) = f j - f (j + 1) := by
    intro j hj
    have hj' := Finset.mem_range.1 hj
    have h1 : i - 1 - j + 1 = i - j := by omega
    have h2 : i - (j + 1) = i - 1 - j := by omega
    rw [W_succ, h1, hf]
    simp only [h2, pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub', hf]
  simp [V_zero_right, V_zero_left]

theorem S_zero_left (A : Finset ℂ) (u : ℕ) : S A 0 u = 0 ^ u := by
  simp [S]

theorem S_zero_right (A : Finset ℂ) (i : ℕ) : S A i 0 = (A.card.choose i : ℂ) := by
  simp [S]

/-- If the power sums below `t` agree, then so do all `S_i(u)` with `u < t`. -/
theorem S_lower_eq {A B : Finset ℂ} {t : ℕ} (h : ∀ v < t, psum A v = psum B v) :
    ∀ i, ∀ u < t, S A i u = S B i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [S_zero_left]
    · have hA := newton A u i
      have hB := newton B u i
      have hsum : ∑ j ∈ range i, (-1 : ℂ) ^ j * W A u (i - 1 - j) (j + 1) =
          ∑ j ∈ range i, (-1 : ℂ) ^ j * W B u (i - 1 - j) (j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [W_expand, W_expand]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv' := Finset.mem_range.1 hv
        rw [ih (i - 1 - j) (by omega) v (by omega), h (u - v) (by omega)]
      have hi' : (i : ℂ) ≠ 0 := by exact_mod_cast hi.ne'
      exact mul_left_cancel₀ hi' (by rw [hA, hB, hsum])

/-- The recursion for `Δ_i = S_i(t)(A) - S_i(t)(B)` once the power sums below `t ≥ 1` agree. -/
theorem delta_rec {A B : Finset ℂ} {n t : ℕ} (hA : A.card = n) (hB : B.card = n) (ht : 1 ≤ t)
    (h : ∀ v < t, psum A v = psum B v) (i : ℕ) :
    (i : ℂ) * (S A i t - S B i t) = ∑ j ∈ range i, (-1 : ℂ) ^ j *
      ((n : ℂ) * (S A (i - 1 - j) t - S B (i - 1 - j) t) +
        (n.choose (i - 1 - j) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ t * (psum A t - psum B t)) := by
  have hlow := S_lower_eq h
  rw [mul_sub, newton, newton, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_sub]
  congr 1
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [W_expand, W_expand, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ,
    Finset.sum_range_succ']
  have hmid : ∑ v ∈ range s, ((s + 1).choose (v + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (s + 1 - (v + 1)) *
        S A (i - 1 - j) (v + 1) * psum A (s + 1 - (v + 1)) =
      ∑ v ∈ range s, ((s + 1).choose (v + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) ^ (s + 1 - (v + 1)) *
        S B (i - 1 - j) (v + 1) * psum B (s + 1 - (v + 1)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := Finset.mem_range.1 hv
    rw [hlow (i - 1 - j) (v + 1) (by omega), h (s + 1 - (v + 1)) (by omega)]
  rw [hmid]
  have hA0 : psum A 0 = n := by simp [psum, hA]
  have hB0 : psum B 0 = n := by simp [psum, hB]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Nat.cast_one, one_mul, mul_one, hA0, hB0, S_zero_right, hA, hB]
  ring

/-- The integer coefficients `M_i` with `i! Δ_i = M_i D`. -/
def coeffM (n t : ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => ∑ j ∈ range (i + 1), (-1 : ℤ) ^ j *
      ((n : ℤ) * (i.descFactorial j : ℤ) * coeffM n t (i - j) +
        (i.factorial : ℤ) * (n.choose (i - j) : ℤ) * ((j + 1 : ℕ) : ℤ) ^ t)
  decreasing_by omega

theorem factorial_mul_delta {A B : Finset ℂ} {n t : ℕ} (hA : A.card = n) (hB : B.card = n)
    (ht : 1 ≤ t) (h : ∀ v < t, psum A v = psum B v) (i : ℕ) :
    (i.factorial : ℂ) * (S A i t - S B i t) = (coeffM n t i : ℂ) * (psum A t - psum B t) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | i
    · have h0 : (0 : ℂ) ^ t = 0 := zero_pow (by omega)
      simp [S_zero_left, coeffM, h0]
    · have hrec := delta_rec hA hB ht h (i + 1)
      simp only [Nat.add_sub_cancel] at hrec
      rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_left_comm, hrec, coeffM]
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have hfac : (i.factorial : ℂ) = ((i - j).factorial : ℂ) * (i.descFactorial j : ℂ) := by
        exact_mod_cast (Nat.factorial_mul_descFactorial hj').symm
      have hih := ih (i - j) (by omega)
      linear_combination ((-1 : ℂ) ^ j * (n : ℂ) * (S A (i - j) t - S B (i - j) t)) * hfac +
        ((-1 : ℂ) ^ j * (n : ℂ) * (i.descFactorial j : ℂ)) * hih

/-- If `p ∣ n` and `0 < r < p` then `p ∣ C(n, r)`. -/
theorem prime_dvd_choose {p n r : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hr0 : 0 < r) (hrp : r < p) :
    p ∣ n.choose r := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.choose_eq_zero_of_lt hr0]; exact dvd_zero p
  · have key := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr0] at key
    have hdvd : p ∣ n.choose r * r := key ▸ dvd_mul_of_dvd_left hpn _
    rcases (Nat.Prime.dvd_mul hp).1 hdvd with h | h
    · exact h
    · exact absurd (Nat.le_of_dvd hr0 h) (by omega)

/-- `M_k ≢ 0 (mod p)` when `0 < k < p` and `p ∣ n`. -/
theorem coeffM_ne_zero {p n t k : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hk0 : 0 < k) (hkp : k < p) :
    coeffM n t k ≠ 0 := by
  have := Fact.mk hp
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  intro h0
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) h0
  simp only [coeffM, Int.cast_zero] at hcast
  have hn : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hpn
  push_cast at hcast
  rw [Finset.sum_range_succ, Finset.sum_eq_zero] at hcast
  · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, hn, zero_mul, zero_add,
      mul_one] at hcast
    have hi : ((i.factorial : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd ((Nat.Prime.dvd_factorial hp).1 hd) (by omega)
    have hj : ((i + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    push_cast at hi hj
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero i (neg_ne_zero.2 one_ne_zero)) hi)
      (pow_ne_zero t hj)) (by linear_combination hcast)
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    have hc : ((n.choose (i - j) : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).2 (prime_dvd_choose hp hpn (by omega) (by omega))
    simp [hn, hc]

/-- Equal multisets of `k`-sums give equal `S_k(t)`. -/
theorem S_eq_of_sumMultiset_eq {A B : Finset ℂ} {k : ℕ}
    (h : Erdos494.sumMultiset A k = Erdos494.sumMultiset B k) (t : ℕ) : S A k t = S B k t := by
  have := congrArg (fun m : Multiset ℂ => (m.map (· ^ t)).sum) h
  simp only [Erdos494.sumMultiset, Multiset.map_map] at this
  exact this

/-- **Selfridge–Straus**: if a prime `p > k > 0` divides `|A| = |B|` and `A`, `B` have the same
multiset of `k`-sums, then `A = B`. -/
theorem eq_of_sumMultiset_eq {k n p : ℕ} (hp : p.Prime) (hk0 : 0 < k) (hkp : k < p)
    (hpn : p ∣ n) {A B : Finset ℂ} (hA : A.card = n) (hB : B.card = n)
    (h : Erdos494.sumMultiset A k = Erdos494.sumMultiset B k) : A = B := by
  apply eq_of_psum_eq
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [psum, hA, hB]
    · have key := factorial_mul_delta hA hB ht ih k
      rw [S_eq_of_sumMultiset_eq h t, sub_self, mul_zero] at key
      have hM : (coeffM n t k : ℂ) ≠ 0 := by exact_mod_cast coeffM_ne_zero hp hpn hk0 hkp
      exact sub_eq_zero.1 ((mul_eq_zero.1 key.symm).resolve_left hM)

theorem card_divisible_by_prime_gt_k :
    ∀ (k card p : ℕ), p.Prime → k ∈ Set.Ioo 0 p → p ∣ card → Erdos494.Erdos494Unique k card :=
  fun _ _ _ hp hk hpn _ _ hA hB h => eq_of_sumMultiset_eq hp hk.1 hk.2 hpn hA hB h

end ErdosSwarm.Erdos494.PrimeDivisor
