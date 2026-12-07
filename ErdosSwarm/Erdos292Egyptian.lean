import FormalConjectures.ErdosProblems.«292»

/-!
# Erdős Problem 292: closure properties of the Egyptian-fraction set `A`

FC's `Erdos292.A` is the set of `n` such that `1 = ∑_{m ∈ S} 1/m` for some `S ⊆ [1, n]` with
`n ∈ S`. Three `research solved` variants of FC 292.lean are elementary:

* `mul_mem` (Straus, `erdos_292.variants.mul`): `A` is closed under multiplication. If `S` works
  for `m` and `T` for `n`, then `(S \ {m}) ∪ m·T` works for `m n`: the elements of `m·T` are
  `≥ m`, larger than every element of `S \ {m}`, and `1/m = ∑_{t ∈ T} 1/(m t)`.
* `two_mul_mem` (van Doorn, `erdos_292.variants.two_mul`): if `1 < n ∈ A` then `2 n ∈ A`, via
  `{2} ∪ 2·S`. Here `1 ∉ S` (otherwise `S = {1}`), so `2 ∉ 2·S`.
* `not_isPrimePow` (`erdos_292.variants.prime_pow`): no prime power lies in `A`. If `n = p^k`
  (`k ≥ 1`) is the largest element of `S`, then it is the only element divisible by `p^k`, so
  `1/p^k` has `p`-adic valuation `-k`, strictly below that of every other term. The
  ultrametric inequality gives `v_p(1) = -k ≠ 0`.
-/

namespace ErdosSwarm.Erdos292

open _root_.Erdos292

/-- A set of positive integers with reciprocal sum `1` that contains `1` is `{1}`; so if it also
contains some `n ≠ 1`, it does not contain `1`. -/
theorem one_notMem {S : Finset ℕ} {n : ℕ} (hS : ∀ m ∈ S, 1 ≤ m) (hnS : n ∈ S) (hn : n ≠ 1)
    (hsum : ∑ m ∈ S, (1 : ℚ) / m = 1) : 1 ∉ S := by
  intro h1S
  have hpos : 0 < ∑ m ∈ S.erase 1, (1 : ℚ) / m := by
    refine Finset.sum_pos (fun m hm => ?_) ⟨n, Finset.mem_erase.2 ⟨hn, hnS⟩⟩
    have := hS m (Finset.mem_of_mem_erase hm)
    have : (0 : ℚ) < m := by exact_mod_cast this
    positivity
  have := Finset.add_sum_erase S (fun m : ℕ => (1 : ℚ) / m) h1S
  simp only [Nat.cast_one, div_one] at this
  linarith

/-- Straus: `A` is closed under multiplication. -/
theorem mul_mem {m n : ℕ} (hm : m ∈ A) (hn : n ∈ A) : m * n ∈ A := by
  obtain ⟨S, hS, hmS, hSs⟩ := hm
  obtain ⟨T, hT, hnT, hTs⟩ := hn
  have hm1 : 1 ≤ m := (Finset.mem_Icc.1 (hS hmS)).1
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (hT hnT)).1
  refine ⟨S.erase m ∪ T.image (m * ·), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have h := Finset.mem_Icc.1 (hS (Finset.mem_of_mem_erase hx))
      have : m ≤ m * n := Nat.le_mul_of_pos_right m hn1
      exact Finset.mem_Icc.2 ⟨h.1, by omega⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      have h := Finset.mem_Icc.1 (hT ht)
      exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
        Nat.mul_le_mul_left _ h.2⟩
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hnT)
  · have hdisj : Disjoint (S.erase m) (T.image (m * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx'
      have h1 := Finset.mem_Icc.1 (hS (Finset.mem_of_mem_erase hx))
      have h2 := (Finset.mem_Icc.1 (hT ht)).1
      have h3 := Finset.ne_of_mem_erase hx
      have : m ≤ m * t := Nat.le_mul_of_pos_right m h2
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm1 h)]
    have e1 : ∑ x ∈ S.erase m, (1 : ℚ) / x = 1 - 1 / m := by
      have := Finset.add_sum_erase S (fun x : ℕ => (1 : ℚ) / x) hmS
      rw [hSs] at this
      linarith
    have e2 : ∑ t ∈ T, (1 : ℚ) / ((m * t : ℕ) : ℚ) = (1 / m) * ∑ t ∈ T, (1 : ℚ) / t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [e1, e2, hTs]
    ring

/-- van Doorn: if `1 < n ∈ A` then `2 n ∈ A`. -/
theorem two_mul_mem {n : ℕ} (hn : n ∈ A) (h1 : 1 < n) : 2 * n ∈ A := by
  obtain ⟨S, hS, hnS, hsum⟩ := hn
  have h1S : 1 ∉ S :=
    one_notMem (fun m hm => (Finset.mem_Icc.1 (hS hm)).1) hnS (by omega) hsum
  have h2 : 2 ∉ S.image (2 * ·) := by
    intro h
    obtain ⟨m, hm, hm2⟩ := Finset.mem_image.1 h
    have : m = 1 := by omega
    exact h1S (this ▸ hm)
  refine ⟨insert 2 (S.image (2 * ·)), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_Icc.2 ⟨by norm_num, by omega⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hx
      have := Finset.mem_Icc.1 (hS hm)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hnS)
  · rw [Finset.sum_insert h2, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    have e : ∑ m ∈ S, (1 : ℚ) / ((2 * m : ℕ) : ℚ) = (1 / 2) * ∑ m ∈ S, (1 : ℚ) / m := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast
      ring
    rw [e, hsum]
    norm_num

/-- No prime power lies in `A`. -/
theorem not_isPrimePow {n : ℕ} (hn : n ∈ A) : ¬ IsPrimePow n := by
  rintro ⟨p, k, hp, hk, rfl⟩
  rw [← Nat.prime_iff] at hp
  have := Fact.mk hp
  obtain ⟨S, hS, hnS, hsum⟩ := hn
  set S' := S.erase (p ^ k) with hS'
  have hpk1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.one_lt
  -- the terms other than `1/p^k`, as values of a function positive everywhere
  let F : ℕ → ℚ := fun i => if i = 0 then 1 else 1 / (i : ℚ)
  have hFpos : ∀ i, 0 < F i := by
    intro i
    by_cases hi : i = 0
    · simp [F, hi]
    · have : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero hi
      simp only [F, hi, if_false]
      positivity
  have hS'pos : ∀ i ∈ S', i ≠ 0 := fun i hi =>
    Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 (hS (Finset.mem_of_mem_erase hi))).1
  have hrest : ∑ i ∈ S', F i = 1 - 1 / ((p ^ k : ℕ) : ℚ) := by
    rw [Finset.sum_congr rfl fun i hi => (if_neg (hS'pos i hi) : F i = 1 / (i : ℚ))]
    have := Finset.add_sum_erase S (fun x : ℕ => (1 : ℚ) / x) hnS
    rw [hsum] at this
    linarith
  have hFj : F (p ^ k) = ((p : ℚ) ^ k)⁻¹ := by
    have hpk0 : p ^ k ≠ 0 := by omega
    simp only [F]
    rw [if_neg hpk0]
    push_cast
    ring
  -- `S'` is nonempty, since `1/p^k ≠ 1`
  have hne : S'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hrest
    have : ((p ^ k : ℕ) : ℚ) = 1 := by
      have hq : ((p ^ k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ k ≠ 0)
      field_simp at hrest
      linarith
    exact absurd (by exact_mod_cast this : p ^ k = 1) (by omega)
  -- every other term has valuation `> -k`
  have hlt : padicValRat p (F (p ^ k)) < padicValRat p (∑ i ∈ S', F i) := by
    refine padicValRat.lt_sum_of_lt hne (fun i hi => ?_) hFpos
    have hi0 := hS'pos i hi
    have hile : i ≤ p ^ k := (Finset.mem_Icc.1 (hS (Finset.mem_of_mem_erase hi))).2
    have hine : i ≠ p ^ k := Finset.ne_of_mem_erase hi
    have hv : padicValNat p i < k := by
      by_contra hv
      push Not at hv
      have hdvd : p ^ k ∣ i := (pow_dvd_pow p hv).trans pow_padicValNat_dvd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hdvd
      omega
    rw [hFj, padicValRat.self_pow_inv]
    simp only [F, hi0, if_false, one_div, padicValRat.inv, padicValRat.of_nat]
    omega
  -- but `1 = 1/p^k + (the rest)` then has valuation `-k`
  have hsplit : (1 : ℚ) = F (p ^ k) + ∑ i ∈ S', F i := by
    rw [hrest, hFj]
    push_cast
    ring
  have hval := padicValRat.add_eq_of_lt (p := p) (by rw [← hsplit]; norm_num)
    (hFpos _).ne' (by rw [hrest]; exact (by rw [← hrest]; exact (Finset.sum_pos
      (fun i _ => hFpos i) hne).ne')) hlt
  rw [← hsplit, padicValRat.one, hFj, padicValRat.self_pow_inv] at hval
  omega

end ErdosSwarm.Erdos292
