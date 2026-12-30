import ErdosSwarm.Erdos28LastDigits

/-!
# Erdős Problem 28 for sets with many representations of every number

Replace `A` by the union `A'` of the blocks `{d * a, ..., d * a + d - 1}` with `a ∈ A`. If `n / d`
and `n / d - 1` are both in `A + A`, then `n` has at least `d` ordered representations by `A'`. As
the counts of `A'` stay bounded if those of `A` are, Problem 28 holds if and only if it holds for
the sets that represent every large number at least `k` times, for any single choice of `k > 0`.

This is only a reformulation: it gives no new bound for the limsup.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

open private finite_compl_add_iff from ErdosSwarm.Erdos28FiniteObstruction

/-- If `n / d` and `n / d - 1` are sums of two elements of `A`, then `n` has at least `d` ordered
representations by the union of the blocks of length `d` that belong to `A`. -/
theorem le_sumRep_withLastDigits_range {d : ℕ} (hd : 0 < d) {A : Set ℕ} {n : ℕ} (hn : d ≤ n)
    (h : n / d ∈ A + A) (h' : n / d - 1 ∈ A + A) :
    d ≤ sumRep (withLastDigits d (range d) A) n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.1 h
  obtain ⟨a', ha', b', hb', hab'⟩ := Set.mem_add.1 h'
  have hs := Nat.mod_lt n hd
  have hq : 1 ≤ n / d := Nat.div_pos hn hd
  have h1 : d * a + d * b + n % d = n := by rw [← mul_add, hab, Nat.div_add_mod]
  have h2 : d * a' + d * b' + d + n % d = n := by
    rw [← mul_add, hab', ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hq,
      Nat.div_add_mod]
  have key : ∀ c ∈ A, ∀ t < d, d * c + t ∈ withLastDigits d (range d) A := by
    intro c hc t ht
    refine ⟨?_, mem_range.2 (Nat.mod_lt _ hd)⟩
    rwa [Nat.mul_add_div hd, Nat.div_eq_of_lt ht, add_zero]

  rw [sumRep_def]
  refine (card_range d).ge.trans (card_le_card_of_injOn (fun i => if i ≤ n % d then
    (d * a + i, d * b + (n % d - i)) else (d * a' + i, d * b' + (d + n % d - i))) ?_ ?_)
  · intro i hi
    have hi : i < d := mem_range.1 (mem_coe.1 hi)
    refine mem_coe.2 ((@mem_filter _ _ (_) _ _).2 ?_)
    dsimp only
    split_ifs with his
    · exact ⟨mem_antidiagonal.2 (by dsimp only; omega), key a ha i hi, key b hb _ (by omega)⟩
    · exact ⟨mem_antidiagonal.2 (by dsimp only; omega), key a' ha' i hi, key b' hb' _ (by omega)⟩
  · have hmod : ∀ i < d, (if i ≤ n % d then (d * a + i, d * b + (n % d - i))
        else (d * a' + i, d * b' + (d + n % d - i))).1 % d = i := by
      intro i hi
      split_ifs <;> simp [Nat.mod_eq_of_lt hi]
    intro i hi j hj hij
    rw [← hmod i (mem_range.1 (mem_coe.1 hi)), ← hmod j (mem_range.1 (mem_coe.1 hj))]
    exact congrArg (fun p : ℕ × ℕ => p.1 % d) hij

/-- **Many representations.** For every `k > 0`, Problem 28 holds if and only if it holds for the
sets that represent every large number at least `k` times. The right side is the open part. -/
theorem erdos_28_iff_many_representations {k : ℕ} (hk : 0 < k) :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (∀ᶠ n in atTop, k ≤ sumRep A n) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  refine ⟨fun h A hA => h A ((finite_compl_add_iff A).2 (hA.mono fun n hn => hk.trans_le hn)),
    fun h => ?_⟩
  refine (erdos_28_iff_withLastDigits hk (D := range k) fun r hr =>
    Finset.mem_add.2 ⟨0, mem_range.2 hk, r, hr, zero_add r⟩).2 fun A hA => h _ ?_

  -- the last number of each block shows that `A + A` is cofinite as well
  have hsum : ∀ᶠ q in atTop, q ∈ A + A := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((finite_compl_add_iff _).1 hA)
    refine eventually_atTop.2 ⟨N, fun q hq => ?_⟩
    have hle : q ≤ k * q := Nat.le_mul_of_pos_left q hk
    have hpos := hN (k * q + (k - 1)) (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_add.1 (not_not.1 fun hn =>
      (Nat.one_le_iff_ne_zero.1 hpos) ((sumRep_eq_zero_iff_not_mem_add _ _).2 hn))
    refine Set.mem_add.2 ⟨x / k, hx.1, y / k, hy.1, ?_⟩
    have h1 := Nat.div_add_mod x k
    have h2 := Nat.div_add_mod y k
    have h3 := Nat.mod_lt x hk
    have h4 := Nat.mod_lt y hk
    have h5 : k * (x / k + y / k) < k * (q + 1) := by rw [mul_add, mul_add]; omega
    have h6 : k * q < k * (x / k + y / k + 1) := by rw [mul_add, mul_add]; omega
    have h7 := Nat.lt_of_mul_lt_mul_left h5
    have h8 := Nat.lt_of_mul_lt_mul_left h6
    omega
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsum
  refine eventually_atTop.2 ⟨k * (N + 1), fun n hn => ?_⟩
  have h1 : N + 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).2 (by rwa [mul_comm])
  exact le_sumRep_withLastDigits_range hk ((Nat.le_mul_of_pos_right k N.succ_pos).trans hn)
    (hN _ (by omega)) (hN _ (by omega))

end ErdosSwarm.Erdos28
