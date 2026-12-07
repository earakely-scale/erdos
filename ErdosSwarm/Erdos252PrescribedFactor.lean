import ErdosSwarm.Erdos252PrimeTuples

/-!
# Prescribing a factor in the last cofactor of Erdős #252

For each `d` coprime to `k!`, we arrange `n/k + 1 = d*u` with `u` coprime to
`d*M!`. The Chinese remainder theorem supplies the initial residue. The
prime `(k-1)`-tuples hypothesis makes the earlier cofactors prime on that progression.
-/

namespace ErdosSwarm.Erdos252

open Finset
open scoped Nat

/-- Choose a positive multiple of `(k!)^k` which is zero at the small primes
away from `d` and is `d-1` modulo `d²`. -/
private theorem exists_cofactor_residue {k d : ℕ} (hd : 0 < d) (hdk : d.Coprime k !)
    (M : ℕ) : ∃ x > 0, (k !) ^ k ∣ x ∧ x + 1 ≡ d [MOD d ^ 2] ∧
      ∀ p : ℕ, p.Prime → p ≤ M → ¬p ∣ d → p ∣ x := by
  let primes := (range (M + 1)).filter fun p : ℕ => p.Prime ∧ ¬p ∣ d
  let P := ∏ p ∈ primes, p
  let F := (k !) ^ k * P
  have hP : P.Coprime d := Nat.coprime_prod_left_iff.mpr fun p hp =>
    (mem_filter.mp hp).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  have hPpos : 0 < P := prod_pos fun p hp => (mem_filter.mp hp).2.1.pos
  have hFpos : 0 < F := Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) hPpos
  have hF : F.Coprime (d ^ 2) := ((hdk.symm.pow_left k).mul_left hP).pow_right 2
  let y := Nat.chineseRemainder hF 0 (d - 1)
  let x := (y : ℕ) + F * d ^ 2
  have hFx : F ∣ x := dvd_add (Nat.modEq_zero_iff_dvd.mp y.property.1) (dvd_mul_right _ _)
  have hxd : x ≡ d - 1 [MOD d ^ 2] := Nat.add_mul_modulus_modEq_iff.mpr y.property.2
  refine ⟨x, by dsimp only [x]; positivity, (dvd_mul_right _ _).trans hFx, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel hd] using hxd.add_right 1
  · intro p hp hpM hpd
    have hpmem : p ∈ primes := mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpd⟩
    exact (dvd_prod_of_mem id hpmem).trans ((dvd_mul_left P _).trans hFx)

/-- Throughout the progression, dividing the last cofactor by `d` leaves a
number congruent to one modulo `d` and free of prime factors up to `M`. -/
private theorem split_last_cofactor {d x M : ℕ} (hd : 0 < d)
    (hxd : x + 1 ≡ d [MOD d ^ 2])
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ M → ¬p ∣ d → p ∣ x) (t : ℕ) :
    ∃ u : ℕ, x * (d ^ 2 * t + 1) + 1 = d * u ∧ u.Coprime (d * M !) := by
  let q := x * (d ^ 2 * t + 1) + 1
  have ht : d ^ 2 * t + 1 ≡ 1 [MOD d ^ 2] := Nat.ModEq.modulus_mul_add
  have hq : q ≡ d [MOD d ^ 2] := by
    exact ((ht.mul_left x).add_right 1).trans (by simpa only [mul_one] using hxd)
  obtain ⟨u, hu⟩ := (hq.dvd_iff (dvd_pow_self d (by decide : 2 ≠ 0))).mpr (dvd_refl d)
  have hu₁ : u ≡ 1 [MOD d] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    simpa only [← hu, mul_one, ← pow_two] using hq
  refine ⟨u, hu, Nat.coprime_of_dvd' fun p hp hpu hpM => ?_⟩
  by_cases hpd : p ∣ d
  · exact (hu₁.dvd_iff hpd).mp hpu
  · have hpx := hsmall p hp (hp.dvd_factorial.mp ((hp.dvd_mul.mp hpM).resolve_left hpd)) hpd
    have hpq : p ∣ q := hu ▸ hpu.trans (dvd_mul_left u d)
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpx _)).mp hpq

/-- The prime `(k-1)`-tuples hypothesis allows any prescribed factor `d` coprime
to `k!` in the last cofactor, with the quotient coprime to both `d` and `M!`. -/
theorem stirling_pattern_with_prescribed_factor {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hdk : d.Coprime k !)
    (hp : ∀ (a : Fin (k - 1) → ℕ+) (b : Fin (k - 1) → ℕ),
      (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, (a i * n + b i).Prime}) (M N : ℕ) :
    ∃ n ≥ N, (k !) ^ k ∣ n ∧ (∀ j ∈ Ico 1 k, (n / j + 1).Prime) ∧
      ∃ u : ℕ, n / k + 1 = d * u ∧ u.Coprime (d * M !) := by
  obtain ⟨x, hx, hbase, hxd, hsmall⟩ := exists_cofactor_residue hd hdk M
  have hkpos : 0 < k := by omega
  have hD : (k !) ^ k ∣ k * x := hbase.trans (dvd_mul_left x k)
  have hjD (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) : j ∣ k * x := by
    obtain ⟨hj₀, hjk⟩ := mem_Icc.mp hj
    exact (Nat.dvd_factorial hj₀ (by omega : j ≤ k)).trans
      ((dvd_pow_self _ hkpos.ne').trans hD)
  have hlocal (p : ℕ) (hp' : p.Prime) (hp₂ : p ∣ d ^ 2) (j : ℕ)
      (hj : j ∈ Icc 1 (k - 1)) : ¬p ∣ k * x / j + 1 := by
    have hpd := hp'.dvd_of_dvd_pow hp₂
    have hkp : k < p := lt_of_not_ge fun hpk =>
      (Nat.not_coprime_of_dvd_of_dvd hp'.one_lt hpd (hp'.dvd_factorial.mpr hpk)) hdk
    have hpx : p ∣ x + 1 := (hxd.dvd_iff hp₂).mpr hpd
    have hpkx : p ∣ k * x + k := by simpa [mul_add] using dvd_mul_of_dvd_right hpx k
    intro hjbad
    have hpadd : p ∣ k * x + j := by
      simpa only [mul_add, Nat.mul_div_cancel' (hjD j hj), mul_one] using
        dvd_mul_of_dvd_right hjbad j
    have hdiff : p ∣ k - j := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hpkx hpadd
    obtain ⟨_, hjk⟩ := mem_Icc.mp hj
    have := Nat.le_of_dvd (by omega : 0 < k - j) hdiff
    omega
  obtain ⟨t, hN, hprime⟩ := prime_tuple_pattern_on_progression (Nat.mul_pos hkpos hx)
    (pow_pos hd 2) hjD hlocal hp N
  refine ⟨_, hN, hD.trans (dvd_mul_right _ _), fun j hj => hprime j ?_, ?_⟩
  · obtain ⟨hj₀, hjk⟩ := mem_Ico.mp hj
    exact mem_Icc.mpr ⟨hj₀, by omega⟩
  · rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ hkpos]
    exact split_last_cofactor hd hxd hsmall t

end ErdosSwarm.Erdos252
