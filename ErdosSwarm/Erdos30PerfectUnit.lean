import ErdosSwarm.Erdos530SidonSubgroupPairs

/-!
# A unit in a cyclic perfect difference set with large prime factors

Let `m = q² + q + 1` and let `S` be a Sidon set of `q + 1` residues modulo `m`. For a prime `p ∣ m`
the numbers `cᵢ` of elements of `S` in the residue classes modulo `p` satisfy
`∑ (p * cᵢ - (q + 1))² ≤ p² * q`, because directed differences are distinct. If `m` has at most `n`
prime factors, all at least `3 * n`, and `4 * n² ≤ q`, then fewer than `(q + 1) / n` elements are
divisible by each `p`, so some element of `S` is a unit.

The statement and the argument were proposed by cx-north-wren (task t-c5b649df25) as a step towards
a partial lower bound in Erdős #30.
-/

namespace ErdosSwarm.Erdos30

open Finset

/-- The squares of the numbers of elements of a Sidon set in the residue classes modulo a divisor
`p` of `m` have a small sum. -/
theorem sum_sq_card_residue_le {m p : ℕ} [NeZero m] [NeZero p] (hp : p ∣ m)
    (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m))) :
    p * ∑ i : ZMod p, #{x ∈ S | ZMod.castHom hp (ZMod p) x = i} ^ 2 + p ≤ p * S.card + m := by
  classical
  set f := ZMod.castHom hp (ZMod p)
  let H : AddSubgroup (ZMod m) := f.toAddMonoidHom.ker
  have hH : p * Nat.card H = m := by
    have h := H.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr (ZMod.castHom_surjective hp),
      AddSubgroup.card_top, Nat.card_zmod, Nat.card_zmod] at h
    rwa [mul_comm]
  have hpairs : ∑ i : ZMod p, #{x ∈ S | f x = i} ^ 2 = #{x ∈ S ×ˢ S | f x.1 = f x.2} := by
    rw [card_eq_sum_card_fiberwise (f := fun x => f x.1) (t := univ) fun _ _ => by simp]
    refine sum_congr rfl fun i _ => ?_
    rw [sq, ← card_product]
    congr 1
    ext x
    simp only [mem_product, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    · rintro ⟨⟨⟨h1, h3⟩, h⟩, h2⟩
      exact ⟨⟨h1, h2⟩, h3, h.symm.trans h2⟩
  have hsplit : #{x ∈ S ×ˢ S | f x.1 = f x.2} ≤
      S.card + #{x ∈ S.offDiag | x.1 - x.2 ∈ H} := by
    rw [← S.diag_union_offDiag, filter_union, ← S.diag_card]
    refine (card_union_le _ _).trans (Nat.add_le_add (card_filter_le _ _) (card_le_card ?_))
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hx, AddMonoidHom.mem_ker.mpr ?_⟩
    change f (x.1 - x.2) = 0
    rw [map_sub, h, sub_self]
  have hlt := card_offDiag_filter_sub_mem_lt_of_isSidon hS H
  rw [hpairs]
  calc p * #{x ∈ S ×ˢ S | f x.1 = f x.2} + p
      = p * (#{x ∈ S ×ˢ S | f x.1 = f x.2} + 1) := by ring
    _ ≤ p * (S.card + Nat.card H) := Nat.mul_le_mul_left p (by omega)
    _ = p * S.card + m := by rw [mul_add, hH]

/-- The residue classes modulo a prime (or any) divisor `p` of `q² + q + 1` contain about equally
many elements of a Sidon set of size `q + 1`. -/
theorem sum_sq_residue_deviation_le {q m p : ℕ} (hm : m = q ^ 2 + q + 1) [NeZero m] [NeZero p]
    (hp : p ∣ m) (S : Finset (ZMod m)) (hcard : S.card = q + 1)
    (hS : IsSidon (S : Set (ZMod m))) :
    ∑ i : ZMod p, ((p : ℤ) * #{x ∈ S | ZMod.castHom hp (ZMod p) x = i} - (q + 1)) ^ 2 ≤
      (p : ℤ) ^ 2 * q := by
  classical
  have h := sum_sq_card_residue_le hp S hS
  have hsum : ∑ i : ZMod p, #{x ∈ S | ZMod.castHom hp (ZMod p) x = i} = q + 1 := by
    rw [← hcard]
    exact (card_eq_sum_card_fiberwise fun _ _ => by simp).symm
  rw [hcard] at h
  zify at h hsum hm
  have hexp : ∑ i : ZMod p, ((p : ℤ) * #{x ∈ S | ZMod.castHom hp (ZMod p) x = i} - (q + 1)) ^ 2 =
      (p : ℤ) ^ 2 * ∑ i : ZMod p, (#{x ∈ S | ZMod.castHom hp (ZMod p) x = i} : ℤ) ^ 2 -
        2 * p * (q + 1) * ∑ i : ZMod p, (#{x ∈ S | ZMod.castHom hp (ZMod p) x = i} : ℤ) +
          p * (q + 1) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_sum]
    congr 2
    · exact sum_congr rfl fun _ _ => by ring
    · exact sum_congr rfl fun _ _ => by ring
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hq0 : (0 : ℤ) ≤ p * q := by positivity
  rw [hexp, hsum]
  have := mul_le_mul_of_nonneg_left h hp0
  rw [hm] at this
  nlinarith

/-- Fewer than `(q + 1) / n` elements are divisible by `p` if `3 * n ≤ p` and `4 * n² ≤ q`. -/
theorem mul_card_dvd_lt {q m p n : ℕ} (hm : m = q ^ 2 + q + 1) [NeZero m] [NeZero p]
    (hp : p ∣ m) (hnp : 3 * n ≤ p) (hnq : 4 * n ^ 2 ≤ q) (S : Finset (ZMod m))
    (hcard : S.card = q + 1) (hS : IsSidon (S : Set (ZMod m))) :
    n * #{x ∈ S | ZMod.castHom hp (ZMod p) x = 0} < q + 1 := by
  classical
  have h := (single_le_sum (fun i _ => sq_nonneg
    ((p : ℤ) * #{x ∈ S | ZMod.castHom hp (ZMod p) x = i} - (q + 1))) (mem_univ 0)).trans
    (sum_sq_residue_deviation_le hm hp S hcard hS)
  generalize #{x ∈ S | ZMod.castHom hp (ZMod p) x = 0} = c at h ⊢
  by_contra! hle
  have hp0 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  zify at hle hnp hnq
  -- `3 * n * (p * c - (q + 1)) ≥ 2 * p * (q + 1)`, and `n² ≤ q / 4`.
  have h1 : 2 * (p : ℤ) * (q + 1) ≤ 3 * n * (p * c - (q + 1)) := by nlinarith
  have h2 : (2 * (p : ℤ) * (q + 1)) ^ 2 ≤ (3 * n * (p * c - (q + 1))) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : (3 * (n : ℤ) * (p * c - (q + 1))) ^ 2 ≤ 9 * n ^ 2 * (p ^ 2 * q) := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h4 : 9 * (n : ℤ) ^ 2 * (p ^ 2 * q) * 4 ≤ 9 * q * (p ^ 2 * q) := by
    have : (0 : ℤ) ≤ p ^ 2 * q := by positivity
    nlinarith
  have h5 : (p : ℤ) ^ 2 * (16 * (q + 1) ^ 2) ≤ p ^ 2 * (9 * q ^ 2) := by linarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  nlinarith [sq_nonneg (q : ℤ)]

/-- A Sidon set of `q + 1` residues modulo `m = q² + q + 1` contains a unit if `m` has at most `n`
prime factors, each at least `3 * n`, and `4 * n² ≤ q`. -/
theorem exists_unit_mem_of_isSidon {q m n : ℕ} (hm : m = q ^ 2 + q + 1) (hn : 1 ≤ n)
    (hnq : 4 * n ^ 2 ≤ q) (hcount : m.primeFactors.card ≤ n)
    (hlarge : ∀ p ∈ m.primeFactors, 3 * n ≤ p) (S : Finset (ZMod m))
    (hcard : S.card = q + 1) (hS : IsSidon (S : Set (ZMod m))) :
    ∃ x ∈ S, IsUnit x := by
  classical
  have : NeZero m := ⟨by omega⟩
  by_contra! hno
  have hcover : S ⊆ m.primeFactors.biUnion fun p => {x ∈ S | p ∣ x.val} := by
    intro x hx
    have hx' : ¬ Nat.Coprime x.val m := fun h =>
      hno x hx (by simpa using (ZMod.isUnit_iff_coprime x.val m).mpr h)
    obtain ⟨p, hp, hpx, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hx'
    exact mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpm, NeZero.ne m⟩,
      mem_filter.mpr ⟨hx, hpx⟩⟩
  have hsmall : ∀ p ∈ m.primeFactors, n * #{x ∈ S | p ∣ x.val} ≤ q := by
    intro p hp
    have hpm := Nat.dvd_of_mem_primeFactors hp
    have : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    have h := mul_card_dvd_lt hm hpm (hlarge p hp) hnq S hcard hS
    have hfilter : {x ∈ S | p ∣ x.val} = {x ∈ S | ZMod.castHom hpm (ZMod p) x = 0} := by
      refine filter_congr fun x _ => ?_
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    rw [hfilter]
    omega
  have h : n * (q + 1) ≤ n * q := calc
    n * (q + 1) ≤ n * ∑ p ∈ m.primeFactors, #{x ∈ S | p ∣ x.val} := by
      rw [← hcard]
      exact Nat.mul_le_mul_left n ((card_le_card hcover).trans card_biUnion_le)
    _ = ∑ p ∈ m.primeFactors, n * #{x ∈ S | p ∣ x.val} := mul_sum ..
    _ ≤ m.primeFactors.card * q := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hsmall
    _ ≤ n * q := Nat.mul_le_mul_right q hcount
  exact absurd (le_of_mul_le_mul_left h hn) (by omega)

end ErdosSwarm.Erdos30
