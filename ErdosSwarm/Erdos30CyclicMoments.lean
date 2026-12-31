import Mathlib

/-!
# Projective moments on the Singer cycle

Put m = q² + q + 1. At a primitive m-th root t we use the three
coordinates 1, tⁱ and t^((q+1)i). The extra factor t^(2i) in the sum
accounts for normalizing a homogeneous product of degree 2(q−1).
Every monomial sums to zero by a geometric series. This gives a
one-point omission bound of the form used in Erdos30UniqueGap, and
also higher moments when more points are omitted.
-/

namespace ErdosSwarm.Erdos30

open Finset

variable {K ι : Type*} [Field K] {q : ℕ} {t : K}

private theorem frequency_not_dvd (hq : 2 ≤ q) (u v : ℕ) (huv : u + v ≤ 2*(q-1)) :
    ¬ q^2+q+1 ∣ 2+u+(q+1)*v := by
  rintro ⟨k, hk⟩
  have hu : u + v + 2 ≤ 2*q := by omega
  have hmax : 2+u+(q+1)*v < (q^2+q+1)*2 := by
    nlinarith [Nat.mul_le_mul_left q (show v+2 ≤ 2*q by omega)]
  have hk1 : k = 1 := by
    have : k < 2 := Nat.lt_of_mul_lt_mul_left (hk ▸ hmax)
    interval_cases k <;> simp_all
  rw [hk1, mul_one] at hk
  rcases le_or_gt q v with h | h
  · nlinarith [Nat.mul_le_mul_left q h]
  · nlinarith [Nat.mul_le_mul_left q (show v+1 ≤ q by omega)]

/-- The moment of a product of arbitrary linear forms in the three
normalized coordinates vanishes up to the complementary degree. -/
theorem sum_cyclic_moment_eq_zero (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (s : Finset ι) (a b c : ι → K) (u v : ℕ) (huv : s.card + u + v ≤ 2*(q-1)) :
    ∑ i ∈ range (q^2+q+1), t^((2+u+(q+1)*v)*i) *
      ∏ j ∈ s, (a j + b j*t^i + c j*t^((q+1)*i)) = 0 := by
  classical
  induction s using Finset.induction_on generalizing u v with
  | empty =>
    simp only [card_empty, zero_add] at huv
    let e := 2+u+(q+1)*v
    have hne : t^e ≠ 1 := by
      rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ← ht.eq_orderOf]
      exact frequency_not_dvd hq u v huv
    have hpow : (t^e)^(q^2+q+1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ht.pow_eq_one, one_pow]
    simp only [prod_empty, mul_one, pow_mul]
    exact (mul_eq_zero.mp ((geom_sum_mul (t^e) (q^2+q+1)).trans
      (sub_eq_zero.mpr hpow))).resolve_right (sub_ne_zero.mpr hne)
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at huv
    let F (i : ℕ) := ∏ k ∈ s, (a k + b k*t^i + c k*t^((q+1)*i))
    have step (i : ℕ) :
        t^((2+u+(q+1)*v)*i) * (∏ k ∈ insert j s, (a k + b k*t^i + c k*t^((q+1)*i))) =
          a j * (t^((2+u+(q+1)*v)*i) * F i) +
          b j * (t^((2+(u+1)+(q+1)*v)*i) * F i) +
          c j * (t^((2+u+(q+1)*(v+1))*i) * F i) := by
      rw [prod_insert hj, show (2+(u+1)+(q+1)*v)*i = (2+u+(q+1)*v)*i+i by ring,
        show (2+u+(q+1)*(v+1))*i = (2+u+(q+1)*v)*i+(q+1)*i by ring, pow_add, pow_add]
      unfold F
      ring
    simp only [step, sum_add_distrib, ← mul_sum, F]
    rw [ih u v (by omega), ih (u+1) v (by omega), ih u (v+1) (by omega)]
    simp

/-- A set of shifts whose translates of the normalized trace line miss
just one point has at least 2q−1 elements. -/
theorem trace_cover_card_le (hq : 2 ≤ q) (ht : IsPrimitiveRoot t (q^2+q+1))
    (S : Finset (ZMod (q^2+q+1)))
    (hS : ∀ k : ℕ, ↑k ∈ S ↔ 1+t^k+t^((q+1)*k) = 0)
    (T : Finset (ZMod (q^2+q+1))) (z : ZMod (q^2+q+1))
    (hz : ∀ x, (∀ j ∈ T, x+j ∉ S) ↔ x = z) :
    2*q ≤ T.card + 1 := by
  have : NeZero (q^2+q+1) := ⟨by omega⟩
  by_contra! h
  have he := sum_cyclic_moment_eq_zero hq ht T (fun _ => 1)
    (fun j => t^j.val) (fun j => t^((q+1)*j.val)) 0 0 (by omega)
  have test (i : ℕ) : t^((2+0+(q+1)*0)*i) *
      (∏ j ∈ T, (1+t^j.val*t^i+t^((q+1)*j.val)*t^((q+1)*i))) ≠ 0 ↔
      (i : ZMod (q^2+q+1)) = z := by
    rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (ht.ne_zero (by omega))),
      prod_ne_zero_iff, ← hz]
    apply forall_congr' fun j => forall_congr' fun _ => ?_
    have hj := hS (j.val+i)
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_comm j, mul_add, pow_add, pow_add] at hj
    exact not_congr hj.symm
  rw [sum_eq_single z.val] at he
  · exact (test z.val).mpr (ZMod.natCast_zmod_val z) he
  · intro i hi hne
    exact not_ne_iff.mp fun hn => hne (by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)] using
        congrArg ZMod.val ((test i).mp hn))
  · exact fun hn => False.elim (hn (mem_range.mpr z.val_lt))

end ErdosSwarm.Erdos30
