import ErdosSwarm.Erdos955AliquotResidues
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Aliquot sums representable as sums of two squares

A prime congruent to three modulo four occurs with even exponent in each positive sum
of two squares. A finite set of such primes therefore gives a periodic sieve containing
every sum of two squares, including zero. The aliquot residue theorem transfers the
density of each sieve to its preimage. Taking sieves of arbitrarily small density gives
Troupe's density-zero conclusion for Erdős problem 955.

The pinned Formal Conjectures statement cites Lee Troupe, *Divisor sums representable
as the sum of two squares*, Proc. Amer. Math. Soc. (2020), 4189–4202.
-/

namespace ErdosSwarm.Erdos955

open Finset
open _root_.Erdos955 (s)

/-- Counting solutions to `P` below `m` counts the residues modulo `m` whose
least natural representatives satisfy `P`. -/
theorem card_filter_zmod_val_eq_count {m : ℕ} [NeZero m] (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun r : ZMod m => P r.val).card = Nat.count P m := by
  rw [Nat.count_eq_card_filter_range]
  apply card_nbij' ZMod.val (Nat.cast : ℕ → ZMod m)
  · intro r hr
    exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), (mem_filter.mp hr).2⟩
  · intro n hn
    obtain ⟨hnm, hPn⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_univ _, by rwa [ZMod.val_natCast_of_lt (mem_range.mp hnm)]⟩
  · intro r _
    exact ZMod.natCast_zmod_val r
  · intro n hn
    exact ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hn).1)

/-- A periodic predicate has the same natural density on aliquot sums as on the naturals. -/
theorem hasDensity_aliquot_of_periodic {P : ℕ → Prop} {m : ℕ} {d : ℝ} (hm : 0 < m)
    (hP : Function.Periodic P m) (hd : {n : ℕ | P n}.HasDensity d) :
    {n : ℕ | P (s n)}.HasDensity d := by
  classical
  let _ : NeZero m := ⟨hm.ne'⟩
  let R := univ.filter fun r : ZMod m => P r.val
  have hcard : R.card = Nat.count P m := card_filter_zmod_val_eq_count P
  rw [tendsto_nhds_unique hd (ErdosSwarm.Erdos929.hasDensity_of_periodic hm hP), ← hcard]
  simpa only [R, mem_filter, mem_univ, true_and, ZMod.val_natCast, hP.map_mod_nat] using
    hasDensity_aliquot_residues hm R

/-- If a prime congruent to three modulo four divides a sum of two squares, its square divides
the same sum. The divisibility holds at zero as well. -/
theorem prime_sq_dvd_of_dvd_sum_two_squares {q n : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (hn : ∃ a b : ℕ, n = a ^ 2 + b ^ 2) (hqn : q ∣ n) : q ^ 2 ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero _
  obtain ⟨k, hk⟩ := Nat.eq_sq_add_sq_iff.mp hn q (Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩) hq4
  have hpos := (Nat.pow_dvd_iff_le_padicValNat (k := 1) hq.ne_one hn0).mp (by simpa using hqn)
  exact (Nat.pow_dvd_iff_le_padicValNat hq.ne_one hn0).mpr (by omega)

/-- Troupe's sum-of-two-squares case of Erdős problem 955. -/
theorem hasDensity_zero_aliquot_sum_two_squares :
    {n : ℕ | ∃ a b : ℕ, s n = a ^ 2 + b ^ 2}.HasDensity 0 := by
  apply hasDensity_zero_of_arbitrarily_small_supersets
  intro ε hε
  let P : Set ℕ := {q | q.Prime ∧ (q : ZMod 4) = 3}
  obtain ⟨S, hS, d, hd, hden⟩ := exists_finset_no_prime_divides_once_density_lt
    (P := P) (fun _ hq => hq.1) (by
      intro Y B
      obtain ⟨S, hS, hsum⟩ := exists_finset_prime_reciprocals_in_residueClass_gt
        (by decide : 0 < 4) ((ZMod.isUnit_iff_coprime 3 4).mpr (by decide)) Y B
      exact ⟨S, fun q hq => ⟨⟨(hS q hq).1, (hS q hq).2.2⟩, (hS q hq).2.1⟩, hsum⟩) 0 hε
  have hm : 0 < ∏ q ∈ S, q ^ 2 := prod_pos fun q hq => pow_pos (hS q hq).1.1.pos 2
  refine ⟨_, d, ?_, hasDensity_aliquot_of_periodic hm (periodic_no_prime_divides_once S) hden, hd⟩
  intro n hn q hq hqn
  obtain ⟨hprime, hclass⟩ := (hS q hq).1
  exact prime_sq_dvd_of_dvd_sum_two_squares hprime
    ((ZMod.natCast_eq_natCast_iff' q 3 4).mp hclass) hn hqn

end ErdosSwarm.Erdos955
