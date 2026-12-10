import Mathlib
import FormalConjectures.ErdosProblems.«1190»

/-!
# Erdős #1190: pairwise disjoint residue classes with distinct moduli `> 1` have `∑ 1 / n < 1`

FC `Erdos1190.erdos_1190.variants.lt_one` (Mirsky–Newman): if `m ≥ 1`, every `n ∈ S` exceeds `m`
and no integer lies in two of the classes `a n (mod n)`, then `∑ n ∈ S, 1 / n < 1`.

* Let `L = ∏ n ∈ S, n` and `b n = a n % n ∈ [0, n)`. The class of `n` meets `[0, L)` in the
  `L / n` numbers `b n + n * j`, `j < L / n`. The classes are disjoint, so `∑ L / n ≤ L`, i.e.
  `∑ 1 / n ≤ 1`.
* If `∑ 1 / n = 1`, the classes cover `[0, L)`. Let `N = max S ≥ 2` and `ζ` a primitive `N`-th
  root of unity. Then `0 = ∑ k < L, ζ ^ k = ∑ n ∈ S, ζ ^ b n * ∑ j < L / n, (ζ ^ n) ^ j`. For
  `n < N`, `ζ ^ n ≠ 1` and `(ζ ^ n) ^ (L / n) = 1`, so the inner sum is `0`. The term `n = N`
  is `ζ ^ b N * (L / N) ≠ 0`, a contradiction.
-/

open Finset

namespace ErdosSwarm.Erdos1190

/-- The residue of `a` modulo `n`, as a natural number. -/
def res (a : ℤ) (n : ℕ) : ℕ := (a % (n : ℤ)).toNat

theorem res_lt {a : ℤ} {n : ℕ} (hn : 0 < n) : res a n < n := by
  have h0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have h1 : a % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  unfold res; omega

theorem res_modEq (a : ℤ) {n : ℕ} (hn : 0 < n) : ((res a n : ℕ) : ℤ) ≡ a [ZMOD n] := by
  have h0 : 0 ≤ a % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  unfold res
  rw [Int.toNat_of_nonneg h0]
  exact Int.mod_modEq a n

/-- The members `b + n * j`, `j < L / n`, of a residue class in `[0, L)`. -/
def cls (L n b : ℕ) : Finset ℕ := (range (L / n)).image (fun j => b + n * j)

theorem cls_card {L n b : ℕ} (hn : 0 < n) : (cls L n b).card = L / n := by
  unfold cls
  rw [card_image_of_injective _ (fun x y h => by
    simpa [hn.ne'] using (Nat.add_left_cancel h : n * x = n * y)), card_range]

theorem cls_subset {L n b : ℕ} (hn : 0 < n) (hb : b < n) (hL : n ∣ L) :
    cls L n b ⊆ range L := by
  intro k hk
  simp only [cls, mem_image, mem_range] at hk ⊢
  obtain ⟨j, hj, rfl⟩ := hk
  obtain ⟨q, rfl⟩ := hL
  rw [Nat.mul_div_cancel_left _ hn] at hj
  have : n * j + n ≤ n * q := by nlinarith
  linarith

theorem modEq_of_mem_cls {L n b k : ℕ} (hk : k ∈ cls L n b) : (k : ℤ) ≡ b [ZMOD n] := by
  simp only [cls, mem_image] at hk
  obtain ⟨j, -, rfl⟩ := hk
  push_cast
  exact (Int.modEq_iff_dvd.2 ⟨-(j : ℤ), by ring⟩)

/-- Sum of `ζ ^ k` over a class: `ζ ^ b * ∑ j < L / n, (ζ ^ n) ^ j`. -/
theorem sum_cls {L n b : ℕ} (hn : 0 < n) (ζ : ℂ) :
    ∑ k ∈ cls L n b, ζ ^ k = ζ ^ b * ∑ j ∈ range (L / n), (ζ ^ n) ^ j := by
  unfold cls
  rw [sum_image (fun x _ y _ h => by
    simpa [hn.ne'] using (Nat.add_left_cancel h : n * x = n * y)), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, pow_mul]

/-- A geometric sum of an `M`-th root of unity other than `1` vanishes. -/
theorem geom_sum_eq_zero_of_pow {x : ℂ} {M : ℕ} (hx : x ≠ 1) (hM : x ^ M = 1) :
    ∑ j ∈ range M, x ^ j = 0 := by
  rw [geom_sum_eq hx M, hM, sub_self, zero_div]

/-- Mirsky–Newman: pairwise disjoint residue classes with distinct moduli `> 1`. -/
theorem sum_inv_lt_one (S : Finset ℕ) (a : ℕ → ℤ) (hS : ∀ n ∈ S, 2 ≤ n)
    (hdisj : ∀ n ∈ S, ∀ n' ∈ S, n ≠ n' → ¬ ∃ x : ℤ, x ≡ a n [ZMOD n] ∧ x ≡ a n' [ZMOD n']) :
    (∑ n ∈ S, (n : ℝ)⁻¹) < 1 := by
  have hpos : ∀ n ∈ S, 0 < n := fun n hn => by have := hS n hn; omega
  set L := ∏ n ∈ S, n with hLdef
  have hLpos : 0 < L := prod_pos hpos
  have hdvd : ∀ n ∈ S, n ∣ L := fun n hn => dvd_prod_of_mem _ hn
  set C : ℕ → Finset ℕ := fun n => cls L n (res (a n) n) with hC
  have hCdisj : (S : Set ℕ).PairwiseDisjoint C := by
    intro n hn n' hn' hne
    rw [Function.onFun, disjoint_left]
    intro k hk hk'
    exact hdisj n hn n' hn' hne ⟨k, (modEq_of_mem_cls hk).trans (res_modEq _ (hpos n hn)),
      (modEq_of_mem_cls hk').trans (res_modEq _ (hpos n' hn'))⟩
  have hsub : S.biUnion C ⊆ range L := biUnion_subset.2 fun n hn =>
    cls_subset (hpos n hn) (res_lt (hpos n hn)) (hdvd n hn)
  have hcard : (S.biUnion C).card = ∑ n ∈ S, L / n := by
    rw [card_biUnion hCdisj]
    exact sum_congr rfl fun n hn => cls_card (hpos n hn)
  -- `∑ 1 / n = (∑ L / n) / L`.
  have hreal : (∑ n ∈ S, (n : ℝ)⁻¹) = ((∑ n ∈ S, L / n : ℕ) : ℝ) / L := by
    rw [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun n hn => ?_
    rw [Nat.cast_div (hdvd n hn) (by exact_mod_cast (hpos n hn).ne')]
    field_simp
  have hLR : (0 : ℝ) < L := by exact_mod_cast hLpos
  have hle : (∑ n ∈ S, L / n) ≤ L := by
    rw [← hcard]; simpa using card_le_card hsub
  rcases (lt_or_eq_of_le hle) with hlt | heq
  · rw [hreal, div_lt_one hLR]; exact_mod_cast hlt
  exfalso
  -- The classes cover `[0, L)`.
  have hcover : S.biUnion C = range L :=
    eq_of_subset_of_card_le hsub (by rw [hcard, heq, card_range])
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; simp [hLdef] at heq
    · exact h
  set N := S.max' hne with hN
  have hNS : N ∈ S := max'_mem S hne
  have hN2 : 2 ≤ N := hS N hNS
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ N :=
    ⟨_, Complex.isPrimitiveRoot_exp N (by omega)⟩
  have hζ1 : ζ ≠ 1 := hζ.ne_one (by omega)
  have hζL : ζ ^ L = 1 := (hζ.pow_eq_one_iff_dvd L).2 (hdvd N hNS)
  have htot : ∑ k ∈ range L, ζ ^ k = 0 := geom_sum_eq_zero_of_pow hζ1 hζL
  rw [← hcover, sum_biUnion hCdisj] at htot
  have hterm : ∀ n ∈ S, n ≠ N → ∑ k ∈ C n, ζ ^ k = 0 := by
    intro n hn hnN
    have hnlt : n < N := lt_of_le_of_ne (le_max' S n hn) hnN
    have hζn : ζ ^ n ≠ 1 := by
      intro h
      have := Nat.le_of_dvd (hpos n hn) ((hζ.pow_eq_one_iff_dvd n).1 h)
      omega
    have hpow : (ζ ^ n) ^ (L / n) = 1 := by
      rw [← pow_mul, Nat.mul_div_cancel' (hdvd n hn), hζL]
    rw [hC, sum_cls (hpos n hn), geom_sum_eq_zero_of_pow hζn hpow, mul_zero]
  rw [sum_eq_single_of_mem N hNS hterm, hC, sum_cls (hpos N hNS), hζ.pow_eq_one] at htot
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at htot
  have hζb : ζ ^ res (a N) N ≠ 0 := pow_ne_zero _ (hζ.ne_zero (by omega))
  have hLN : ((L / N : ℕ) : ℂ) ≠ 0 := by
    have : 0 < L / N := Nat.div_pos (Nat.le_of_dvd hLpos (hdvd N hNS)) (hpos N hNS)
    exact_mod_cast this.ne'
  exact mul_ne_zero hζb hLN htot

/-- FC `erdos_1190.variants.lt_one`. -/
theorem erdos_1190_lt_one : type_of% @_root_.Erdos1190.erdos_1190.variants.lt_one := by
  intro m hm S a hS hdisj
  exact sum_inv_lt_one S a (fun n hn => by have := hS n hn; omega) hdisj

end ErdosSwarm.Erdos1190
