import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős #5: local root counts for a pair of prime candidates

The conditional Erdős–Ricci theorem (`ErdosSwarm.Erdos5.erdos_ricci_of_sieveBound`) needs an upper
bound for the number of `p ≤ X` with `p` and `p + h` both prime. A Selberg-type sieve for that
count sifts the integers `n < X` by the condition `d ∣ n * (n + h)`. This file supplies the finite
local input that such a sieve needs, and nothing analytic.

* `rootCount h d` is `ρ_h(d)`, the number of residues `x < d` with `d ∣ x * (x + h)`.
* `rootCount_eq_prod`: for squarefree `d`, `ρ_h(d) = ∏_{p ∣ d} (if p ∣ h then 1 else 2)`. The
  Chinese remainder theorem (`ZMod.chineseRemainder`) makes `ρ_h` multiplicative on coprime
  arguments, and modulo a prime `p` the roots of `x (x + h)` are `0` and `-h`.
* `abs_pairCount_sub_le`: for every `d > 0` (squarefree or not) and every `X`,
  `|#{n < X : d ∣ n (n + h)} - X ρ_h(d) / d| ≤ ρ_h(d)`. The condition is periodic modulo `d`, so
  each complete period contributes exactly `ρ_h(d)` (`pairCount_mul`), and the final partial
  period contributes between `0` and `ρ_h(d)`.

No prime-pair estimate is assumed or proved here.
-/

open Finset

namespace ErdosSwarm.Erdos5

/-- `ρ_h(d)`: the number of residues `x < d` with `d ∣ x * (x + h)`. -/
def rootCount (h d : ℕ) : ℕ := ((range d).filter fun x => d ∣ x * (x + h)).card

/-- The number of `n < X` with `d ∣ n * (n + h)`. -/
def pairCount (h d X : ℕ) : ℕ := ((range X).filter fun n => d ∣ n * (n + h)).card

theorem rootCount_eq_pairCount (h d : ℕ) : rootCount h d = pairCount h d d := rfl

/-- For `d ≠ 0`, `ρ_h(d)` counts the roots of `x (x + h)` in `ZMod d`. -/
theorem rootCount_eq_natCard (h d : ℕ) [NeZero d] :
    rootCount h d = Nat.card {x : ZMod d // x * (x + h) = 0} := by
  rw [rootCount, ← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.val, ?_⟩
      invFun := fun n => ⟨(n.1 : ZMod d), ?_⟩
      left_inv := fun x => ?_
      right_inv := fun n => ?_ }
  · have hx := x.2
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa using hx
  · have hn := (mem_filter.1 n.2).2
    rw [← ZMod.natCast_eq_zero_iff] at hn
    push_cast at hn
    exact hn
  · ext
    simp
  · ext
    simp only [ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (mem_range.1 (mem_filter.1 n.2).1)

/-- `ρ_h` is multiplicative on coprime moduli (Chinese remainder theorem). -/
theorem rootCount_mul {h m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    rootCount h (m * n) = rootCount h m * rootCount h n := by
  have : NeZero m := ⟨hm⟩
  have : NeZero n := ⟨hn⟩
  have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  rw [rootCount_eq_natCard, rootCount_eq_natCard, rootCount_eq_natCard, ← Nat.card_prod]
  let e := ZMod.chineseRemainder hmn
  refine Nat.card_congr ((e.toEquiv.subtypeEquiv
    (q := fun y : ZMod m × ZMod n => y.1 * (y.1 + h) = 0 ∧ y.2 * (y.2 + h) = 0)
    fun x => ?_).trans (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => x * (x + h) = 0)
    (q := fun y : ZMod n => y * (y + h) = 0)))
  have he : e (x * (x + h)) = e x * (e x + h) := by
    rw [map_mul, map_add, map_natCast]
  change x * (x + h) = 0 ↔ ((e x).1 * ((e x).1 + h) = 0 ∧ (e x).2 * ((e x).2 + h) = 0)
  rw [← e.map_eq_zero_iff, he, Prod.ext_iff]
  simp

/-- Modulo a prime `p` the roots of `x (x + h)` are `0` and `-h`, which coincide iff `p ∣ h`. -/
theorem rootCount_prime {h p : ℕ} (hp : p.Prime) :
    rootCount h p = if p ∣ h then 1 else 2 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_natCard]
  have hiff : ∀ x : ZMod p, x * (x + h) = 0 ↔ x ∈ ({0, -(h : ZMod p)} : Finset (ZMod p)) := by
    intro x
    simp only [mem_insert, mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_finsetCard]
  split_ifs with hph
  · have : (h : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).2 hph
    simp [this]
  · have : (h : ZMod p) ≠ 0 := fun h0 => hph ((ZMod.natCast_eq_zero_iff h p).1 h0)
    rw [card_pair]
    exact (neg_ne_zero.2 this).symm

theorem rootCount_one (h : ℕ) : rootCount h 1 = 1 := by
  simp [rootCount]

/-- The product formula over a finite set of primes. -/
theorem rootCount_prod_primes (h : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rootCount h (∏ p ∈ s, p) = ∏ p ∈ s, if p ∣ h then 1 else 2 := by
  induction s using Finset.induction_on with
  | empty => simp [rootCount_one]
  | insert a s ha ih =>
    have hpa : a.Prime := hs a (mem_insert_self a s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [prod_insert ha, prod_insert ha, rootCount_mul hpa.ne_zero
      (prod_ne_zero_iff.2 fun p hp => (hs' p hp).ne_zero)
      (Nat.coprime_prod_right_iff.2 fun q hq =>
        (Nat.coprime_primes hpa (hs' q hq)).2 fun hEq => ha (hEq ▸ hq)),
      rootCount_prime hpa, ih hs']

/-- **Local root count.** For squarefree `d`,
`ρ_h(d) = ∏_{p ∣ d} (if p ∣ h then 1 else 2)`. -/
theorem rootCount_eq_prod {h d : ℕ} (hd : Squarefree d) :
    rootCount h d = ∏ p ∈ d.primeFactors, if p ∣ h then 1 else 2 := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hd]
  exact rootCount_prod_primes h _ fun p hp => Nat.prime_of_mem_primeFactors hp

/-- The condition `d ∣ n (n + h)` is periodic in `n` with period `d`. -/
theorem dvd_mul_add_periodic (h d : ℕ) :
    Function.Periodic (fun n => d ∣ n * (n + h)) d := by
  intro n
  have : (n + d) * (n + d + h) = n * (n + h) + d * (2 * n + d + h) := by ring
  simp only [this]
  exact propext (Nat.dvd_add_left (Dvd.intro _ rfl))

/-- One more complete period adds exactly `ρ_h(d)`. -/
theorem pairCount_add (h d X : ℕ) : pairCount h d (X + d) = pairCount h d X + rootCount h d := by
  rw [pairCount, range_eq_Ico, ← Ico_union_Ico_eq_Ico (Nat.zero_le X) (Nat.le_add_right X d),
    filter_union, card_union_of_disjoint (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
    Nat.filter_Ico_card_eq_of_periodic _ _ _ (dvd_mul_add_periodic h d), Nat.count_eq_card_filter_range,
    ← range_eq_Ico]
  rfl

/-- **Whole periods.** On `q` complete periods the count is exactly `q ρ_h(d)`. -/
theorem pairCount_mul (h d q : ℕ) : pairCount h d (q * d) = q * rootCount h d := by
  induction q with
  | zero => simp [pairCount]
  | succ q ih => rw [Nat.succ_mul, pairCount_add, ih, Nat.succ_mul]

theorem pairCount_mul_add (h d q r : ℕ) :
    pairCount h d (q * d + r) = q * rootCount h d + pairCount h d r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, add_right_comm, pairCount_add, ih, Nat.succ_mul]
    ring

theorem pairCount_mono (h d : ℕ) {X Y : ℕ} (hXY : X ≤ Y) : pairCount h d X ≤ pairCount h d Y :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 hXY))

/-- **Prefix error.** For every `d > 0`, `h` and `X`,
`|#{n < X : d ∣ n (n + h)} - X ρ_h(d) / d| ≤ ρ_h(d)`. -/
theorem abs_pairCount_sub_le {h d : ℕ} (hd : 0 < d) (X : ℕ) :
    |(pairCount h d X : ℝ) - X * rootCount h d / d| ≤ rootCount h d := by
  set q := X / d
  set r := X % d
  have hX : X = q * d + r := by rw [mul_comm]; exact (Nat.div_add_mod X d).symm
  have hr : r < d := Nat.mod_lt X hd
  have hc := pairCount_mul_add h d q r
  rw [← hX] at hc
  have hcr : pairCount h d r ≤ rootCount h d := pairCount_mono h d hr.le
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hXR : (X : ℝ) = q * d + r := by exact_mod_cast hX
  have hcR : (pairCount h d X : ℝ) = q * rootCount h d + pairCount h d r := by exact_mod_cast hc
  have hcrR : (pairCount h d r : ℝ) ≤ rootCount h d := by exact_mod_cast hcr
  have hrR : (r : ℝ) < d := by exact_mod_cast hr
  have hρ : (0 : ℝ) ≤ rootCount h d := Nat.cast_nonneg _
  have hsplit : (X : ℝ) * rootCount h d / d = q * rootCount h d + r * rootCount h d / d := by
    rw [hXR]
    field_simp
  have hfrac0 : 0 ≤ (r : ℝ) * rootCount h d / d := by positivity
  have hfrac1 : (r : ℝ) * rootCount h d / d ≤ rootCount h d := by
    rw [div_le_iff₀ hdR]
    nlinarith
  rw [hcR, hsplit, abs_sub_le_iff]
  constructor
  · linarith
  · have : (0 : ℝ) ≤ pairCount h d r := Nat.cast_nonneg _
    linarith

end ErdosSwarm.Erdos5
