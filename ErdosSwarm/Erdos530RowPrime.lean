import ErdosSwarm.Erdos530RowProjection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Cast

/-!
# Choosing the prime for rows in Erdős problem 530: display (5)

Lean version of display (5) in "Finding the prime", Theorem 2 of
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2. For a finite set `X` of integer row
labels and a finite set `Q` of primes, reducing `X` modulo `q` loses at most the number of
unordered pairs of labels congruent modulo `q`, and the primes of `Q` dividing a positive
difference `y - x` have product at most `y - x`. Hence

`∑ q ∈ Q, (|X| - |X mod q|) * log q ≤ ∑_{x < y} log (y - x) ≤ (|X| choose 2) * log D`

when all differences are at most `D`, and some `q ∈ Q` loses at most
`(|X| choose 2) * log D / (|Q| * log Q₀)` rows if every prime of `Q` is at least `Q₀`
(`exists_prime_lost_rows_le`). Keeping one row per residue class modulo that prime
(`exists_sidon_subset_of_int_rows_mod`; `exists_sidon_subset_of_int_rows_zmod` counts the classes
in `ZMod p`) and applying inequality (3)
(`Erdos530RowProjection.exists_sidon_subset_of_int_rows`) gives
`exists_prime_sidon_subset_of_int_rows`, a finite form of (4).

Display (5) only counts the prime divisors of the label differences. The prime number theorem
enters the note in the next step and is not in this file: the number of primes in `[Q, (1 + η) Q]`,
which the note uses to conclude that some prime `q ∼ √(3kL/2)` loses `o(k)` rows, and hence the
asymptotic (4). `ErdosSwarm.Erdos530RowChebyshev` chooses the prime in Lean without that input,
by Chebyshev's bounds in a window `(Q₁, μ Q₁]` with `μ > 2`, at the cost of a smaller constant.
Inequality (2) with the gcd count (Lean-checked in `ErdosSwarm.Erdos530RowGcd`)
and the integer model for real labels (a paper proof) are not in this file either.
-/

namespace ErdosSwarm.Erdos530RowPrime

open Finset

/-- Display (5), counted over ordered pairs: twice the weighted number of rows lost modulo the
primes of `Q` is at most the sum of `log |y - x|` over ordered pairs of distinct labels. -/
theorem two_mul_sum_lost_rows_mul_log_le (X : Finset ℤ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    2 * ∑ q ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * Real.log q ≤
      ∑ z ∈ X.offDiag, Real.log ((z.2 - z.1).natAbs : ℝ) := by
  classical
  have h1 : ∀ q ∈ Q,
      2 * (((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * Real.log q) ≤
        ∑ z ∈ X.offDiag, if (q : ℤ) ∣ z.2 - z.1 then Real.log q else 0 := by
    intro q _
    have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have hc := Erdos530RowProjection.two_mul_card_le_image_add_collisions X
      (fun x : ℤ => x % (q : ℤ))
    have hsub : (X.offDiag.filter fun z => z.1 % (q : ℤ) = z.2 % (q : ℤ)) ⊆
        X.offDiag.filter fun z => (q : ℤ) ∣ z.2 - z.1 := by
      intro z hz
      rw [mem_filter] at hz ⊢
      exact ⟨hz.1, Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hz.2.symm)⟩
    have hc' := hc.trans (Nat.add_le_add_left (card_le_card hsub) _)
    have hcR : (2 : ℝ) * X.card ≤ 2 * ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ) +
        ((X.offDiag.filter fun z => (q : ℤ) ∣ z.2 - z.1).card : ℝ) := by exact_mod_cast hc'
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    nlinarith
  calc 2 * ∑ q ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * Real.log q
      = ∑ q ∈ Q,
          2 * (((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * Real.log q) := by
        rw [mul_sum]
    _ ≤ ∑ q ∈ Q, ∑ z ∈ X.offDiag, if (q : ℤ) ∣ z.2 - z.1 then Real.log q else 0 :=
        sum_le_sum h1
    _ = ∑ z ∈ X.offDiag, ∑ q ∈ Q, if (q : ℤ) ∣ z.2 - z.1 then Real.log q else 0 := sum_comm
    _ ≤ ∑ z ∈ X.offDiag, Real.log ((z.2 - z.1).natAbs : ℝ) := by
        refine sum_le_sum fun z hz => ?_
        have hne : z.2 - z.1 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp hz).2.2.symm
        have hn : 0 < (z.2 - z.1).natAbs := Int.natAbs_pos.mpr hne
        rw [← sum_filter]
        have hdvd : ∏ q ∈ Q.filter (fun q : ℕ => (q : ℤ) ∣ z.2 - z.1), q ∣ (z.2 - z.1).natAbs :=
          Finset.prod_primes_dvd _ (fun q hq => (hQ q (mem_filter.mp hq).1).prime)
            (fun q hq => Int.natCast_dvd.mp (mem_filter.mp hq).2)
        have hle := Nat.le_of_dvd hn hdvd
        have hpos : ∀ q ∈ Q.filter (fun q : ℕ => (q : ℤ) ∣ z.2 - z.1), (q : ℝ) ≠ 0 := by
          intro q hq
          exact_mod_cast (hQ q (mem_filter.mp hq).1).ne_zero
        rw [← Real.log_prod hpos]
        have hprodpos : (0 : ℝ) < ∏ q ∈ Q.filter (fun q : ℕ => (q : ℤ) ∣ z.2 - z.1), (q : ℝ) :=
          prod_pos fun q hq => by exact_mod_cast (hQ q (mem_filter.mp hq).1).pos
        refine Real.log_le_log hprodpos ?_
        rw [← Nat.cast_prod]
        exact_mod_cast hle

/-- **Display (5).** If all differences of the integer labels `X` are at most `D`, then
`∑ q ∈ Q, (|X| - |X mod q|) * log q ≤ (|X| choose 2) * log D` for every finite set `Q` of
primes. -/
theorem sum_lost_rows_mul_log_le (X : Finset ℤ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (D : ℕ)
    (hD : ∀ x ∈ X, ∀ y ∈ X, y - x ≤ (D : ℤ)) :
    ∑ q ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * Real.log q ≤
      (X.card.choose 2 : ℝ) * Real.log D := by
  have h := two_mul_sum_lost_rows_mul_log_le X Q hQ
  have hbound : ∑ z ∈ X.offDiag, Real.log ((z.2 - z.1).natAbs : ℝ) ≤
      ∑ _z ∈ X.offDiag, Real.log D := by
    refine sum_le_sum fun z hz => ?_
    obtain ⟨h1, h2, hne⟩ := mem_offDiag.mp hz
    have hn : 0 < (z.2 - z.1).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hle : (z.2 - z.1).natAbs ≤ D := by
      have a1 := hD _ h1 _ h2
      have a2 := hD _ h2 _ h1
      omega
    exact Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hle)
  rw [sum_const, offDiag_card, nsmul_eq_mul] at hbound
  have hcast : ((X.card * X.card - X.card : ℕ) : ℝ) = 2 * (X.card.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    ring
  rw [hcast] at hbound
  linarith

/-- Some prime of `Q` loses few rows: if every prime of the nonempty set `Q` is at least `Q₀` and
all differences of the labels are at most `D`, then for some `q ∈ Q`
`(|X| - |X mod q|) * (|Q| * log Q₀) ≤ (|X| choose 2) * log D`. -/
theorem exists_prime_lost_rows_le (X : Finset ℤ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hne : Q.Nonempty) (Q₀ : ℕ) (hQ₀ : ∀ q ∈ Q, Q₀ ≤ q) (D : ℕ)
    (hD : ∀ x ∈ X, ∀ y ∈ X, y - x ≤ (D : ℤ)) :
    ∃ q ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) *
      (Q.card * Real.log Q₀) ≤ (X.card.choose 2 : ℝ) * Real.log D := by
  classical
  have h := sum_lost_rows_mul_log_le X Q hQ D hD
  obtain ⟨q, hq, hmin⟩ := exists_min_image Q
    (fun q : ℕ => (X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) hne
  refine ⟨q, hq, le_trans ?_ h⟩
  have hlost : ∀ q' ∈ Q, 0 ≤ (X.card : ℝ) - ((X.image fun x : ℤ => x % (q' : ℤ)).card : ℝ) := by
    intro q' _
    have : (X.image fun x : ℤ => x % (q' : ℤ)).card ≤ X.card := card_image_le
    have : ((X.image fun x : ℤ => x % (q' : ℤ)).card : ℝ) ≤ X.card := by exact_mod_cast this
    linarith
  calc ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) * (Q.card * Real.log Q₀)
      = ∑ _q' ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q : ℤ)).card : ℝ)) *
          Real.log Q₀ := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ q' ∈ Q, ((X.card : ℝ) - ((X.image fun x : ℤ => x % (q' : ℤ)).card : ℝ)) *
          Real.log q' := by
        refine sum_le_sum fun q' hq' => ?_
        have hlogle : Real.log Q₀ ≤ Real.log q' := by
          rcases Nat.eq_zero_or_pos Q₀ with h0 | h0
          · rw [h0]
            simpa using Real.log_natCast_nonneg q'
          · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hQ₀ q' hq')
        exact mul_le_mul (hmin q' hq') hlogle (Real.log_natCast_nonneg Q₀) (hlost q' hq')

/-- Inequality (3) of Theorem 2 at a prime that does not separate all the row labels: keep one
row in each residue class modulo `p`. With `k` rows, `k'` residue classes and offsets below
`L ≤ p * (p - 1)`, at most `(k - k') * L` points are discarded, and
`Erdos530RowProjection.exists_sidon_subset_of_int_rows` applies to the rest. -/
theorem exists_sidon_subset_of_int_rows_mod {p : ℕ} [Fact p.Prime] {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      2 * p * (p - 1) * (B.card -
          ((B.image x).card - ((B.image x).image fun n : ℤ => n % (p : ℤ)).card) * L) ≤
        2 * p ^ 2 * (p - 1) * S.card + B.card * ((B.image x).card - 1) * (L + p - 2) := by
  classical
  -- one label in each residue class
  obtain ⟨X', hX'X', hX'inj, hX'img⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (f := fun n : ℤ => n % (p : ℤ))
      ((B.image x : Finset ℤ) : Set ℤ) ((B.image x).image fun n : ℤ => n % (p : ℤ)) (by
        intro r hr
        obtain ⟨n, hn, rfl⟩ := mem_image.mp (mem_coe.mp hr)
        exact ⟨n, mem_coe.mpr hn, rfl⟩)
  have hX'X : X' ⊆ B.image x := coe_subset.mp hX'X'
  have hX'card : X'.card = ((B.image x).image fun n : ℤ => n % (p : ℤ)).card := by
    rw [← hX'img, card_image_of_injOn hX'inj]
  have hB'sub : B.filter (fun a => x a ∈ X') ⊆ B := filter_subset _ _
  have hB'img : (B.filter fun a => x a ∈ X').image x = X' := by
    ext n
    constructor
    · intro hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      exact (mem_filter.mp ha).2
    · intro hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp (hX'X hn)
      exact mem_image_of_mem x (mem_filter.mpr ⟨ha, hn⟩)
  -- the discarded points
  have hlost : (B.filter fun a => ¬ x a ∈ X').card ≤ L * ((B.image x).card - X'.card) := by
    have h1 := card_le_mul_card_image (f := x) (B.filter fun a => ¬ x a ∈ X') L (by
      intro n _
      have hle : ((B.filter fun a => ¬ x a ∈ X').filter fun a => x a = n).card ≤
          (range L).card := by
        refine card_le_card_of_injOn j ?_ ?_
        · intro a ha
          have ha' := (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).1
          exact mem_coe.mpr (mem_range.mpr (hj a ha'))
        · intro a ha b hb hab
          have ha' := mem_filter.mp (mem_coe.mp ha)
          have hb' := mem_filter.mp (mem_coe.mp hb)
          exact hinj a (mem_filter.mp ha'.1).1 b (mem_filter.mp hb'.1).1
            (ha'.2.trans hb'.2.symm) hab
      rwa [card_range] at hle)
    have h2 : ((B.filter fun a => ¬ x a ∈ X').image x) ⊆ B.image x \ X' := by
      intro n hn
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hn
      obtain ⟨haB, hax⟩ := mem_filter.mp ha
      exact mem_sdiff.mpr ⟨mem_image_of_mem x haB, hax⟩
    have h3 := card_sdiff_add_card_eq_card hX'X
    have h4 := card_le_card h2
    exact h1.trans (Nat.mul_le_mul_left L (by omega))
  have hsplit := card_filter_add_card_filter_not (s := B) (fun a => x a ∈ X')
  -- inequality (3) on the kept rows
  obtain ⟨S, hSB, hS, hcard⟩ := Erdos530RowProjection.exists_sidon_subset_of_int_rows
    (B.filter fun a => x a ∈ X') x j L hL (fun a ha => hj a (hB'sub ha))
    (fun a ha b hb hab => hX'inj (mem_coe.mpr (mem_filter.mp ha).2) (mem_coe.mpr (mem_filter.mp hb).2)
      ((ZMod.intCast_eq_intCast_iff' _ _ _).mp hab))
    (fun a ha b hb => hinj a (hB'sub ha) b (hB'sub hb))
    (fun a ha b hb c hc d hd => hsum a (hB'sub ha) b (hB'sub hb) c (hB'sub hc) d (hB'sub hd))
  refine ⟨S, hSB.trans hB'sub, hS, ?_⟩
  rw [hB'img] at hcard
  rw [← hX'card]
  have hkk : X'.card ≤ (B.image x).card := card_le_card hX'X
  have hNN : (B.filter fun a => x a ∈ X').card ≤ B.card := card_le_card hB'sub
  have hkeep : B.card - ((B.image x).card - X'.card) * L ≤ (B.filter fun a => x a ∈ X').card := by
    rw [mul_comm]
    omega
  calc 2 * p * (p - 1) * (B.card - ((B.image x).card - X'.card) * L)
      ≤ 2 * p * (p - 1) * (B.filter fun a => x a ∈ X').card := Nat.mul_le_mul_left _ hkeep
    _ ≤ 2 * p ^ 2 * (p - 1) * S.card +
          (B.filter fun a => x a ∈ X').card * (X'.card - 1) * (L + p - 2) := hcard
    _ ≤ 2 * p ^ 2 * (p - 1) * S.card + B.card * ((B.image x).card - 1) * (L + p - 2) :=
        Nat.add_le_add_left
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul hNN (Nat.sub_le_sub_right hkk 1))) _

/-- The number of residue classes modulo `p` of a finite set of integers is the same counted by
remainders in `ℤ` or by images in `ZMod p`. -/
theorem card_image_emod_eq_card_image_intCast (X : Finset ℤ) (p : ℕ) :
    (X.image fun n : ℤ => n % (p : ℤ)).card = (X.image fun n : ℤ => (n : ZMod p)).card := by
  have himage : (X.image fun n : ℤ => (n : ZMod p)) =
      (X.image fun n : ℤ => n % (p : ℤ)).image fun n : ℤ => (n : ZMod p) := by
    rw [image_image]
    refine image_congr fun n _ => ?_
    exact (ZMod.intCast_mod n p).symm
  rw [himage]
  refine (card_image_of_injOn ?_).symm
  intro r hr s hs hrs
  obtain ⟨m, -, rfl⟩ := mem_image.mp (mem_coe.mp hr)
  obtain ⟨n, -, rfl⟩ := mem_image.mp (mem_coe.mp hs)
  have h := (ZMod.intCast_eq_intCast_iff' _ _ _).mp hrs
  simpa only [Int.emod_emod] using h

/-- `exists_sidon_subset_of_int_rows_mod` with the number `k'` of residue classes of the labels
counted in `ZMod p`: `k' = (B.image fun a => (x a : ZMod p)).card`. -/
theorem exists_sidon_subset_of_int_rows_zmod {p : ℕ} [Fact p.Prime] {α : Type*}
    [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ) (hL : L ≤ p * (p - 1))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ S ⊆ B, IsSidon (S : Set α) ∧
      2 * p * (p - 1) * (B.card -
          ((B.image x).card - (B.image fun a => (x a : ZMod p)).card) * L) ≤
        2 * p ^ 2 * (p - 1) * S.card + B.card * ((B.image x).card - 1) * (L + p - 2) := by
  classical
  have h := exists_sidon_subset_of_int_rows_mod B x j L hL hj hinj hsum
  have hk : (B.image fun a => (x a : ZMod p)).card =
      ((B.image x).image fun n : ℤ => n % (p : ℤ)).card := by
    rw [card_image_emod_eq_card_image_intCast, image_image]
    rfl
  rwa [hk]

/-- **A finite form of (4)**, with the prime count as the only missing input. Let `B` have row
coordinates `(x, j)` with integer labels of differences at most `D` and offsets below `L`, and
let `Q` be a nonempty finite set of primes `q ≥ Q₀` with `L ≤ q * (q - 1)`. Then some `q ∈ Q`
loses `ℓ` rows with `ℓ * (|Q| * log Q₀) ≤ (k choose 2) * log D`, and `B` has a Sidon subset `S`
with `2 * q * (q - 1) * (N - ℓ * L) ≤ 2 * q ^ 2 * (q - 1) * |S| + N * (k - 1) * (L + q - 2)`. -/
theorem exists_prime_sidon_subset_of_int_rows {α : Type*} [AddCommMonoid α]
    (B : Finset α) (x : α → ℤ) (j : α → ℕ) (L : ℕ)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) (hne : Q.Nonempty) (Q₀ : ℕ) (hQ₀ : ∀ q ∈ Q, Q₀ ≤ q)
    (hLQ : ∀ q ∈ Q, L ≤ q * (q - 1)) (D : ℕ) (hD : ∀ a ∈ B, ∀ b ∈ B, x b - x a ≤ (D : ℤ))
    (hj : ∀ a ∈ B, j a < L)
    (hinj : ∀ a ∈ B, ∀ b ∈ B, x a = x b → j a = j b → a = b)
    (hsum : ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d →
      x a + x b = x c + x d ∧ j a + j b = j c + j d) :
    ∃ q ∈ Q, ∃ ℓ : ℕ,
      (ℓ : ℝ) * (Q.card * Real.log Q₀) ≤ ((B.image x).card.choose 2 : ℝ) * Real.log D ∧
      ∃ S ⊆ B, IsSidon (S : Set α) ∧
        2 * q * (q - 1) * (B.card - ℓ * L) ≤
          2 * q ^ 2 * (q - 1) * S.card + B.card * ((B.image x).card - 1) * (L + q - 2) := by
  classical
  obtain ⟨q, hq, hlost⟩ := exists_prime_lost_rows_le (B.image x) Q hQ hne Q₀ hQ₀ D (by
    intro m hm n hn
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hm
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hn
    exact hD a ha b hb)
  have : Fact q.Prime := ⟨hQ q hq⟩
  refine ⟨q, hq, (B.image x).card - ((B.image x).image fun n : ℤ => n % (q : ℤ)).card, ?_,
    exists_sidon_subset_of_int_rows_mod B x j L (hLQ q hq) hj hinj hsum⟩
  rwa [Nat.cast_sub card_image_le]

end ErdosSwarm.Erdos530RowPrime
