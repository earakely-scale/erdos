import ErdosSwarm.Erdos28Mesh
import Mathlib.Data.Nat.Digits.Defs

/-!
# Base-four digit sets for Erdős problem 28

Splitting each base-four digit into two binary digits gives a unique expression
`n = x + 2*y` with `x,y ∈ radixCantor`. Adding two elements of `radixCantor`
instead produces exactly the numbers with digits in `{0,1,2}`. Counting these
two digit alphabets gives the exact sizes of their prefixes at powers of four.
-/

namespace ErdosSwarm.Erdos28

open Finset
open scoped Pointwise

/-- Natural numbers whose base-four digits are all strictly less than `b`. -/
def baseFourDigitsLT (b : ℕ) : Set ℕ := {n | ∀ d ∈ Nat.digits 4 n, d < b}

/-- The natural numbers with base-four digits in `{0,1}`. -/
def radixCantor : Set ℕ := baseFourDigitsLT 2

private theorem zero_mem_digits (b : ℕ) : 0 ∈ baseFourDigitsLT b := by
  simp [baseFourDigitsLT]

/-- Membership can be tested on the least significant digit and the quotient by four. -/
theorem mem_baseFourDigitsLT_iff_mod_div {b n : ℕ} (hb : 0 < b) :
    n ∈ baseFourDigitsLT b ↔ n % 4 < b ∧ n / 4 ∈ baseFourDigitsLT b := by
  by_cases hn : n = 0
  · simp [hn, zero_mem_digits, hb]
  · change (∀ d ∈ Nat.digits 4 n, d < b) ↔ _
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    simp [baseFourDigitsLT]

/-- Appending a base-four digit preserves the digit bound exactly when both parts satisfy it. -/
theorem four_mul_add_mem_baseFourDigitsLT {b x d : ℕ} (hb : 0 < b) (hd : d < 4) :
    4 * x + d ∈ baseFourDigitsLT b ↔ d < b ∧ x ∈ baseFourDigitsLT b := by
  rw [mem_baseFourDigitsLT_iff_mod_div hb, show (4 * x + d) % 4 = d by omega,
    show (4 * x + d) / 4 = x by omega]

/-- The low and high bits of each base-four digit determine the two summands. -/
theorem existsUnique_radixCantor_mixed (n : ℕ) :
    ∃! p : ℕ × ℕ, p.1 ∈ radixCantor ∧ p.2 ∈ radixCantor ∧ p.1 + 2 * p.2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · refine ⟨(0, 0), ⟨zero_mem_digits _, zero_mem_digits _, rfl⟩, ?_⟩
      rintro ⟨a, b⟩ ⟨_, _, hab⟩
      dsimp at hab
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, hu⟩ := ih (n / 4) (Nat.div_lt_self hn (by decide))
      dsimp at hxy
      refine ⟨(4 * x + n % 2, 4 * y + n % 4 / 2), ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨by omega, hx⟩
      · exact (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨by omega, hy⟩
      · dsimp
        omega
      · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
        dsimp at hab
        obtain ⟨ha₀, ha'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp ha
        obtain ⟨hb₀, hb'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp hb
        have heq := hu (a / 4, b / 4) ⟨ha', hb', by dsimp; omega⟩
        obtain ⟨hax, hby⟩ := Prod.mk.inj heq
        apply Prod.ext <;> dsimp <;> omega

/-- Adding two binary digit strings in base four gives precisely the strings
whose digits are `0`, `1`, or `2`. -/
theorem radixCantor_add_self : radixCantor + radixCantor = baseFourDigitsLT 3 := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · exact iff_of_true ⟨0, zero_mem_digits _, 0, zero_mem_digits _, rfl⟩ (zero_mem_digits _)
    · have high := ih (n / 4) (Nat.div_lt_self hn (by decide))
      constructor
      · rintro ⟨a, ha, b, hb, hab⟩
        change a + b = n at hab
        obtain ⟨ha₀, ha'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp ha
        obtain ⟨hb₀, hb'⟩ := (mem_baseFourDigitsLT_iff_mod_div (b := 2) (by decide)).mp hb
        have hsum : a / 4 + b / 4 = n / 4 := by omega
        exact (mem_baseFourDigitsLT_iff_mod_div (by decide)).mpr ⟨by omega,
          high.mp ⟨_, ha', _, hb', hsum⟩⟩
      · intro h
        obtain ⟨hd, hq⟩ := (mem_baseFourDigitsLT_iff_mod_div (by decide)).mp h
        obtain ⟨a, ha, b, hb, hab⟩ := high.mpr hq
        change a + b = n / 4 at hab
        let d := n % 4 / 2
        have hd₁ : d < 2 := by dsimp [d]; omega
        have hd₂ : n % 4 - d < 2 := by dsimp [d]; omega
        refine ⟨4 * a + d, (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨hd₁, ha⟩,
          4 * b + (n % 4 - d), (four_mul_add_mem_baseFourDigitsLT (by decide) (by omega)).mpr ⟨hd₂, hb⟩, ?_⟩
        dsimp [d]
        omega

/-- Each allowed low digit can be appended independently to every number
below the original cutoff. Appending `k` digits multiplies the count by `b^k`. -/
theorem prefixCount_baseFourDigitsLT_mul_pow_four (b q k : ℕ) (hb : 0 < b) (hb4 : b ≤ 4) :
    prefixCount (baseFourDigitsLT b) (q * 4 ^ k) = b ^ k * prefixCount (baseFourDigitsLT b) q := by
  classical
  let block (N : ℕ) := (range N).filter (· ∈ baseFourDigitsLT b)
  have hmem {n N : ℕ} : n ∈ block N ↔ n < N ∧ n ∈ baseFourDigitsLT b := by
    simp [block]
  have hcard (N : ℕ) : prefixCount (baseFourDigitsLT b) N = (block N).card := by
    rw [prefixCount, ← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [block, and_comm]
  simp only [hcard]
  induction k with
  | zero => simp
  | succ k ih =>
    have hcut : q * 4 ^ (k + 1) = (q * 4 ^ k) * 4 := by rw [pow_succ, Nat.mul_assoc]
    calc
      (block (q * 4 ^ (k + 1))).card = (block (q * 4 ^ k) ×ˢ range b).card := by
        refine card_bij' (fun n _ => (n / 4, n % 4)) (fun p _ => 4 * p.1 + p.2) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hlt, hd⟩ := hmem.mp hn
          rw [hcut] at hlt
          obtain ⟨hd, hq⟩ := (mem_baseFourDigitsLT_iff_mod_div hb).mp hd
          exact mem_product.mpr ⟨hmem.mpr ⟨show n / 4 < q * 4 ^ k by omega, hq⟩, mem_range.mpr hd⟩
        · rintro ⟨a, d⟩ hp
          obtain ⟨ha, hd⟩ := mem_product.mp hp
          obtain ⟨hlt : a < q * 4 ^ k, ha⟩ := hmem.mp ha
          have hd : d < b := mem_range.mp hd
          exact hmem.mpr ⟨show 4 * a + d < q * 4 ^ (k + 1) by rw [hcut]; omega,
            (four_mul_add_mem_baseFourDigitsLT hb (by omega)).mpr ⟨hd, ha⟩⟩
        · intro n _
          exact Nat.div_add_mod n 4
        · rintro ⟨a, d⟩ hp
          have hd : d < b := mem_range.mp (mem_product.mp hp).2
          apply Prod.ext <;> dsimp <;> omega
      _ = b ^ (k + 1) * (block q).card := by rw [card_product, card_range, ih, pow_succ]; ring

/-- A prefix of length `4^k` consists of all `k`-digit strings, padded with
leading zeros. Each of the `k` positions has `b` choices. -/
theorem prefixCount_baseFourDigitsLT (b k : ℕ) (hb : 0 < b) (hb4 : b ≤ 4) :
    prefixCount (baseFourDigitsLT b) (4 ^ k) = b ^ k := by
  simpa [prefixCount, zero_mem_digits] using
    prefixCount_baseFourDigitsLT_mul_pow_four b 1 k hb hb4

/-- Exact number of base-four binary digit strings below `4^k`. -/
theorem prefixCount_radixCantor_pow_four (k : ℕ) : prefixCount radixCantor (4 ^ k) = 2 ^ k :=
  prefixCount_baseFourDigitsLT 2 k (by decide) (by decide)

/-- Exact number of sums of two base-four binary digit strings below `4^k`. -/
theorem prefixCount_radixCantor_add_self_pow_four (k : ℕ) :
    prefixCount (radixCantor + radixCantor) (4 ^ k) = 3 ^ k := by
  rw [radixCantor_add_self]
  exact prefixCount_baseFourDigitsLT 3 k (by decide) (by decide)

end ErdosSwarm.Erdos28
