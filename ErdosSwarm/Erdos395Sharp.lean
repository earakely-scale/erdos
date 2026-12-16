import Mathlib
import FormalConjectures.ErdosProblems.«395»

/-!
# Erdős #395: the rate `1 / n` is attained

FC `Erdos395.erdos_395.variants.sharp` states that the `≫ 1 / n` bound of Erdős #395 is best
possible: for every `n ≥ 1` some unit vectors `z₁, …, zₙ ∈ ℂ` have at most a `C / n` fraction of
sign patterns `ε ∈ {-1, 1}ⁿ` with `|ε₁z₁ + ⋯ + εₙzₙ| ≤ √2`.

**Argument.** Take `z = 1` on the first `a = ⌊n/2⌋` coordinates and `z = i` on the other
`b = n − a` (`zSharp`). The signed sum is `A + B i` with integers `A = ∑_{k<a} εₖ` and
`B = ∑_{k≥a} εₖ` (`sum_zSharp`). If `A² + B² ≤ 2`, then `|A|, |B| ≤ 1`, so the number of `+1`
entries in each block is `⌊m/2⌋` or `⌈m/2⌉` for that block's length `m` (`sum_pm_one`). Each
block allows at most `2 C(m, ⌊m/2⌋)` choices (`card_filter_half_le`), so the count is at most
`4 C(a, ⌊a/2⌋) C(b, ⌊b/2⌋)` (`signedSumCount_zSharp_le`). Induction on
`(k+1) C(2k+2, k+1) = 2(2k+1) C(2k, k)` gives `C(2k, k)² (2k+1) ≤ 16ᵏ`
(`centralBinom_sq_mul_le`), hence `C(m, ⌊m/2⌋)² (m+1) ≤ 4ᵐ` (`choose_half_sq_mul_le`). With
`n² ≤ 4 (a+1)(b+1)` this gives `count · n ≤ 8 · 2ⁿ`, so `C = 8` (`sharp`).
-/

namespace ErdosSwarm.Erdos395

open _root_.Erdos395 Finset


/-- `C(2k, k)² (2k+1) ≤ 16ᵏ`. -/
theorem centralBinom_sq_mul_le (k : ℕ) : k.centralBinom ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.succ_mul_centralBinom_succ k
    have hk : 0 < (k + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hk
    have e : (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1)) =
        (2 * (2 * k + 1)) ^ 2 * k.centralBinom ^ 2 * (2 * k + 3) := by
      rw [show (k + 1) ^ 2 * ((k + 1).centralBinom ^ 2 * (2 * (k + 1) + 1)) =
        ((k + 1) * (k + 1).centralBinom) ^ 2 * (2 * k + 3) by ring, h]; ring
    rw [e, pow_succ]
    have h1 : (2 * k + 1) * (2 * k + 3) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    calc (2 * (2 * k + 1)) ^ 2 * k.centralBinom ^ 2 * (2 * k + 3)
        = 4 * (k.centralBinom ^ 2 * (2 * k + 1)) * ((2 * k + 1) * (2 * k + 3)) := by ring
      _ ≤ 4 * 16 ^ k * (4 * (k + 1) ^ 2) := by gcongr
      _ = (k + 1) ^ 2 * (16 ^ k * 16) := by ring

/-- `C(m, ⌊m/2⌋)² (m+1) ≤ 4ᵐ`, i.e. `C(m, ⌊m/2⌋) ≤ 2ᵐ / √(m+1)`. -/
theorem choose_half_sq_mul_le (m : ℕ) : (m.choose (m / 2)) ^ 2 * (m + 1) ≤ 4 ^ m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h := centralBinom_sq_mul_le k
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have : 2 * k / 2 = k := by omega
    rw [this, pow_mul]; norm_num; exact h
  · have h := centralBinom_sq_mul_le (k + 1)
    rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_symm_half] at h
    have : (2 * k + 1) / 2 = k := by omega
    rw [this]
    have e : (16 : ℕ) ^ (k + 1) = 4 * 4 ^ (2 * k + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul,
        show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]; ring
    rw [e] at h
    have : ((2 * k + 1).choose k) ^ 2 * (2 * k + 1 + 1) * 4 ≤ 4 * 4 ^ (2 * k + 1) := by
      calc ((2 * k + 1).choose k) ^ 2 * (2 * k + 1 + 1) * 4
          ≤ ((2 * k + 1).choose k + (2 * k + 1).choose k) ^ 2 * (2 * k + 1 + 1 + 1) := by
            nlinarith [Nat.zero_le ((2 * k + 1).choose k)]
        _ ≤ 4 * 4 ^ (2 * k + 1) := h
    omega


/-- At most `2 C(|L|, ⌊|L|/2⌋)` subsets of `L` have `⌊|L|/2⌋` or `⌈|L|/2⌉` elements. -/
theorem card_filter_half_le {α : Type*} [DecidableEq α] (L : Finset α) :
    (L.powerset.filter (fun S => S.card = L.card / 2 ∨ S.card = (L.card + 1) / 2)).card ≤
      2 * L.card.choose (L.card / 2) := by
  calc _ ≤ (L.powersetCard (L.card / 2) ∪ L.powersetCard ((L.card + 1) / 2)).card := by
        apply card_le_card
        intro S hS
        simp only [mem_filter, mem_powerset] at hS
        simp only [mem_union, mem_powersetCard]
        tauto
    _ ≤ _ := card_union_le _ _
    _ = L.card.choose (L.card / 2) + L.card.choose ((L.card + 1) / 2) := by
        simp [card_powersetCard]
    _ ≤ _ := by have := Nat.choose_le_middle ((L.card + 1) / 2) L.card; omega

/-- For `ε = ±1` on `L`, `∑_{i ∈ L} ε i = 2 · #{i ∈ L | ε i = 1} − #L`. -/
theorem sum_pm_one {α : Type*} (L : Finset α) (ε : α → ℤ) (hε : ∀ i, ε i = -1 ∨ ε i = 1) :
    ∑ i ∈ L, ε i = 2 * ((L.filter (fun i => ε i = 1)).card : ℤ) - L.card := by
  have h : ∀ i ∈ L, ε i = 2 * (if ε i = 1 then 1 else 0) - 1 := by
    intro i _
    rcases hε i with h | h <;> simp [h]
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, sum_boole]
  simp

/-- An integer with `a² ≤ 2` lies in `[-1, 1]`. -/
theorem abs_le_one_of_sq {a : ℤ} (h : (a : ℝ) ^ 2 ≤ 2) : -1 ≤ a ∧ a ≤ 1 := by
  have h' : a ^ 2 ≤ 2 := by exact_mod_cast h
  constructor <;> nlinarith

/-- `z = 1` on the first `⌊n/2⌋` coordinates and `i` on the rest. -/
noncomputable def zSharp (n : ℕ) : Fin n → ℂ :=
  fun i => if (i : ℕ) < n / 2 then 1 else Complex.I

/-- Every `zSharp n i` is a unit vector. -/
theorem norm_zSharp (n : ℕ) (i : Fin n) : ‖zSharp n i‖ = 1 := by
  unfold zSharp; split_ifs <;> simp

/-- The signed sum splits into a real part over the first block and an imaginary part over
the second. -/
theorem sum_zSharp (n : ℕ) (ε : Fin n → ℤ) :
    ∑ i, (ε i : ℂ) * zSharp n i =
      ((∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < n / 2), ε i : ℤ) : ℂ) +
      ((∑ i ∈ univ.filter (fun i : Fin n => ¬ (i : ℕ) < n / 2), ε i : ℤ) : ℂ) * Complex.I := by
  rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => (i : ℕ) < n / 2)]
  push_cast
  rw [sum_mul]
  congr 1
  · exact sum_congr rfl fun i hi => by simp [zSharp, (mem_filter.1 hi).2]
  · exact sum_congr rfl fun i hi => by simp [zSharp, (mem_filter.1 hi).2]

/-- At most `4 C(a, ⌊a/2⌋) C(b, ⌊b/2⌋)` sign patterns land in the disc of radius `√2`. -/
theorem signedSumCount_zSharp_le (n : ℕ) :
    signedSumCount (zSharp n) √2 ≤
      (2 * (n / 2).choose (n / 2 / 2)) * (2 * (n - n / 2).choose ((n - n / 2) / 2)) := by
  classical
  set L := univ.filter (fun i : Fin n => (i : ℕ) < n / 2) with hL
  set R := univ.filter (fun i : Fin n => ¬ (i : ℕ) < n / 2) with hR
  have hLc : L.card = n / 2 := by
    rw [hL, Fin.card_filter_val_lt]; omega
  have hRc : R.card = n - n / 2 := by
    rw [hR, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin,
      ← hL, hLc]
  set PL := L.powerset.filter (fun S => S.card = L.card / 2 ∨ S.card = (L.card + 1) / 2)
  set PR := R.powerset.filter (fun S => S.card = R.card / 2 ∨ S.card = (R.card + 1) / 2)
  have key : signedSumCount (zSharp n) √2 ≤ (PL ×ˢ PR).card := by
    unfold signedSumCount
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn
      (fun ε => (L.filter (fun i => ε i = 1), R.filter (fun i => ε i = 1))) ?_ ?_
    · rintro ε ⟨hε, hnorm⟩
      rw [sum_zSharp] at hnorm
      set A := ∑ i ∈ L, ε i
      set B := ∑ i ∈ R, ε i
      have hsq : (A : ℝ) ^ 2 + (B : ℝ) ^ 2 ≤ 2 := by
        have h2 : ‖(A : ℂ) + (B : ℂ) * Complex.I‖ ^ 2 ≤ (√2) ^ 2 := by gcongr
        rw [Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq] at h2
        simpa [Complex.normSq_apply, sq] using h2
      have hA := abs_le_one_of_sq (a := A) (by nlinarith [sq_nonneg (B : ℝ)])
      have hB := abs_le_one_of_sq (a := B) (by nlinarith [sq_nonneg (A : ℝ)])
      have eA := sum_pm_one L ε hε
      have eB := sum_pm_one R ε hε
      simp only [Finset.coe_product, Set.mem_prod, mem_coe, PL, PR, mem_filter, mem_powerset]
      refine ⟨⟨filter_subset _ _, ?_⟩, ⟨filter_subset _ _, ?_⟩⟩ <;> omega
    · rintro ε ⟨hε, -⟩ ε' ⟨hε', -⟩ h
      simp only [Prod.mk.injEq] at h
      funext i
      have hi : (ε i = 1 ↔ ε' i = 1) := by
        by_cases hiL : (i : ℕ) < n / 2
        · have := congrArg (i ∈ ·) h.1
          simpa [hL, hiL] using this
        · have hiL' : n / 2 ≤ (i : ℕ) := not_lt.1 hiL
          have := congrArg (i ∈ ·) h.2
          simpa [hR, hiL'] using this
      rcases hε i with h1 | h1 <;> rcases hε' i with h2 | h2 <;> simp_all
  calc _ ≤ (PL ×ˢ PR).card := key
    _ = PL.card * PR.card := card_product _ _
    _ ≤ _ := by
        gcongr
        · exact (card_filter_half_le L).trans_eq (by rw [hLc])
        · exact (card_filter_half_le R).trans_eq (by rw [hRc])

/-- FC `Erdos395.erdos_395.variants.sharp`, with `C = 8`. -/
theorem sharp : ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∃ z : Fin n → ℂ,
    (∀ i, ‖z i‖ = 1) ∧ (signedSumCount z √2 : ℝ) / 2 ^ n ≤ C / n := by
  refine ⟨8, fun n hn => ⟨zSharp n, norm_zSharp n, ?_⟩⟩
  have hc := signedSumCount_zSharp_le n
  set a := n / 2 with ha_def
  set b := n - n / 2 with hb_def
  have ha := choose_half_sq_mul_le a
  have hb := choose_half_sq_mul_le b
  have hab : a + b = n := by omega
  have hn2 : n ^ 2 ≤ 4 * ((a + 1) * (b + 1)) := by
    rw [← hab]
    rcases (show b = a ∨ b = a + 1 by omega) with h | h <;> rw [h] <;> nlinarith
  have hsq : (signedSumCount (zSharp n) √2 * n) ^ 2 ≤ (8 * 2 ^ n) ^ 2 := by
    calc (signedSumCount (zSharp n) √2 * n) ^ 2
        ≤ ((2 * a.choose (a / 2)) * (2 * b.choose (b / 2))) ^ 2 * n ^ 2 := by
          rw [mul_pow]; gcongr
      _ ≤ ((2 * a.choose (a / 2)) * (2 * b.choose (b / 2))) ^ 2 * (4 * ((a + 1) * (b + 1))) := by
          gcongr
      _ = 64 * ((a.choose (a / 2)) ^ 2 * (a + 1)) * ((b.choose (b / 2)) ^ 2 * (b + 1)) := by ring
      _ ≤ 64 * 4 ^ a * 4 ^ b := by gcongr
      _ = 64 * 4 ^ n := by rw [mul_assoc, ← pow_add, hab]
      _ = (8 * 2 ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have hmain : signedSumCount (zSharp n) √2 * n ≤ 8 * 2 ^ n :=
    (Nat.pow_le_pow_iff_left two_ne_zero).1 hsq
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hn)]
  exact_mod_cast hmain

end ErdosSwarm.Erdos395
