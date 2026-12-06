import ErdosSwarm

/-! # Root-import checks for the uniform short-interval bound -/

namespace CheckAliquotRatioConcentration

open Finset ErdosSwarm.Erdos955
open Erdos955 (s)
open scoped Classical

example (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, {n : ℕ | |(s n : ℝ) / n - t| ≤ η}.upperDensity < δ :=
  exists_radius_upperDensity_aliquotRatio_lt hδ

private def S : Finset ℕ := {3, 5}

private theorem primes : ∀ p ∈ S, p.Prime ∧ Odd p := by decide

-- The empty cutoff and the input zero both use the same finite bound.
example (t : ℝ) :
    ((range 0).filter (fun n => |aliquotRatio n - t| ≤ 1/60)).card ≤
      ((range 0).filter (fun m => ∀ p ∈ S, p ∣ m → p ^ 2 ∣ m)).card :=
  card_aliquotRatio_shortInterval_le S primes 0 t (1/60) (by norm_num [S])

example : exponentOneCofactor S 0 = 0 ∧ aliquotRatio 0 = 0 := by
  exact ⟨by decide, by simp [aliquotRatio]⟩

-- Both inputs below 2 have ratio zero and survive the sieve.
example : (range 2).filter (fun n => |aliquotRatio n - 0| ≤ 0) = {0, 1} ∧
    (range 2).filter (fun m => ∀ p ∈ S, p ∣ m → p ^ 2 ∣ m) = {0, 1} := by
  constructor
  · rw [show range 2 = {0, 1} by decide]
    simp [filter_insert, filter_singleton, aliquotRatio, Erdos955.s_one]
  · decide +kernel

-- 9 survives, 3 is removed from 3, and 5 is removed from 45 = 3² * 5.
example : exponentOneCofactor S 9 = 9 ∧ (∀ p ∈ S, p ∣ 9 → p ^ 2 ∣ 9) ∧
    exponentOneCofactor S 3 = 1 ∧ exponentOneCofactor S 45 = 9 := by decide

-- With centre 11/15 and radius 1/60, the positive-input bounds are 43/60 and 45/60.
private theorem interval_iff (n : ℕ) :
    |aliquotRatio n - 11/15| ≤ 1/60 ↔
      n ≠ 0 ∧ 43 * n ≤ s n * 60 ∧ s n * 60 ≤ 45 * n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · norm_num [aliquotRatio]
  rw [and_iff_right hn.ne', abs_le]
  have hb : -(1/60 : ℝ) ≤ aliquotRatio n - 11/15 ∧ aliquotRatio n - 11/15 ≤ 1/60 ↔
      (43 : ℝ)/60 ≤ aliquotRatio n ∧ aliquotRatio n ≤ 45/60 := by
    constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h60 : (0 : ℝ) < 60 := by norm_num
  rw [hb]
  simp only [aliquotRatio, div_le_div_iff₀ h60 hn', div_le_div_iff₀ hn' h60]
  norm_cast

-- The hit at 4 attains the upper endpoint, and 45 first appears at cutoff 46.
private theorem hits (X : ℕ) :
    (range X).filter (fun n => |aliquotRatio n - 11/15| ≤ 1/60) =
      (range X).filter (fun n => n ≠ 0 ∧ 43 * n ≤ s n * 60 ∧ s n * 60 ≤ 45 * n) :=
  filter_congr fun n _ => interval_iff n

example : (range 45).filter (fun n => |aliquotRatio n - 11/15| ≤ 1/60) = {4} := by
  rw [hits]
  decide +kernel

example : (range 46).filter (fun n => |aliquotRatio n - 11/15| ≤ 1/60) = {4, 45} := by
  rw [hits]
  decide +kernel

example : ((range 46).filter (fun m => ∀ p ∈ S, p ∣ m → p ^ 2 ∣ m)).card = 30 := by
  decide +kernel

example : ((range 46).filter (fun n => |aliquotRatio n - 11/15| ≤ 1/60)).card ≤
    ((range 46).filter (fun m => ∀ p ∈ S, p ∣ m → p ^ 2 ∣ m)).card :=
  card_aliquotRatio_shortInterval_le S primes 46 (11/15) (1/60) (by norm_num [S])

#print axioms ErdosSwarm.Erdos955.card_aliquotRatio_shortInterval_le
#print axioms ErdosSwarm.Erdos955.exists_radius_upperDensity_aliquotRatio_lt

end CheckAliquotRatioConcentration
