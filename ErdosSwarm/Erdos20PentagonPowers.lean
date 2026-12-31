import ErdosSwarm.Erdos20Growth
import ErdosSwarm.Erdos20Substitution

/-!
# Iterating the pentagon triples

At each step choose one of the ten pentagon triples and then choose an
inner member independently at each of its three points. The exponent of
ten follows u ↦ 1 + 3u, while the rank triples. Thus twice the exponent
is exactly one less than the rank. This gives a lower bound on the
three-petal growth rate, leaving its finiteness open.
-/

namespace ErdosSwarm.Erdos20

open Finset Filter
open _root_.Erdos20 (f)
open scoped ENNReal NNReal Topology

/-- Use one copy of the ten triples so that every pair meets. -/
theorem pentagon_block : HasBlock 3 10 := by
  refine ⟨Fin 6, ↥pentagonTriples, inferInstance, inferInstance, Subtype.val, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- The exact size after j substitutions, with the exponent relation. -/
theorem pentagon_iteration (j : ℕ) :
    ∃ u : ℕ, 2 * u + 1 = 3 ^ j ∧ HasBlock (3 ^ j) (10 ^ u) := by
  induction j with
  | zero => exact ⟨0, rfl, by simpa using HasBlock.one⟩
  | succ j ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨1 + u * 3, ?_, ?_⟩
    · rw [pow_succ, ← hu]
      ring
    · rw [pow_succ', pow_add, pow_one, pow_mul]
      exact pentagon_block.subst h

theorem exists_pentagon_block (j : ℕ) :
    ∃ a : ℕ, a ^ 2 * 10 = 10 ^ (3 ^ j : ℕ) ∧ HasBlock (3 ^ j) a := by
  obtain ⟨u, hu, h⟩ := pentagon_iteration j
  exact ⟨10 ^ u, by rw [← pow_mul, mul_comm u, ← pow_succ, hu], h⟩

/-- A strict bound for the Formal Conjectures threshold at every power of three. -/
theorem pentagon_pow_lt_f (j : ℕ) :
    10 ^ (((3 : ℕ) ^ j - 1) / 2) < f (3 ^ j) 3 := by
  obtain ⟨u, hu, h⟩ := pentagon_iteration j
  rw [show ((3 : ℕ) ^ j - 1) / 2 = u by omega]
  exact h.lt_f (by omega)

/-- The successive exponents divided by the ranks tend to one half. -/
private theorem tendsto_pentagon_ratio :
    Tendsto (fun j : ℕ => ((((3 : ℕ) ^ j - 1) / 2 : ℕ) : ℝ) / (3 ^ j : ℕ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  have ht : Tendsto (fun j : ℕ => ((3 ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))
  have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (ht.const_div_atTop (1 / 2))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with j
  obtain ⟨u, hu, -⟩ := pentagon_iteration j
  rw [show ((3 : ℕ) ^ j - 1) / 2 = u by omega, ← hu]
  push_cast
  field_simp
  ring

/-- The exponential growth rate for three petals is at least √10. -/
theorem sqrt_ten_le_growthRate_three :
    (10 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ growthRate 3 := by
  have lim : Tendsto (fun j : ℕ =>
      (10 : ℝ≥0∞) ^ (((((3 : ℕ) ^ j - 1) / 2 : ℕ) : ℝ) / (3 ^ j : ℕ)))
      atTop (𝓝 ((10 : ℝ≥0∞) ^ (1 / 2 : ℝ))) := by
    have h := (tendsto_const_nhds (x := (10 : ℝ≥0))).nnrpow
      tendsto_pentagon_ratio (.inr (by positivity))
    simpa (disch := positivity) only [Function.comp_def, ENNReal.coe_rpow_of_nonneg,
      ENNReal.coe_ofNat] using (ENNReal.continuous_coe.tendsto _).comp h
  apply le_of_tendsto lim
  filter_upwards with j
  apply le_trans _ (rankRoot_le_growthRate 3 (n := 3 ^ j) (Nat.one_le_pow _ _ (by decide)))
  have bound : 10 ^ (((3 : ℕ) ^ j - 1) / 2) ≤ f (3 ^ j) 3 - 1 := by
    have := pentagon_pow_lt_f j
    omega
  rw [rankRoot, ← mul_one_div, ENNReal.rpow_natCast_mul]
  exact ENNReal.rpow_le_rpow (by exact_mod_cast bound) (by positivity)

end ErdosSwarm.Erdos20
