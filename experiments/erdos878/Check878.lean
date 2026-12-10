import ErdosSwarm

/-!
# Check: Erdős #878, `erdos_878.parts.iii_all` (Barreto: fails at `x = 210`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos878/Check878.lean`
-/

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos878.erdos_878.parts.iii_all :=
  ErdosSwarm.Results.erdos_878_parts_iii_all

-- The same statement, written out token for token as in FC 878.lean.
section Literal

open Filter Asymptotics
open scoped Topology Real

namespace Erdos878

example :
    ¬ ∀ x : ℕ, maxUpTo f x = maxUpTo F x :=
  ErdosSwarm.Results.erdos_878_parts_iii_all

end Erdos878

end Literal

section Cases

open Finset ErdosSwarm.Erdos878 _root_.Erdos878

-- The witness `{2^7, 3^4, 5^2·7}` lies in `[2, 210]`, is pairwise coprime, and sums to `384`.
example : witness = {2 ^ 7, 3 ^ 4, 5 ^ 2 * 7} := by decide
example : witness ⊆ Icc 2 210 := by decide
example : ∑ a ∈ witness, a = 384 := by decide
example : Nat.Coprime 128 81 ∧ Nat.Coprime 128 175 ∧ Nat.Coprime 81 175 := by decide
example : 384 ≤ F 210 := F_210

-- `f 210 = 2^7 + 3^4 + 5^3 + 7^2` (`⌊log_7 210⌋ = 2` as `7^3 = 343 > 210`), a total of `383`.
example : f 210 = 2 ^ 7 + 3 ^ 4 + 5 ^ 3 + 7 ^ 2 := by rw [f_eq_fComp]; decide +kernel
example : f 210 = 383 := by rw [f_eq_fComp]; decide +kernel

-- The structural form agrees with `f` at a few small values.
example : f 0 = 0 ∧ f 1 = 0 := by simp [f]
example : f 12 = 8 + 9 := by rw [f_eq_fComp]; decide
example : f 30 = 16 + 27 + 25 := by rw [f_eq_fComp]; decide
example : f 12 = 17 := by rw [f_eq_fComp]; decide
example : f 30 = 68 := by rw [f_eq_fComp]; decide

-- `f m ≤ 383` on `[0, 210]`, attained at `210`, so `maxUpTo f 210 = 383 < 384 ≤ maxUpTo F 210`.
example : maxUpTo f 210 ≤ 383 := maxUpTo_f_210
example : maxUpTo f 210 = 383 := by
  refine le_antisymm maxUpTo_f_210 ?_
  have h : f 210 = 383 := by rw [f_eq_fComp]; decide +kernel
  rw [← h]
  exact Finset.le_sup (f := f) (mem_range.mpr (by norm_num))
example : 384 ≤ maxUpTo F 210 :=
  le_trans F_210 (Finset.le_sup (f := F) (mem_range.mpr (by norm_num)))

-- The two maxima do agree at `x = 1` (both are `0`), so the failure is not at every `x`.
example : maxUpTo f 1 = maxUpTo F 1 := by
  have hF : ∀ n ∈ range 2, F n = 0 := by
    intro n hn
    have : Icc 2 n = ∅ := Finset.Icc_eq_empty (by simp at hn; omega)
    simp [F, this]
  have hf : ∀ n ∈ range 2, f n = 0 := by
    intro n hn
    have : n = 0 ∨ n = 1 := by simp at hn; omega
    rcases this with rfl | rfl <;> simp [f]
  unfold maxUpTo
  rw [Finset.sup_congr rfl hf, Finset.sup_congr rfl hF]

end Cases

/-- info: 'ErdosSwarm.Results.erdos_878_parts_iii_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_878_parts_iii_all
