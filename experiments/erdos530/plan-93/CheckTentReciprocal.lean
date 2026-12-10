import ErdosSwarm

/-!
# Erdős #530, 93/100 plan G1b′: exact reciprocal division for the packed tents

Imports only the library root. Restates the general identity and the six-tent specialization,
tests it on edge cases (`A = 0`, `d = 1`, a quotient just below and exactly at a multiple of
`d`, and the largest lane value `z = 5 U k²` for the trial tent and the widest broad tent),
and pins the axioms.
-/

open ErdosSwarm.Erdos530Gap93

-- The general identity, as stated in the task.
example (A d b : ℕ) (hd : 0 < d) (h : A * d < 2 ^ b) :
    A * ((2 ^ b + d - 1) / d) / 2 ^ b = A / d :=
  mul_ceilRecip_div A d b hd h

-- `A = 0` and `d = 1` need no extra hypotheses.
example (d b : ℕ) (hd : 0 < d) : 0 * ((2 ^ b + d - 1) / d) / 2 ^ b = 0 / d :=
  mul_ceilRecip_div 0 d b hd (by simp)

example (A b : ℕ) (h : A < 2 ^ b) : A * ((2 ^ b + 1 - 1) / 1) / 2 ^ b = A / 1 :=
  mul_ceilRecip_div A 1 b one_pos (by simp [h])

-- Just below and exactly at a multiple of `d = 7` with `b = 10`: quotients `2` and `3`.
example : 20 * ((2 ^ 10 + 7 - 1) / 7) / 2 ^ 10 = 2 := by
  rw [mul_ceilRecip_div 20 7 10 (by norm_num) (by norm_num)]
example : 21 * ((2 ^ 10 + 7 - 1) / 7) / 2 ^ 10 = 3 := by
  rw [mul_ceilRecip_div 21 7 10 (by norm_num) (by norm_num)]

-- The hypothesis `A * d < 2 ^ b` is needed: with `A = 8`, `d = 3`, `b = 4` the shift gives `3`.
example : 8 * ((2 ^ 4 + 3 - 1) / 3) / 2 ^ 4 = 3 ∧ 8 / 3 = 2 := by decide

-- The six-tent specialization, as stated in the task.
example (k w : ℕ) (hkw : (k, w) ∈ (146, 737) :: tents) (z : ℕ) (hz : z ≤ 5 * 65536 * k ^ 2) :
    w * z * ((2 ^ 68 + 1024 * k ^ 2 - 1) / (1024 * k ^ 2)) / 2 ^ 68 = w * z / (1024 * k ^ 2) ∧
      w * z * ((2 ^ 68 + 1024 * k ^ 2 - 1) / (1024 * k ^ 2)) < 2 ^ 86 :=
  tent_reciprocal k w hkw z hz

-- The same identity for the multiplier that `CombinedDecoder.tentTable` stores.
example (k w : ℕ) (hkw : (k, w) ∈ (146, 737) :: tents) (z : ℕ) (hz : z ≤ 5 * 65536 * k ^ 2) :
    (z * (CombinedDecoder.tentTable k w).2) >>> 68 = w * z / (1024 * k ^ 2) ∧
      z * (CombinedDecoder.tentTable k w).2 < 2 ^ 86 :=
  window_shift k w hkw z hz

-- All six pairs are covered, and `CombinedDecoder.windows` is the accepted tent list.
example : (146, 737) :: tents =
    [(146, 737), (42, 54), (108, 99), (132, 89), (156, 332), (192, 163)] := rfl
example : CombinedDecoder.windows = tents := windows_eq_tents

-- Widest broad tent `(192, 163)`, `d = 1024 · 192² = 37748736`: one below a multiple of `d`
-- gives `162` and the multiple gives `163`. Each value is also computed directly by `decide`.
example : (37748735 * (CombinedDecoder.tentTable 192 163).2) >>> 68 = 162 := by
  rw [(window_shift 192 163 (by simp [tents]) 37748735 (by norm_num)).1]; norm_num
example : (37748736 * (CombinedDecoder.tentTable 192 163).2) >>> 68 = 163 := by
  rw [(window_shift 192 163 (by simp [tents]) 37748736 (by norm_num)).1]; norm_num
example : (37748735 * (CombinedDecoder.tentTable 192 163).2) >>> 68 = 162 := by decide
example : (37748736 * (CombinedDecoder.tentTable 192 163).2) >>> 68 = 163 := by decide

-- The largest lane value `z = 5 · 65536 · k²` for the widest broad tent and the trial tent.
-- The trial tent's product, `69607681957502163006259200`, is the largest of the six,
-- about `0.9 · 2^86`.
example : (5 * 65536 * 192 ^ 2 * (CombinedDecoder.tentTable 192 163).2) >>> 68 = 52160 ∧
    5 * 65536 * 192 ^ 2 * (CombinedDecoder.tentTable 192 163).2 < 2 ^ 86 := by
  obtain ⟨h1, h2⟩ := window_shift 192 163 (by simp [tents]) (5 * 65536 * 192 ^ 2) le_rfl
  exact ⟨by rw [h1]; norm_num, h2⟩
example : (5 * 65536 * 146 ^ 2 * (CombinedDecoder.tentTable 146 737).2) >>> 68 = 235840 ∧
    5 * 65536 * 146 ^ 2 * (CombinedDecoder.tentTable 146 737).2 < 2 ^ 86 := by
  obtain ⟨h1, h2⟩ := window_shift 146 737 (by simp) (5 * 65536 * 146 ^ 2) le_rfl
  exact ⟨by rw [h1]; norm_num, h2⟩
example : 5 * 65536 * 146 ^ 2 * (CombinedDecoder.tentTable 146 737).2 =
    69607681957502163006259200 := by decide
example : (5 * 65536 * 146 ^ 2 * (CombinedDecoder.tentTable 146 737).2) >>> 68 = 235840 := by
  decide

/--
info: 'ErdosSwarm.Erdos530Gap93.mul_ceilRecip_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mul_ceilRecip_div

/--
info: 'ErdosSwarm.Erdos530Gap93.tent_reciprocal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms tent_reciprocal

/--
info: 'ErdosSwarm.Erdos530Gap93.window_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms window_shift

/-- info: 'ErdosSwarm.Erdos530Gap93.windows_eq_tents' does not depend on any axioms -/
#guard_msgs in
#print axioms windows_eq_tents
