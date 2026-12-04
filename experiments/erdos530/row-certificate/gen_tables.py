# generates erdos/ErdosSwarm/Erdos530Gap428/RowTables.lean: score tables (lower bounds) packed with 40-bit digits
import sys
def wDir(f, m):
    if f: return 134*max(1344-m,0)+1342*max(672-m,0)+5080*max(336-m,0)+18696*max(168-m,0)+47376*max(84-m,0)+101600*max(42-m,0)+68064*max(14-m,0)+583145472*max(1-m,0)
    return 4*max(672-m,0)+1392*max(336-m,0)+1352*max(168-m,0)+11504*max(84-m,0)+77440*max(42-m,0)+36096*max(14-m,0)+538288128*max(1-m,0)
def tab(f, m):
    w = wDir(f, m)
    return min((2**20*3689*(134400*l*(l+1)+w)) // (13440000*(l+1)) for l in range(135))
def lit(f):
    return hex(sum(tab(f, m) << (40*m) for m in range(1344)))
print(f'''import ErdosSwarm.Erdos530Gap428.Packed
import ErdosSwarm.Erdos530Gap428.RowOrdinate

/-!
# Score tables for the row certificate of the 1/135 row of Erdős #530

`scoreP m` and `scoreQ m` are the forward and reverse scores at distance `m / 28`,
rounded down to multiples of `2⁻²⁰` and scaled by `2²⁰`, read from two packed
numbers with 40-bit digits. The kernel compares each of the 1,344 entries with
the 135 envelope lines, so both are below the scores used by the ordinates
(`scoreP_le`, `scoreQ_le`). The literals are produced by `gen_tables.py` in
`experiments/erdos530/row-certificate/`.
-/

namespace ErdosSwarm.Erdos530Gap428

open Packed

/-- All 1,344 entries of the packed table `T` are below all 135 lines. -/
def tableOK (fwd : Bool) (T : ℕ) : Bool :=
  Nat.blt T (2 ^ (40 * 1344)) && allBelow 1344 fun m =>
    force (digit 40 T m) fun z => force (wDir fwd m) fun w => allBelow 135 fun l =>
      Nat.ble (z * (13440000 * (l + 1))) (2 ^ 20 * 3689 * (134400 * l * (l + 1) + w))

theorem table_le {{fwd : Bool}} {{T : ℕ}} (h : tableOK fwd T = true) (j k : ℕ) :
    (digit 40 T (gapN j k) : ℚ) / 2 ^ 20 ≤
      roundDown (s * g fwd ((j : ℚ) / 28 - (k : ℚ) / 28)) := by
  rw [tableOK, Bool.and_eq_true] at h
  obtain ⟨hT, hall⟩ := h
  have hT' : T < 2 ^ (40 * 1344) := Nat.ble_eq.mp hT
  by_cases hm : gapN j k < 1344
  · refine le_score fwd j k _ fun l hl => ?_
    have h₁ := allBelow_spec hall _ hm
    rw [force_eq, force_eq] at h₁
    exact Nat.ble_eq.mp (allBelow_spec h₁ l hl)
  · rw [digit_eq_zero hT' (Nat.not_lt.mp hm)]
    exact le_score fwd j k 0 fun l _ => by simp

/-- Forward scores, 40 bits each. -/
def tableP : ℕ := {lit(True)}

/-- Reverse scores, 40 bits each. -/
def tableQ : ℕ := {lit(False)}

def scoreP (m : ℕ) : ℕ := digit 40 tableP m
def scoreQ (m : ℕ) : ℕ := digit 40 tableQ m

theorem tableP_ok : tableOK true tableP = true := by decide +kernel

theorem tableQ_ok : tableOK false tableQ = true := by decide +kernel

theorem scoreP_le (j k : ℕ) : (scoreP (gapN j k) : ℚ) / 2 ^ 20 ≤
    roundDown (s * g true ((j : ℚ) / 28 - (k : ℚ) / 28)) := table_le tableP_ok j k

theorem scoreQ_le (j k : ℕ) : (scoreQ (gapN j k) : ℚ) / 2 ^ 20 ≤
    roundDown (s * g false ((j : ℚ) / 28 - (k : ℚ) / 28)) := table_le tableQ_ok j k

theorem score_lt (m : ℕ) : scoreP m < 2 ^ 40 ∧ scoreQ m < 2 ^ 40 :=
  ⟨digit_lt 40 _ m, digit_lt 40 _ m⟩

end ErdosSwarm.Erdos530Gap428''')
