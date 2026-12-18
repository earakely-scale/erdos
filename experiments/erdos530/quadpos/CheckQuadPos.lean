import ErdosSwarm

/-!
# Fixture for `ErdosSwarm/Erdos530QuadPos.lean` (DENSITY2 Lemma 1)

Restates the four additive-energy bounds for the compressed Erdős–Turán positions
`c_i = Y·i + (i² mod p)` verbatim and closes each with the exported theorem. A `decide`
check at `p = 7`, `Y = 3`, `s = 14` shows that `pos` is the intended map and that the sum
filter is not vacuous: exactly four ordered pairs represent `14` there (`K 7 3 = 9`).
-/

namespace ErdosSwarm.Erdos530QuadPos.Check

open ErdosSwarm.Erdos530QuadPos

example (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (s : ℤ) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => pos p Y x.1 + pos p Y x.2 = s)).card ≤ 2 * K p Y :=
  sum_card_le p Y hp hY s

example (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (δ : ℤ) (hδ : δ ≠ 0) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => pos p Y x.1 - pos p Y x.2 = δ)).card ≤ K p Y :=
  diff_card_le p Y hp hY δ hδ

example (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (a : ℕ) (ha : a < p) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => x.1 < x.2 ∧ pos p Y x.1 + pos p Y x.2 = 2 * pos p Y a)).card ≤ K p Y - 1 :=
  centre_card_le p Y hp hY a ha

example (p Y : ℕ) [Fact p.Prime] (hp : p ≠ 2) (hY : 0 < Y) (a : ℕ) (ha : a < p) :
    ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => x.2 ≠ a ∧ pos p Y a + pos p Y x.2 = 2 * pos p Y x.1)).card ≤ 2 * (K p Y - 1) :=
  end_card_le p Y hp hY a ha

/-- The positions at `p = 7`, `Y = 3` are `0, 4, 10, 11, 14, 19, 19`. -/
example : (List.range 7).map (pos 7 3) = [0, 4, 10, 11, 14, 19, 19] := by decide

/-- `K 7 3 = 2·⌊12/3⌋ + 1 = 9`. -/
example : K 7 3 = 9 := by decide

/-- Non-vacuity: at `p = 7`, `Y = 3` the sum `14` has exactly four ordered representations,
`(0, 4)`, `(4, 0)`, `(1, 2)` and `(2, 1)`. -/
example : ((Finset.range 7 ×ˢ Finset.range 7).filter
    (fun x => pos 7 3 x.1 + pos 7 3 x.2 = 14)).card = 4 := by decide

end ErdosSwarm.Erdos530QuadPos.Check

#print axioms ErdosSwarm.Erdos530QuadPos.sum_card_le
#print axioms ErdosSwarm.Erdos530QuadPos.diff_card_le
#print axioms ErdosSwarm.Erdos530QuadPos.centre_card_le
#print axioms ErdosSwarm.Erdos530QuadPos.end_card_le
