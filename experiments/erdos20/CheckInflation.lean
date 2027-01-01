import ErdosSwarm

/-! Verify block substitution for arbitrary outer families and two small ranks. -/
open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example {n b d : ℕ} (h : HasBlock n b) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (f d 3 - 1) * b ^ d ≤ f (d * n) 3 - 1 :=
  h.inflate hn hd

example : 54 < f 4 3 := fifty_four_lt_f_four_three

example {d : ℕ} (hd : 1 ≤ d) :
    (f d 3 - 1) * 10 ^ d ≤ f (3 * d) 3 - 1 :=
  pentagon_inflate hd

example : 600 < f 6 3 := by
  have h := pentagon_inflate (d := 2) (by decide)
  rw [f_two_three] at h
  change 600 ≤ f 6 3 - 1 at h
  omega

-- Existing intersecting substitution remains available.
example : HasBlock 6 300 := triangle_block.subst pentagon_block

#print axioms ErdosSwarm.Erdos20.HasBlock.lt_f
#print axioms ErdosSwarm.Erdos20.HasBlock.subst
#print axioms ErdosSwarm.Erdos20.HasBlock.inflate
#print axioms ErdosSwarm.Erdos20.fifty_four_lt_f_four_three
#print axioms ErdosSwarm.Erdos20.pentagon_inflate
