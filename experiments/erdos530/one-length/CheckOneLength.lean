import ErdosSwarm

/-! Check the fixed-length and fixed-sum graph theorems through the root import. -/

example (G : SimpleGraph ℤ) (d : ℤ) (hd : 0 < d)
    (h : ∀ x y, G.Adj x y → |x - y| = d) : G.Colorable 2 :=
  ErdosSwarm.Erdos530OneLength.colorable_two_of_length G d hd h

example (G : SimpleGraph ℤ) (s : ℤ) (h : ∀ x y, G.Adj x y → x + y = s)
    {x y z : ℤ} (hy : G.Adj x y) (hz : G.Adj x z) : y = z :=
  ErdosSwarm.Erdos530OneLength.eq_of_adj_of_sum G s h hy hz

example (G : SimpleGraph ℤ) (s : ℤ) (h : ∀ x y, G.Adj x y → x + y = s) :
    G.Colorable 2 :=
  ErdosSwarm.Erdos530OneLength.colorable_two_of_sum G s h
