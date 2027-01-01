import ErdosSwarm

/-! # Matching constraints for problem 20 -/

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

variable {n a b k q s : ℕ}

example (hk : 2 ≤ k) (hq : 1 ≤ q) : Pack k q 0 1 := Pack.empty hk hq
example (h : q < k) : Pack k q 1 q := Pack.singletons h

example (h : Pack k q n a) (hn : 1 ≤ n) (hk : 2 ≤ k) : a < f n k :=
  h.lt_f hn hk

example (hs : 2 ≤ s) (ha : Pack (s + 1) (s - 1) (n + 1) a) (hb : Pack (s + 1) s n b) :
    Pack (s + 1) s (n + 1) (a + b) := Pack.star hs ha hb

example : Pack 4 3 1 3 :=
  Pack.star (s := 3) (a := 2) (b := 1) (by decide)
    (Pack.singletons (by decide)) (Pack.empty (by decide) (by decide))

#print axioms Pack.empty
#print axioms Pack.singletons
#print axioms Pack.lt_f
#print axioms Pack.star
