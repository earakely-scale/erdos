import ErdosSwarm

/-! # Pair tags including an odd number of available points -/

open ErdosSwarm.Erdos20

example {s n a b : ℕ} (hs : 2 ≤ s)
    (ha : Pack (s + 1) (s - 1) (n + 1) a) (hb : Pack (s + 1) s n b) :
    Pack (s + 1) (s - 1) (n + 2) (s * a + s / 2 * b) := Pack.pairTags hs ha hb

example : Pack 4 2 2 7 :=
  Pack.pairTags (s := 3) (n := 0) (a := 2) (b := 1) (by decide)
    (Pack.singletons (by decide)) (Pack.empty (by decide) (by decide))

#print axioms Pack.pairTags
