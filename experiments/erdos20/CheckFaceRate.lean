import ErdosSwarm

/-! Four-petal bounds from tetrahedron faces. -/

open ErdosSwarm.Erdos20
open _root_.Erdos20 (f)

example (n : ℕ) :
    Pack 4 2 (n+2) (faceCounts n).1 ∧ Pack 4 3 (n+1) (faceCounts n).2.1 ∧
      Pack 4 3 n (faceCounts n).2.2 := faceCounts_pack n

example {n : ℕ} (hn : 1 ≤ n) : (faceCounts n).2.2 < f n 4 := faceCounts_lt_f hn

example : ∃ r : ℝ, 3.4675 < r ∧ r < 3.47 ∧ r*(r-1)*(r-3) = 4 ∧
    (∀ n : ℕ, 4*r^n ≤ 5*(faceCounts n).2.2) ∧ ENNReal.ofReal r ≤ growthRate 4 :=
  exists_face_rate

example : (faceCounts 3).2.2 = 35 := by decide
example : (faceCounts 4).2.2 = 122 := by decide
example : 122 < f 4 4 := faceCounts_lt_f (n := 4) (by decide)
example : ENNReal.ofReal 3.4675 < growthRate 4 := face_rate_lt_growthRate_four

#print axioms ErdosSwarm.Erdos20.faceCounts_pack
#print axioms ErdosSwarm.Erdos20.faceCounts_lt_f
#print axioms ErdosSwarm.Erdos20.exists_face_rate
#print axioms ErdosSwarm.Erdos20.face_rate_lt_growthRate_four
