import Std.Tactic.BVDecide
theorem t2 (x y z : BitVec 5) : (x * y) * z = x * (y * z) := by bv_decide
#print axioms t2
