import Std.Tactic.BVDecide
open Std.Tactic.BVDecide Std.Sat
def php43_cnf : CNF Nat := ⟨#[[(0,true),(1,true),(2,true)],[(3,true),(4,true),(5,true)],[(6,true),(7,true),(8,true)],[(9,true),(10,true),(11,true)],[(0,false),(3,false)],[(0,false),(6,false)],[(0,false),(9,false)],[(3,false),(6,false)],[(3,false),(9,false)],[(6,false),(9,false)],[(1,false),(4,false)],[(1,false),(7,false)],[(1,false),(10,false)],[(4,false),(7,false)],[(4,false),(10,false)],[(7,false),(10,false)],[(2,false),(5,false)],[(2,false),(8,false)],[(2,false),(11,false)],[(5,false),(8,false)],[(5,false),(11,false)],[(8,false),(11,false)]]⟩
def php43_proof : Array LRAT.IntAction := #[.addRup 23 #[-11,-12] #[22,19,13,16,1,3,6],.addRup 24 #[-7,-12] #[21,19,6,8,1,2,11],.addRup 25 #[-12] #[19,21,22,24,3,12,14,1,2,5],.addRup 26 #[-8] #[25,12,14,16,4,7,9,1,2,17],.addRup 27 #[-7] #[25,6,8,10,4,13,15,1,2,17],.addRup 28 #[9] #[27,26,3],.addRup 29 #[-3] #[28,18],.addRup 30 #[-6] #[28,20],.addRup 31 #[-1] #[30,25,5,7,2,4,15],.addRup 32 #[2] #[31,29,1],.addRup 33 #[-5] #[32,11],.addRup 34 #[-11] #[32,13],.addRup 35 #[4] #[33,30,2],.addRup 36 #[10] #[34,25,4],.addEmpty 37 #[35,36,9]]
set_option maxRecDepth 100000 in
theorem php43_unsat : php43_cnf.Unsat :=
  LRAT.check_sound php43_proof php43_cnf (by decide +kernel)
#print axioms php43_unsat
