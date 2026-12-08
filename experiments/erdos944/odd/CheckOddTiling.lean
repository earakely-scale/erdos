import ErdosSwarm

/-! Graph criticality and the two four-point tiles after puncturing the Erdős #944 circulant. -/

open ErdosSwarm.Erdos944

example {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) :
    Erdos944.SimpleGraph.IsErdos944 (oddGraph m) (m + 1) 1 :=
  oddGraph_isErdos944 hm hodd

example : Erdos944.SimpleGraph.IsErdos944 (oddGraph 7) 8 1 :=
  oddGraph_isErdos944 (by decide) (by decide)

example : Erdos944.SimpleGraph.IsErdos944 (oddGraph 11) 12 1 :=
  oddGraph_isErdos944 (by decide) (by decide)

example : Erdos944.SimpleGraph.IsErdos944 (oddGraph 13) 14 1 :=
  oddGraph_isErdos944 (by decide) (by decide)

example {m : ℕ} (hm : 7 ≤ m) (v : OddSite m)
    (c : ((oddGraph m).induce {v}ᶜ).Coloring (Fin m)) (i : Fin m) :
    (c.colorClass i).ncard = 4 := odd_puncture_colorClass_ncard hm v c i

example {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) {S : Set (OddSite m)}
    (hind : (oddGraph m).IsIndepSet S) (hcard : S.ncard = 4) :
    ∃ t : OddSite m, S = {t, t + 1, t + 8, t + 9} ∨ S = {t, t + 3, t + 8, t + 11} :=
  odd_four_site_shape hm hodd hind hcard

example {m : ℕ} (hm : 7 ≤ m) (hodd : Odd m) (v : OddSite m) :
    ∃ c : ((oddGraph m).induce {v}ᶜ).Coloring (Fin m), ∀ i, ∃ t : OddSite m,
      Subtype.val '' c.colorClass i = {t, t + 1, t + 8, t + 9} ∨
      Subtype.val '' c.colorClass i = {t, t + 3, t + 8, t + 11} :=
  odd_puncture_tiling hm hodd v

-- At modulus 29, the last two translates cross zero and cover sites 2, 3, 5 and 6.
private def tiles29 : Fin 7 → Finset (OddSite 7) :=
  ![{1, 4, 9, 12}, {7, 8, 15, 16}, {10, 11, 18, 19}, {13, 14, 21, 22},
    {17, 20, 25, 28}, {23, 24, 31, 32}, {26, 27, 34, 35}]

example : ∀ z : OddSite 7,
    (Finset.univ.filter fun i => z ∈ tiles29 i).card = (if z = 0 then 0 else 1) := by decide

example : ∀ i : Fin 7, (oddGraph 7).IsNIndepSet 4 (tiles29 i) := by decide

#print axioms ErdosSwarm.Erdos944.odd_puncture_colorClass_ncard
#print axioms ErdosSwarm.Erdos944.odd_four_site_shape
#print axioms ErdosSwarm.Erdos944.odd_puncture_tiling
#print axioms ErdosSwarm.Erdos944.oddGraph_isErdos944
