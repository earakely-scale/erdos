import ErdosSwarm
import ErdosSwarm.Results

/-!
Fixture for Erdős #827, `n 4 ≤ 9`. Run from the repository root with
`lake env lean -DwarningAsError=true` on this file; the expected output is empty.
-/

/-- The Results export has the verbatim FC type. -/
example : type_of% @_root_.Erdos827.erdos_827.variants.n_four_le :=
  ErdosSwarm.Results.erdos_827_variants_n_four_le

namespace Erdos827

open Filter Asymptotics EuclideanGeometry

-- the FC statement, token for token (FC 827.lean, `theorem erdos_827.variants.n_four_le`)
example : n 4 ≤ 9 := ErdosSwarm.Results.erdos_827_variants_n_four_le

end Erdos827

open ErdosSwarm.Erdos827 Erdos827 EuclideanGeometry

-- the steps of the proof
-- three distinct points lie on at most one circle
example {a b c o o' : ℝ²} {r r' : ℝ} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : dist a o = r) (hb : dist b o = r) (hc : dist c o = r)
    (ha' : dist a o' = r') (hb' : dist b o' = r') (hc' : dist c o' = r') : o = o' :=
  center_unique hab hca hcb ha hb hc ha' hb' hc'
-- at a pair `{a, b}`, a point `x` has at most one equal-radius partner
example {X : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) {a b x y y' : ℝ²}
    {r r' : ℝ} (ha : a ∈ X) (hb : b ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hy' : y' ∈ X)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hy'a : y' ≠ a) (hy'b : y' ≠ b) (hxy : x ≠ y) (hxy' : x ≠ y')
    (h1 : OnCircleOfRadius {x, a, b} r) (h2 : OnCircleOfRadius {y, a, b} r)
    (h3 : OnCircleOfRadius {x, a, b} r') (h4 : OnCircleOfRadius {y', a, b} r') : y = y' :=
  partner hX ha hb hx hy hy' hab hxa hxb hya hyb hy'a hy'b hxy hxy' h1 h2 h3 h4
-- so the bad pairs at a pair `p` are disjoint: at most 3 of them among 7 points
example {X p : Finset ℝ²} (hX : NoFourConcyclic (X : Set ℝ²)) (hpX : p ⊆ X)
    (hp : p.card = 2) : 2 * (badPairs X p).card ≤ (X \ p).card :=
  card_badPairs hX hpX hp
-- every bad 4-set is a pair plus a bad pair at it
example {X Y : Finset ℝ²} (hYX : Y ⊆ X) (hY : Y.card = 4)
    (hbad : ¬ HasDistinctCircumradii Y) :
    ∃ p ∈ X.powersetCard 2, ∃ e ∈ badPairs X p, p ∪ e = Y :=
  mem_cover hYX hY hbad
-- the counts
example : Nat.choose 9 2 * 3 < Nat.choose 9 4 := by decide

-- axioms
/--
info: 'ErdosSwarm.Results.erdos_827_variants_n_four_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_827_variants_n_four_le
