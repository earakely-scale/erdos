import ErdosSwarm

/-!
# Check: Erdős #1085, `Erdos1085.erdos_1085.variants.lower_d4_lenz` (Lenz's lower bound)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos1085/lower_d4_lenz/CheckLowerD4Lenz.lean`
-/

open scoped EuclideanGeometry

-- The FC statement, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos1085.erdos_1085.variants.lower_d4_lenz :=
  ErdosSwarm.Results.erdos_1085_variants_lower_d4_lenz

-- The same statement, written out token for token as in FC 1085.lean:69-70.
section Literal

open Filter Real Erdos1085
open scoped EuclideanGeometry Topology

variable {d : ℕ}

example (hd : 4 ≤ d) :
    ∃ C : ℝ, ∀ n : ℕ, ↑(d / 2 - 1) / (2 * ↑(d / 2)) * n ^ 2 - C ≤ f d n :=
  ErdosSwarm.Results.erdos_1085_variants_lower_d4_lenz hd

end Literal

-- The definition unfolded: the supremum over `n`-point sets of `ℝ^d`.
example : Erdos1085.f = fun d n => ⨆ (s : Finset (ℝ^d)) (_ : s.card = n), unitDistNum s := rfl

-- The explicit constant `C = ⌊d/2⌋/2`.
example {d : ℕ} (hd : 4 ≤ d) (n : ℕ) :
    ((d / 2 - 1 : ℕ) : ℝ) / (2 * ((d / 2 : ℕ) : ℝ)) * n ^ 2 - ((d / 2 : ℕ) : ℝ) / 2 ≤
      Erdos1085.f d n :=
  ErdosSwarm.Erdos1085.lenz_lower hd n

-- In `ℝ^4` (two circles), `f₄(n) ≥ n²/4 - 1`.
example (n : ℕ) : ((4 / 2 - 1 : ℕ) : ℝ) / (2 * ((4 / 2 : ℕ) : ℝ)) * n ^ 2 - ((4 / 2 : ℕ) : ℝ) / 2 ≤
    Erdos1085.f 4 n :=
  ErdosSwarm.Erdos1085.lenz_lower (le_refl 4) n

-- The exact count for `p = 2`, `n = 5`: `T(5, 2) = 2 · 3 = 6` pairs, and `2·2·6 + 1·1 = 1·5²`.
example : (ErdosSwarm.Erdos1085.pairs 2 5).card = 6 := by decide
example : (2 * 2 * (ErdosSwarm.Erdos1085.pairs 2 5).card : ℤ) + (5 % 2 : ℕ) * ((2 : ℤ) - (5 % 2 : ℕ)) =
    ((2 : ℤ) - 1) * 5 ^ 2 :=
  ErdosSwarm.Erdos1085.card_pairs (by norm_num) 5

-- So five points of `ℝ^4` (three on one circle, two on the other) have 6 unit pairs.
example : 6 ≤ Erdos1085.f 4 5 := by
  have h := (ErdosSwarm.Erdos1085.card_pairs_le_unitDistNum (d := 4) (p := 2) (n := 5)
    (by norm_num) (by norm_num)).trans
    (ErdosSwarm.Erdos1085.unitDistNum_le_f _ (ErdosSwarm.Erdos1085.card_lenz (by norm_num) le_rfl))
  have h6 : (ErdosSwarm.Erdos1085.pairs 2 5).card = 6 := by decide
  omega

-- Points on different circles are exactly `1` apart; points on one circle are distinct.
example (n : ℕ) : dist (ErdosSwarm.Erdos1085.pt 4 2 n 0) (ErdosSwarm.Erdos1085.pt 4 2 n 1) = 1 :=
  ErdosSwarm.Erdos1085.dist_pt_of_mod_ne (by norm_num) le_rfl (by norm_num)
example (n : ℕ) : Set.InjOn (ErdosSwarm.Erdos1085.pt 4 2 n) (Finset.range n : Set ℕ) :=
  ErdosSwarm.Erdos1085.pt_injOn (by norm_num) le_rfl

/-- info: 'ErdosSwarm.Results.erdos_1085_variants_lower_d4_lenz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1085_variants_lower_d4_lenz
/-- info: 'ErdosSwarm.Erdos1085.lenz_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos1085.lenz_lower
