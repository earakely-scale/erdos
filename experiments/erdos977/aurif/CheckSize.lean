import ErdosSwarm

/-!
# Check: Erdős #977 Aurifeuillian route, T2 size bound

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos977/aurif/CheckSize.lean`
-/

-- The export, restated token for token.
example (m : ℕ) (hm : Odd m) (h7 : 7 ≤ m) : (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧ (m : ℤ) < ((Polynomial.cyclotomic m GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm :=
  ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic m hm h7

-- Instances at m = 7, 9 and 15; the actual values are (113, 29), (37, 109) and (61, 1321).
example : (7 : ℤ) < ((Polynomial.cyclotomic 7 GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
    (7 : ℤ) < ((Polynomial.cyclotomic 7 GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm := by
  exact_mod_cast ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic 7 (by decide) le_rfl

example : (9 : ℤ) < ((Polynomial.cyclotomic 9 GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
    (9 : ℤ) < ((Polynomial.cyclotomic 9 GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm := by
  exact_mod_cast ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic 9 (by decide) (by norm_num)

example : (15 : ℤ) < ((Polynomial.cyclotomic 15 GaussianInt).eval (⟨1, 1⟩ : GaussianInt)).norm ∧
    (15 : ℤ) < ((Polynomial.cyclotomic 15 GaussianInt).eval (⟨-1, -1⟩ : GaussianInt)).norm := by
  exact_mod_cast ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic 15 (by decide) (by norm_num)

-- The exact small factors used for b = 1, 3, 5.
example : ((⟨1, 1⟩ : GaussianInt) ^ 3 - 1).norm = 13 ∧ ((⟨1, 1⟩ : GaussianInt) ^ 5 - 1).norm = 41 := by
  decide
example : ((⟨-1, -1⟩ : GaussianInt) - 1).norm = 5 ∧ ((⟨-1, -1⟩ : GaussianInt) ^ 5 - 1).norm = 25 := by
  decide

/-- info: 'ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos977Aurif.m_lt_norm_cyclotomic
