import ErdosSwarm

/-!
# Check: Erdős #667, `c(p, q)` is monotone in `q`

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos667/monotone/CheckMonotone.lean`
-/

open Erdos667

-- The Results export against the pinned statement.
example : type_of% @_root_.Erdos667.erdos_667.variants.monotoneOn :=
  ErdosSwarm.Results.erdos_667_variants_monotoneOn

-- The same statement written out (binders as in pinned 667.lean, line 89).
example (p : ℕ) : MonotoneOn (c p) (Set.Icc 1 (Nat.choose (p - 1) 2 + 1)) :=
  ErdosSwarm.Results.erdos_667_variants_monotoneOn p

-- An instance: for `p = 4` the interval is `[1, 4]`, and `c(4, 2) ≤ c(4, 4)`.
example : c 4 2 ≤ c 4 4 :=
  ErdosSwarm.Results.erdos_667_variants_monotoneOn 4
    (by norm_num [Nat.choose]) (by norm_num [Nat.choose]) (by norm_num)

-- The stronger form: `c p` is monotone on all of `ℕ`, also past `C(p-1, 2) + 1`.
example (p : ℕ) : Monotone (c p) := ErdosSwarm.Erdos667.c_mono p
example : c 3 1 ≤ c 3 10 := ErdosSwarm.Erdos667.c_mono 3 (by norm_num)

-- The ingredients: `H` is monotone in `q` and bounded by `n`; the terms lie in `[0, 1]`.
example (n : ℕ) : H 5 3 n ≤ H 5 7 n := ErdosSwarm.Erdos667.H_mono (by norm_num) n
example (p q n : ℕ) : H p q n ≤ n := ErdosSwarm.Erdos667.H_le p q n
example (p q n : ℕ) :
    0 ≤ Real.log (H p q n) / Real.log n ∧ Real.log (H p q n) / Real.log n ≤ 1 :=
  ⟨ErdosSwarm.Erdos667.ratio_nonneg p q n, ErdosSwarm.Erdos667.ratio_le_one p q n⟩

#print axioms ErdosSwarm.Results.erdos_667_variants_monotoneOn
#print axioms ErdosSwarm.Erdos667.c_mono
