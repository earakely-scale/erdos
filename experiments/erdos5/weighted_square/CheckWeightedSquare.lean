import ErdosSwarm

/-!
# Fixture: the finite weighted square for the inclusive prime-pair count (Erdős #5, step 3)

Restates `ErdosSwarm.Erdos5.primePairCount_le_weightedSquare` and its two definitions through the
root import only, and checks:

* `z = 1`: the support is `{1}` and the bound reads `primePairCount X h ≤ R + (X + 1) + 1`;
* a negative coefficient at the odd prime `3` (`R = z = 3`, `λ 3 = -1`), with the main term
  evaluated exactly (`1/3` for `h = 2`);
* `p + h > X`: `primePairCount 5 2 = 2` counts `p = 5` although `7 > 5`, and the bound applies;
* an odd shift `h = 3` (main term `2` with `λ ≡ 1`, `primePairCount 10 3 = 1`).
-/

open Finset ErdosSwarm.Erdos5

-- ## The definitions and the theorem, restated

example (R : ℕ) :
    oddPrimorial R = ∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p), p := rfl

example (R z : ℕ) : sieveSupport R z = (oddPrimorial R).divisors.filter (· ≤ z) := rfl

example (X h : ℕ) : primePairCount X h =
    ((Finset.range (X + 1)).filter fun p => p.Prime ∧ (p + h).Prime).card := rfl

example (R z X h : ℕ) (hz : 1 ≤ z) (lam : ℕ → ℝ)
    (hlam1 : lam 1 = 1) (hlam : ∀ i ∈ sieveSupport R z, |lam i| ≤ i) :
    (primePairCount X h : ℝ) ≤
      R + ((X : ℝ) + 1) * ∑ i ∈ sieveSupport R z, ∑ j ∈ sieveSupport R z,
          lam i * lam j * (rootCount h (Nat.lcm i j) : ℝ) / (Nat.lcm i j : ℝ) +
        (z : ℝ) ^ 6 :=
  primePairCount_le_weightedSquare R z X h hz lam hlam1 hlam

-- ## `z = 1`: only `i = j = 1`

theorem sieveSupport_one (R : ℕ) : sieveSupport R 1 = {1} := by
  ext i
  simp only [mem_singleton]
  constructor
  · intro hi
    exact le_antisymm (le_of_mem_sieveSupport hi) (pos_of_mem_sieveSupport hi)
  · rintro rfl
    exact one_mem_sieveSupport le_rfl

example (R X h : ℕ) : (primePairCount X h : ℝ) ≤ R + ((X : ℝ) + 1) + 1 := by
  have hb := primePairCount_le_weightedSquare R 1 X h le_rfl (fun _ => 1) rfl (by
    intro i hi
    rw [sieveSupport_one, mem_singleton] at hi
    subst hi
    norm_num)
  rw [sieveSupport_one] at hb
  simpa [rootCount_one] using hb

-- ## `R = z = 3`: support `{1, 3}`, negative coefficient at `3`

example : oddPrimorial 3 = 3 := by decide
example : sieveSupport 3 3 = {1, 3} := by decide
example : sieveSupport 10 15 = {1, 3, 5, 7, 15} := by decide
example : rootCount 2 3 = 2 := by decide
example : rootCount 3 3 = 1 := by decide

/-- The coefficients `λ 3 = -1`, otherwise `1`. -/
def negThree (i : ℕ) : ℝ := if i = 3 then -1 else 1

theorem negThree_ok : ∀ i ∈ sieveSupport 3 3, |negThree i| ≤ i := by
  rw [show sieveSupport 3 3 = {1, 3} by decide]
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl <;> norm_num [negThree]

/-- The main term at `h = 2` with the negative coefficient: `1 - 2·(2/3) + 2/3 = 1/3`. -/
theorem mainTerm_negThree :
    ∑ i ∈ sieveSupport 3 3, ∑ j ∈ sieveSupport 3 3,
      negThree i * negThree j * (rootCount 2 (Nat.lcm i j) : ℝ) / (Nat.lcm i j : ℝ) = 1 / 3 := by
  rw [show sieveSupport 3 3 = {1, 3} by decide]
  rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_singleton]
  rw [show Nat.lcm 1 1 = 1 by decide, show Nat.lcm 1 3 = 3 by decide,
    show Nat.lcm 3 1 = 3 by decide, show Nat.lcm 3 3 = 3 by decide,
    show rootCount 2 1 = 1 by decide, show rootCount 2 3 = 2 by decide]
  norm_num [negThree]

example : (primePairCount 10 2 : ℝ) ≤ 3 + ((10 : ℝ) + 1) * (1 / 3) + (3 : ℝ) ^ 6 := by
  have hb := primePairCount_le_weightedSquare 3 3 10 2 (by norm_num) negThree
    (by norm_num [negThree]) negThree_ok
  rw [mainTerm_negThree] at hb
  exact_mod_cast hb

-- ## `p + h > X` is counted: `p = 5`, `p + 2 = 7 > 5`

example : primePairCount 5 2 = 2 := by decide

example : (2 : ℝ) ≤ 3 + ((5 : ℝ) + 1) * (1 / 3) + (3 : ℝ) ^ 6 := by
  have hb := primePairCount_le_weightedSquare 3 3 5 2 (by norm_num) negThree
    (by norm_num [negThree]) negThree_ok
  rw [mainTerm_negThree, show primePairCount 5 2 = 2 by decide] at hb
  exact_mod_cast hb

-- ## An odd shift, `h = 3`, with `λ ≡ 1`

theorem mainTerm_odd :
    ∑ i ∈ sieveSupport 3 3, ∑ j ∈ sieveSupport 3 3,
      (fun _ => (1 : ℝ)) i * (fun _ => (1 : ℝ)) j * (rootCount 3 (Nat.lcm i j) : ℝ) /
        (Nat.lcm i j : ℝ) = 2 := by
  rw [show sieveSupport 3 3 = {1, 3} by decide]
  rw [sum_insert (by decide), sum_singleton, sum_insert (by decide), sum_singleton,
    sum_insert (by decide), sum_singleton]
  rw [show Nat.lcm 1 1 = 1 by decide, show Nat.lcm 1 3 = 3 by decide,
    show Nat.lcm 3 1 = 3 by decide, show Nat.lcm 3 3 = 3 by decide,
    show rootCount 3 1 = 1 by decide, show rootCount 3 3 = 1 by decide]
  norm_num

example : primePairCount 10 3 = 1 := by decide

example : (primePairCount 10 3 : ℝ) ≤ 3 + ((10 : ℝ) + 1) * 2 + (3 : ℝ) ^ 6 := by
  have hb := primePairCount_le_weightedSquare 3 3 10 3 (by norm_num) (fun _ => 1) rfl (by
    rw [show sieveSupport 3 3 = {1, 3} by decide]
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num)
  rw [mainTerm_odd] at hb
  exact_mod_cast hb

#print axioms primePairCount_le_weightedSquare
#print axioms primePairCount_le_add_sum_sq
#print axioms sum_sq_eq_sum_sum_pairCount
