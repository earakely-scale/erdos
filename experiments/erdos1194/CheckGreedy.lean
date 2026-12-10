import ErdosSwarm

/-! Checks for the greedy perfect difference set of Erdős problem 1194. -/

open Filter

namespace Erdos1194

/-- The FC statement, restated verbatim. -/
example : ∃ A : Set ℕ, IsPerfectDifferenceSetInt A :=
  ErdosSwarm.Results.erdos_1194_variants_exists_perfect_difference_set

open ErdosSwarm.Erdos1194

/-- The first greedy steps: `d = 1, 2, 3` add `{2, 3}`, `{9, 11}`, `{26, 29}`. -/
example : seq 3 = {2, 3, 9, 11, 26, 29} := by decide

/-- Step 6 adds nothing, since `6 = 9 - 3` is already a difference. -/
example : seq 6 = seq 5 := by decide

/-- Unpacked: every nonzero integer is `a - b` for exactly one ordered pair of the set. -/
example : 0 ∉ greedySet ∧ ∀ x : ℤ, x ≠ 0 →
    ∃! p : ℕ × ℕ, p.1 ∈ greedySet ∧ p.2 ∈ greedySet ∧ (p.1 : ℤ) - p.2 = x := by
  obtain ⟨h0, -, hinj, hsurj⟩ := greedySet_isPerfectDifferenceSetInt
  refine ⟨h0, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, h⟩ := hsurj (show (x : ZMod 0) ∈ {y : ZMod 0 | y ≠ 0} from hx)
  refine ⟨(a, b), ⟨ha, hb, h⟩, ?_⟩
  rintro ⟨c, e⟩ ⟨hc, he, hce⟩
  have hce' : c ≠ e := by
    rintro rfl
    exact hx (by simpa using hce.symm)
  exact hinj ⟨hc, he, hce'⟩ ⟨ha, hb, hab⟩ (show ((c : ℤ) - e) = (a : ℤ) - b by
    rw [hce]; exact h.symm)

/-- `a_1 = 3`, `a_2 = 11`, `a_3 = 29` in the notation of the problem. -/
example : IsLargerElement greedySet 1 3 ∧ IsLargerElement greedySet 2 11 ∧
    IsLargerElement greedySet 3 29 := by
  have h : ∀ x ∈ ({2, 3, 9, 11, 26, 29} : Finset ℕ), x ∈ greedySet := fun x hx ↦
    mem_greedySet (n := 3) (by rw [show seq 3 = {2, 3, 9, 11, 26, 29} by decide]; exact hx)
  exact ⟨⟨h 3 (by decide), 2, h 2 (by decide), rfl⟩, ⟨h 11 (by decide), 9, h 9 (by decide), rfl⟩,
    ⟨h 29 (by decide), 26, h 26 (by decide), rfl⟩⟩

/-- The larger element of the representation of `3` is unique (FC's API lemma). -/
example (a : ℕ) (ha : IsLargerElement greedySet 3 a) : a = 29 := by
  refine IsLargerElement.unique greedySet_isPerfectDifferenceSetInt (by norm_num) ha ?_
  exact ⟨mem_greedySet (n := 3) (by decide), 26, mem_greedySet (n := 3) (by decide), rfl⟩

end Erdos1194

/--
info: 'ErdosSwarm.Results.erdos_1194_variants_exists_perfect_difference_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_1194_variants_exists_perfect_difference_set
