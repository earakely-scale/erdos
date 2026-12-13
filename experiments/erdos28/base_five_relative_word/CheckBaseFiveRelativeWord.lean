import ErdosSwarm

/-! Check the equal-width blocks, their encoded targets, and a nonzero incoming overflow. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (C m : ℕ) : baseFiveRelativeWord C m =
    baseFiveShortWord (2 * m) ++ List.replicate
      (baseFiveRelativeWidth C - (baseFiveShortWord (2 * m)).length) 0 := rfl

example {C m : ℕ} (hm : m ≤ C) :
    (baseFiveRelativeWord C m).length = 2 * Nat.log 2 (2 * C - 1) + 4 :=
  length_baseFiveRelativeWord hm

example (C m : ℕ) : ∀ r ∈ baseFiveRelativeWord C m, r < 5 :=
  fun _ => lt_five_of_mem_baseFiveRelativeWord

example (C : ℕ) {m : ℕ} (hm : 1 ≤ m) (a b : ℕ) :
    (baseFiveRelativeWord C m).foldl (fun p r => baseFiveStep r p) (a, b) =
      (8 * m * (2 * a + b), 0) :=
  foldl_baseFiveRelativeWord C hm a b

example (C : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    sumRep (digitFamily 5 {0, 1, 3}) (Nat.ofDigits 5 (baseFiveRelativeWord C m)) = 16 * m :=
  sumRep_baseFiveRelativeWord C hm

example (C : ℕ) :
    Set.InjOn (fun m => Nat.ofDigits 5 (baseFiveRelativeWord C m)) (Set.Icc 1 C) :=
  injOn_ofDigits_baseFiveRelativeWord C

example : (baseFiveRelativeWord 1 1).length = 4 ∧
    (baseFiveRelativeWord 1 1).foldl (fun p r => baseFiveStep r p) (2, 1) = (40, 0) := by
  decide

example : sumRep (digitFamily 5 {0, 1, 3}) (Nat.ofDigits 5 (baseFiveRelativeWord 1 1)) = 16 :=
  sumRep_baseFiveRelativeWord 1 (m := 1) (by decide)

example : [1, 2, 3].map (fun m =>
      ((baseFiveRelativeWord 3 m).length, Nat.ofDigits 5 (baseFiveRelativeWord 3 m))) =
    [(8, 508), (8, 12558), (8, 62558)] := by decide

example : [1, 2, 3].map (fun m =>
      (baseFiveRelativeWord 3 m).foldl (fun p r => baseFiveStep r p) (2, 1)) =
    [(40, 0), (80, 0), (120, 0)] := by decide

example : sumRep (digitFamily 5 {0, 1, 3}) 508 = 16 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 12558 = 32 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 62558 = 48 :=
  ⟨sumRep_baseFiveRelativeWord 3 (m := 1) (by decide),
   sumRep_baseFiveRelativeWord 3 (m := 2) (by decide),
   sumRep_baseFiveRelativeWord 3 (m := 3) (by decide)⟩

/-- info: 'ErdosSwarm.Erdos28Windows.length_baseFiveRelativeWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms length_baseFiveRelativeWord

/-- info: 'ErdosSwarm.Erdos28Windows.lt_five_of_mem_baseFiveRelativeWord' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lt_five_of_mem_baseFiveRelativeWord

/-- info: 'ErdosSwarm.Erdos28Windows.foldl_baseFiveRelativeWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foldl_baseFiveRelativeWord

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFiveRelativeWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFiveRelativeWord

/-- info: 'ErdosSwarm.Erdos28Windows.injOn_ofDigits_baseFiveRelativeWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms injOn_ofDigits_baseFiveRelativeWord
