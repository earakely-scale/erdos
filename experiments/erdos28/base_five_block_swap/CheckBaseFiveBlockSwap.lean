import ErdosSwarm

/-! Check the block swap identities in context: the low digit `1` (incoming pair `(2, 1)`,
so a nonzero overflow), the positive high target `2`, the blocks for `m = 2, 3` with
`C = 3`, and both neutral words `18 = [3, 3]` and `23 = [3, 4]`. The concrete counts
match a brute-force count of ordered pairs with digits in `{0, 1, 3}`. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows ErdosSwarm.Erdos28BaseFiveIntervals

example {C m : ℕ} (hm : 1 ≤ m) (hmC : m ≤ C) {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3})
        (u + 5 ^ k * (Nat.ofDigits 5 (baseFiveRelativeWord C m) +
          5 ^ baseFiveRelativeWidth C * h)) =
      m * sumRep (digitFamily 5 {0, 1, 3})
        (u + 5 ^ k * (Nat.ofDigits 5 (baseFiveRelativeWord C 1) +
          5 ^ baseFiveRelativeWidth C * h)) :=
  sumRep_baseFiveRelativeWord_context hm hmC hu h

example (C m : ℕ) : Nat.ofDigits 5 (baseFiveRelativeWord C m) % 5 = 3 :=
  ofDigits_baseFiveRelativeWord_mod_five C m

example {k u : ℕ} (hu : u < 5 ^ k) (h : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (18 + 25 * h)) =
      sumRep (digitFamily 5 {0, 1, 3}) (u + 5 ^ k * (23 + 25 * h)) :=
  sumRep_baseFive_eighteen_context_eq_twentyThree hu h

example (p : ℕ × ℕ) :
    [3, 3].foldl (fun p r => baseFiveStep r p) p = (4 * p.1 + 2 * p.2, 0) ∧
      [3, 4].foldl (fun p r => baseFiveStep r p) p = (4 * p.1 + 2 * p.2, 0) :=
  foldl_baseFive_three_three_eq_three_four p

/-- The low digit `1` leaves one overflow representation: the incoming pair is `(2, 1)`. -/
theorem checkBlockSwap_pair_one : baseFivePair 1 1 = (2, 1) := by
  have h := baseFivePair_succ (k := 0) (n := 0) (r := 1) (by decide) (by decide)
  rw [baseFivePair_zero] at h
  exact h

example : baseFiveRelativeWidth 3 = 8 ∧
    [1, 2, 3].map (fun m => Nat.ofDigits 5 (baseFiveRelativeWord 3 m)) = [508, 12558, 62558] ∧
    [1, 2, 3].map (fun m => 1 + 5 * (Nat.ofDigits 5 (baseFiveRelativeWord 3 m) + 5 ^ 8 * 2)) =
      [3908791, 3969041, 4219041] := by
  decide

/-- With `u = 1`, `k = 1` and `h = 2`, the blocks for `1, 2, 3` give `40, 80, 120`. -/
theorem checkBlockSwap_counts :
    sumRep (digitFamily 5 {0, 1, 3}) 3908791 = 40 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 3969041 = 80 ∧
      sumRep (digitFamily 5 {0, 1, 3}) 4219041 = 120 := by
  have hctx (m : ℕ) (hm : 1 ≤ m) :
      sumRep (digitFamily 5 {0, 1, 3})
          (1 + 5 ^ 1 * (Nat.ofDigits 5 (baseFiveRelativeWord 3 m) +
            5 ^ (baseFiveRelativeWord 3 m).length * 2)) =
        ([2].foldl (fun p r => baseFiveStep r p) (8 * m * (2 * 2 + 1), 0)).1 := by
    rw [sumRep_baseFive_word_context _ (fun _ => lt_five_of_mem_baseFiveRelativeWord)
      (by decide) 2, checkBlockSwap_pair_one, foldl_baseFiveRelativeWord 3 hm,
      show Nat.digits 5 2 = [2] by norm_num]
  have h1 := hctx 1 (by decide)
  have h2 := hctx 2 (by decide)
  have h3 := hctx 3 (by decide)
  have e : [1, 2, 3].map (fun m => 1 + 5 ^ 1 * (Nat.ofDigits 5 (baseFiveRelativeWord 3 m) +
      5 ^ (baseFiveRelativeWord 3 m).length * 2)) = [3908791, 3969041, 4219041] := by
    decide
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  rw [e.1] at h1
  rw [e.2.1] at h2
  rw [e.2.2] at h3
  exact ⟨h1.trans (by decide), h2.trans (by decide), h3.trans (by decide)⟩

/-- The same context through the swap theorem: `m = 2` and `m = 3` give twice and three
times the count of the block for `1`. -/
example : sumRep (digitFamily 5 {0, 1, 3}) 3969041 =
      2 * sumRep (digitFamily 5 {0, 1, 3}) 3908791 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 4219041 =
      3 * sumRep (digitFamily 5 {0, 1, 3}) 3908791 := by
  have h2 := sumRep_baseFiveRelativeWord_context (C := 3) (m := 2) (by decide) (by decide)
    (k := 1) (u := 1) (by decide) 2
  have h3 := sumRep_baseFiveRelativeWord_context (C := 3) (m := 3) (by decide) (by decide)
    (k := 1) (u := 1) (by decide) 2
  have e : [1, 2, 3].map (fun m => 1 + 5 ^ 1 * (Nat.ofDigits 5 (baseFiveRelativeWord 3 m) +
      5 ^ baseFiveRelativeWidth 3 * 2)) = [3908791, 3969041, 4219041] := by
    decide
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  rw [e.1, e.2.1] at h2
  rw [e.1, e.2.2] at h3
  exact ⟨h2, h3⟩

/-- Both neutral words in the same context (`u = 1`, `k = 1`, `h = 2`) give the count `10`. -/
example : sumRep (digitFamily 5 {0, 1, 3}) 341 = sumRep (digitFamily 5 {0, 1, 3}) 366 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 341 = 10 := by
  have hn := sumRep_baseFive_eighteen_context_eq_twentyThree (k := 1) (u := 1) (by decide) 2
  have hc := sumRep_baseFive_word_context [3, 3] (by decide) (k := 1) (u := 1) (by decide) 2
  rw [checkBlockSwap_pair_one, show Nat.digits 5 2 = [2] by norm_num,
    show 1 + 5 ^ 1 * (Nat.ofDigits 5 [3, 3] + 5 ^ [3, 3].length * 2) = 341 by decide] at hc
  rw [show 1 + 5 ^ 1 * (18 + 25 * 2) = 341 by decide,
    show 1 + 5 ^ 1 * (23 + 25 * 2) = 366 by decide] at hn
  exact ⟨hn, hc.trans (by decide)⟩

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFiveRelativeWord_context' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFiveRelativeWord_context

/-- info: 'ErdosSwarm.Erdos28Windows.ofDigits_baseFiveRelativeWord_mod_five' depends on axioms:
  [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ofDigits_baseFiveRelativeWord_mod_five

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_eighteen_context_eq_twentyThree' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_eighteen_context_eq_twentyThree

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFive_word_swap' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFive_word_swap

/-- info: 'checkBlockSwap_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkBlockSwap_counts
