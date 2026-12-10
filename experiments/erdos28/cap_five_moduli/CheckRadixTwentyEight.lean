import ErdosSwarm

/-! Checks for the radix-28 cap-five digit basis, its windows at `k = 0, 1, 2` and the
restriction lemma. The classification in `classify.py` is computed, not checked here. -/

open Finset ErdosSwarm.Erdos28Windows

-- The digit set is the one in the task.
example : digits28 = {0, 1, 2, 4, 5, 8, 10, 17, 22} := rfl
example : digits28.card = 9 := by decide +kernel

-- `GoodDigits 28 5 digits28`, with the definition unfolded.
example : digits28 ⊆ range 28 ∧ (∀ r < 28, ∃ d ∈ digits28, ∃ e ∈ digits28, d + e = r) ∧
    ∀ r < 28, (digitResiduePairs 28 digits28 r).card ≤ 5 :=
  goodDigits_twentyeight_five
example : GoodDigits 28 5 digits28 := goodDigits_twentyeight_five

-- Cap five is attained, at residues 2, 4, 6 and 10, so cap four fails.
example : ∀ r ∈ [2, 4, 6, 10], (digitResiduePairs 28 digits28 r).card = 5 := by decide +kernel
example : ¬ GoodDigits 28 4 digits28 := fun h => by
  have := h.2.2 2 (by norm_num)
  have h5 : (digitResiduePairs 28 digits28 2).card = 5 := by decide +kernel
  omega

-- The window family for every `k`, and `k = 0, 1, 2`.
example (k : ℕ) : Feasible 0 (5 ^ k) (28 ^ k - 1) := feasible_twentyeight k
example : Feasible 0 1 0 := by simpa using feasible_twentyeight 0
example : Feasible 0 5 27 := by simpa using feasible_twentyeight 1
example : Feasible 0 25 783 := by simpa using feasible_twentyeight 2
example : search 0 5 27 = true := (search_iff 0 5 27).mpr (by simpa using feasible_twentyeight 1)
example : search 0 25 783 = true :=
  (search_iff 0 25 783).mpr (by simpa using feasible_twentyeight 2)
-- Independently: the one-digit block is `digits28` with ordinary counts in [1, 5] on [0, 27],
-- and the two-digit block has 81 elements.
example : digitBlock 28 digits28 1 = digits28 := by decide +kernel
example : ∀ n < 28, 1 ≤ cnt digits28 n ∧ cnt digits28 n ≤ 5 := by decide +kernel
example : (digitBlock 28 digits28 2).card = 81 := by decide +kernel

-- The restriction lemma, and its cap-four instance: the accepted bound `q ≤ 56`.
example {q C N : ℕ} {D : Finset ℕ} (hq : 0 < q) (h : GoodDigits q C D)
    (hN : ¬ Feasible 0 C N) : q ≤ N :=
  le_of_goodDigits_of_not_feasible hq h hN
example {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (h : GoodDigits q 4 D) : q ≤ 56 :=
  le_of_goodDigits_of_not_feasible hq h not_feasible_zero_four_fiftysix
-- With the cap-five cutoff at 70 (computed in classify.py section 4), radix at most 70.
example (h70 : ¬ Feasible 0 5 70) {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (h : GoodDigits q 5 D) :
    q ≤ 70 :=
  le_of_goodDigits_of_not_feasible hq h h70
-- digits28 also gives the ordinary window [0, 27] through the restriction lemma.
example : Feasible 0 5 27 := feasible_pred_of_goodDigits (by norm_num) goodDigits_twentyeight_five

-- The Lean enumeration `digitBases` agrees with the cap-five counts for q = 1, …, 15 in
-- classify.log, and lists `digits28` at q = 28.
example : (List.range' 1 15).map (fun q => (digitBases q 5).length) =
    [1, 1, 2, 3, 6, 9, 14, 16, 35, 36, 50, 38, 80, 50, 99] := by decide +kernel
example : digits28 ∈ digitBases 28 5 := mem_digitBases_iff.mpr goodDigits_twentyeight_five

/-- info: 'ErdosSwarm.Erdos28Windows.goodDigits_twentyeight_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goodDigits_twentyeight_five

/-- info: 'ErdosSwarm.Erdos28Windows.feasible_twentyeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms feasible_twentyeight

/-- info: 'ErdosSwarm.Erdos28Windows.le_of_goodDigits_of_not_feasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms le_of_goodDigits_of_not_feasible
