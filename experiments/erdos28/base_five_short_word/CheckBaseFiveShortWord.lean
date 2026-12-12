import ErdosSwarm

/-! Check the logarithmic word and its concrete representation counts at binary boundaries. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows

example (m : ℕ) : (baseFiveShortWord m).length = 2 * Nat.log 2 (m - 1) + 4 :=
  length_baseFiveShortWord m

example (m : ℕ) : ∀ r ∈ baseFiveShortWord m, r < 5 :=
  fun _ => lt_five_of_mem_baseFiveShortWord

example {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    (baseFiveShortWord m).foldl (fun p r => baseFiveStep r p) (a, b) =
      (4 * m * (2 * a + b), 0) :=
  foldl_baseFiveShortWord hm a b

example {m : ℕ} (hm : 2 ≤ m) :
    5 ^ (2 * Nat.log 2 (m - 1) + 4) ≤ 625 * (m - 1) ^ 5 := by
  simpa only [length_baseFiveShortWord] using pow_length_baseFiveShortWord_le hm

example (w : List ℕ) {m : ℕ}
    (hp : 0 < (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1)
    (hd : m ∣ (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1) :
    m ≤ 3 ^ w.length :=
  le_three_pow_length_of_dvd_baseFiveFold w hp hd

example {m : ℕ} (hm : 2 ≤ m) :
    ∃ n < 625 * (m - 1) ^ 5, sumRep (digitFamily 5 {0, 1, 3}) n = 8 * m :=
  ⟨Nat.ofDigits 5 (baseFiveShortWord m),
    (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5)
      (fun _ => lt_five_of_mem_baseFiveShortWord)).trans_le (pow_length_baseFiveShortWord_le hm),
    sumRep_baseFiveShortWord hm⟩

example : baseFiveShortWord 2 = [3, 1, 0, 4] ∧
    baseFiveShortWord 8 = [3, 1, 2, 0, 2, 0, 0, 4] ∧
    baseFiveShortWord 9 = [3, 1, 0, 0, 0, 0, 4, 0, 0, 0] := by decide

example : (baseFiveShortWord 256).length = 18 ∧ (baseFiveShortWord 257).length = 20 ∧
    (baseFiveShortWord 257).foldl (fun p r => baseFiveStep r p) (7, 2) = (16448, 0) := by
  decide

example : sumRep (digitFamily 5 {0, 1, 3}) 313808 = 64 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 195312508 = 2056 :=
  ⟨sumRep_baseFiveShortWord (m := 8) (by decide), sumRep_baseFiveShortWord (m := 257) (by decide)⟩

/-- info: 'ErdosSwarm.Erdos28Windows.length_baseFiveShortWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms length_baseFiveShortWord

/-- info: 'ErdosSwarm.Erdos28Windows.lt_five_of_mem_baseFiveShortWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lt_five_of_mem_baseFiveShortWord

/-- info: 'ErdosSwarm.Erdos28Windows.foldl_baseFiveShortWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foldl_baseFiveShortWord

/-- info: 'ErdosSwarm.Erdos28Windows.pow_length_baseFiveShortWord_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow_length_baseFiveShortWord_le

/-- info: 'ErdosSwarm.Erdos28Windows.sumRep_baseFiveShortWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sumRep_baseFiveShortWord

/-- info: 'ErdosSwarm.Erdos28Windows.le_three_pow_length_of_dvd_baseFiveFold' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_three_pow_length_of_dvd_baseFiveFold
