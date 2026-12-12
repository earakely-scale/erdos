import ErdosSwarm

/-! Check divisibility for every modulus and evaluate the forcing words at three and six. -/

open AdditiveCombinatorics ErdosSwarm.Erdos28Windows Finset

example {m : ℕ} (hm : 0 < m) :
    {n : ℕ | m ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 :=
  hasDensity_one_dvd_sumRep_baseFive hm

example {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    ((range ((5 ^ (m + 2)) ^ k)).filter fun n => ¬ m ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      (5 ^ (m + 2) - 1) ^ k :=
  card_baseFive_not_dvd_le_pow hm k

example {m : ℕ} (hm : 2 ≤ m) (a b : ℕ) :
    ([3, 1] ++ List.replicate (m - 2) 2 ++ [0, 4]).foldl (fun p r => baseFiveStep r p) (a, b) =
      (4 * m * (2 * a + b), 0) :=
  foldl_baseFiveModulusWord hm a b

example : {n : ℕ | 1 ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 :=
  hasDensity_one_dvd_sumRep_baseFive (by decide)

example : {n : ℕ | 3 ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 ∧
    {n : ℕ | 6 ∣ sumRep (digitFamily 5 {0, 1, 3}) n}.HasDensity 1 :=
  ⟨hasDensity_one_dvd_sumRep_baseFive (by decide), hasDensity_one_dvd_sumRep_baseFive (by decide)⟩

example (k : ℕ) :
    ((range (3125 ^ k)).filter fun n => ¬ 3 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤ 3124 ^ k :=
  card_baseFive_not_dvd_le_pow (m := 3) (by decide) k

example (k : ℕ) :
    ((range (390625 ^ k)).filter fun n => ¬ 6 ∣ sumRep (digitFamily 5 {0, 1, 3}) n).card ≤
      390624 ^ k :=
  card_baseFive_not_dvd_le_pow (m := 6) (by decide) k

private theorem sumRep_at_word {m : ℕ} (hm : 2 ≤ m) :
    sumRep (digitFamily 5 {0, 1, 3}) (Nat.ofDigits 5 (baseFiveModulusWord m)) = 8 * m := by
  let w := baseFiveModulusWord m
  have hw : ∀ r ∈ w, r < 5 := fun _ => lt_five_of_mem_baseFiveModulusWord
  have heval := baseFivePair_append_word w hw (k := 0) (n := 0) (by decide)
  simp only [Nat.zero_add, pow_zero, one_mul, baseFivePair_zero] at heval
  rw [sumRep_digitFamily_eq_block_of_lt (by decide) (by decide)
    (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 5) hw)]
  change (baseFivePair w.length (Nat.ofDigits 5 w)).1 = 8 * m
  rw [heval, foldl_baseFiveModulusWord hm]
  simp
  ring

example : sumRep (digitFamily 5 {0, 1, 3}) 2558 = 24 ∧
    sumRep (digitFamily 5 {0, 1, 3}) 320308 = 48 :=
  ⟨sumRep_at_word (m := 3) (by decide), sumRep_at_word (m := 6) (by decide)⟩

/-- info: 'ErdosSwarm.Erdos28Windows.foldl_baseFiveModulusWord' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foldl_baseFiveModulusWord

/-- info: 'ErdosSwarm.Erdos28Windows.card_baseFive_not_dvd_le_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_baseFive_not_dvd_le_pow

/-- info: 'ErdosSwarm.Erdos28Windows.hasDensity_one_dvd_sumRep_baseFive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDensity_one_dvd_sumRep_baseFive
