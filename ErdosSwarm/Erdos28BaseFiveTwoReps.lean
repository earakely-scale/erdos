import ErdosSwarm.Erdos28BaseFiveUniqueReps

/-!
# Targets with exactly two representations in the base-five example for Erdős #28

Let `R(n)` count ordered representations of `n` by two numbers whose base-five digits lie
in `{0, 1, 3}`. Reading the digits of `n` from low to high, `R(n)` is the first coordinate
of the carry pair reached from `(1, 0)` (`sumRep_baseFive_eq_foldl`), and no digit lowers
that coordinate (`le_foldl_baseFiveStep_fst`).

* From `(1, 0)` the digits `0` and `2` keep `(1, 0)`, the digit `1` gives `(2, 1)`, and the
  digits `3` and `4` give `(2, 0)`.
* From `(2, 0)` the digits `0` and `2` keep `(2, 0)`; any other digit gives first
  coordinate at least `4`.
* From `(2, b)` with `b ≥ 1` the digit `0` gives `(2, 2b)`; any other digit gives first
  coordinate at least `4`.

So `R(n) = 2` exactly when either one base-five digit of `n` is `3` or `4` and all the others
are `0` or `2`, or the leading digit is `1` and all the others are `0` or `2`
(`sumRep_baseFive_eq_two_iff`). For example `R(7) = 2` (`7 = 12₅`) and `R(17) = 2`
(`17 = 32₅`). Below `5^k` there are `(k + 1)·2^k − 1` such `n`.

The same run gives a congruence. Reduced mod `4`, the carry pairs reachable from `(1, 0)`
have both coordinates in `{0, 1, 2}` and are never both `1` (`ModFourCarry`), and every digit
keeps this. So `R(n)` is never `3` mod `4` (`sumRep_baseFive_mod_four_ne_three`): `R(n) ≠ 3`,
and every odd value of `R` is `1` mod `4`.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics

/-- The digits `0` and `2` keep any pair `(a, 0)`. -/
theorem foldl_baseFiveStep_zero_two (w : List ℕ) (hw : ∀ r ∈ w, r = 0 ∨ r = 2) (a : ℕ) :
    w.foldl (fun p r => baseFiveStep r p) (a, 0) = (a, 0) := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [List.foldl_cons]
    have hr := hw r (by simp)
    have hstep : baseFiveStep r (a, 0) = (a, 0) := by
      rcases hr with rfl | rfl <;> simp [baseFiveStep]
    rw [hstep]
    exact ih (fun s hs => hw s (by simp [hs]))

/-- From `(2, b)` with `b ≥ 1`, a word keeps first coordinate `2` iff all its letters are `0`. -/
theorem foldl_baseFiveStep_two_pos_fst_eq_two_iff (w : List ℕ) (b : ℕ) (hb : 1 ≤ b) :
    (w.foldl (fun p r => baseFiveStep r p) (2, b)).1 = 2 ↔ ∀ r ∈ w, r = 0 := by
  induction w generalizing b with
  | nil => simp
  | cons r w ih =>
    rw [List.foldl_cons, List.forall_mem_cons]
    by_cases hr : r = 0
    · subst hr
      have hstep : baseFiveStep 0 (2, b) = (2, 2 * b) := rfl
      rw [hstep, ih (2 * b) (by omega)]
      simp
    · have hstep : 4 ≤ (baseFiveStep r (2, b)).1 := by
        unfold baseFiveStep
        split <;> (simp_all; try omega)
      have hle := le_foldl_baseFiveStep_fst w (baseFiveStep r (2, b))
      constructor
      · intro h
        omega
      · intro h
        exact absurd h.1 hr

/-- From `(2, 0)`, a word keeps first coordinate `2` iff all its letters are `0` or `2`. -/
theorem foldl_baseFiveStep_two_zero_fst_eq_two_iff (w : List ℕ) :
    (w.foldl (fun p r => baseFiveStep r p) (2, 0)).1 = 2 ↔ ∀ r ∈ w, r = 0 ∨ r = 2 := by
  induction w with
  | nil => simp
  | cons r w ih =>
    rw [List.foldl_cons, List.forall_mem_cons]
    by_cases hr : r = 0 ∨ r = 2
    · have hstep : baseFiveStep r (2, 0) = (2, 0) := by
        rcases hr with rfl | rfl <;> rfl
      rw [hstep, ih]
      exact ⟨fun h => ⟨hr, h⟩, fun h => h.2⟩
    · have hstep : 4 ≤ (baseFiveStep r (2, 0)).1 := by
        unfold baseFiveStep
        split <;> simp_all
      have hle := le_foldl_baseFiveStep_fst w (baseFiveStep r (2, 0))
      constructor
      · intro h
        omega
      · intro h
        exact absurd h.1 hr

/-- The shape of a base-five word whose run from `(1, 0)` ends with first coordinate `2`:
either one letter is `3` or `4` and all others are `0` or `2`, or one letter is `1`, the
letters before it are `0` or `2` and the letters after it are `0`. -/
def TwoRepWord (w : List ℕ) : Prop :=
  (∃ l₁ d l₂, w = l₁ ++ d :: l₂ ∧ (d = 3 ∨ d = 4) ∧ ∀ r ∈ l₁ ++ l₂, r = 0 ∨ r = 2) ∨
    (∃ l₁ l₂, w = l₁ ++ 1 :: l₂ ∧ (∀ r ∈ l₁, r = 0 ∨ r = 2) ∧ ∀ r ∈ l₂, r = 0)

/-- Prepending a letter `0` or `2` doesn't change `TwoRepWord`. -/
theorem twoRepWord_cons_zero_two {r : ℕ} (hr : r = 0 ∨ r = 2) (w : List ℕ) :
    TwoRepWord (r :: w) ↔ TwoRepWord w := by
  unfold TwoRepWord
  constructor
  · rintro (⟨l₁, d, l₂, h, hd, hall⟩ | ⟨l₁, l₂, h, h₁, h₂⟩)
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        omega
      · exact Or.inl ⟨l₁', d, l₂, h', hd, fun s hs => hall s (by simp_all)⟩
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        omega
      · exact Or.inr ⟨l₁', l₂, h', fun s hs => h₁ s (by simp [hs]), h₂⟩
  · rintro (⟨l₁, d, l₂, rfl, hd, hall⟩ | ⟨l₁, l₂, rfl, h₁, h₂⟩)
    · refine Or.inl ⟨r :: l₁, d, l₂, rfl, hd, ?_⟩
      intro s hs
      simp only [List.cons_append, List.mem_cons] at hs
      rcases hs with rfl | hs
      · exact hr
      · exact hall s hs
    · refine Or.inr ⟨r :: l₁, l₂, rfl, ?_, h₂⟩
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hr
      · exact h₁ s hs

/-- A word starting with `1` is a `TwoRepWord` iff the rest is all `0`. -/
theorem twoRepWord_cons_one (w : List ℕ) : TwoRepWord (1 :: w) ↔ ∀ r ∈ w, r = 0 := by
  unfold TwoRepWord
  constructor
  · rintro (⟨l₁, d, l₂, h, hd, hall⟩ | ⟨l₁, l₂, h, h₁, h₂⟩)
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        omega
      · have := hall 1 (by simp)
        omega
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        rw [← h'.2]
        exact h₂
      · have := h₁ 1 (by simp)
        omega
  · intro h
    exact Or.inr ⟨[], w, rfl, by simp, h⟩

/-- A word starting with `3` or `4` is a `TwoRepWord` iff the rest is all `0` or `2`. -/
theorem twoRepWord_cons_three_four {d : ℕ} (hd : d = 3 ∨ d = 4) (w : List ℕ) :
    TwoRepWord (d :: w) ↔ ∀ r ∈ w, r = 0 ∨ r = 2 := by
  unfold TwoRepWord
  constructor
  · rintro (⟨l₁, e, l₂, h, he, hall⟩ | ⟨l₁, l₂, h, h₁, h₂⟩)
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        rw [← h'.2]
        simpa using hall
      · have := hall d (by simp)
        omega
    · rcases List.cons_eq_append_iff.1 h with ⟨rfl, h'⟩ | ⟨l₁', rfl, h'⟩
      · simp only [List.cons.injEq] at h'
        omega
      · have := h₁ d (by simp)
        omega
  · intro h
    exact Or.inl ⟨[], d, w, rfl, hd, by simpa using h⟩

/-- From `(1, 0)`, a base-five word reaches first coordinate `2` iff it is a `TwoRepWord`. -/
theorem foldl_baseFiveStep_one_zero_fst_eq_two_iff (w : List ℕ) (hw : ∀ r ∈ w, r < 5) :
    (w.foldl (fun p r => baseFiveStep r p) (1, 0)).1 = 2 ↔ TwoRepWord w := by
  induction w with
  | nil => simp [TwoRepWord]
  | cons r w ih =>
    rw [List.foldl_cons]
    have hr5 : r < 5 := hw r (by simp)
    have hw' : ∀ s ∈ w, s < 5 := fun s hs => hw s (by simp [hs])
    by_cases h02 : r = 0 ∨ r = 2
    · have hstep : baseFiveStep r (1, 0) = (1, 0) := by
        rcases h02 with rfl | rfl <;> rfl
      rw [hstep, ih hw', twoRepWord_cons_zero_two h02]
    · by_cases h1 : r = 1
      · subst h1
        have hstep : baseFiveStep 1 (1, 0) = (2, 1) := rfl
        rw [hstep, foldl_baseFiveStep_two_pos_fst_eq_two_iff w 1 le_rfl, twoRepWord_cons_one]
      · have h34 : r = 3 ∨ r = 4 := by omega
        have hstep : baseFiveStep r (1, 0) = (2, 0) := by
          rcases h34 with rfl | rfl <;> rfl
        rw [hstep, foldl_baseFiveStep_two_zero_fst_eq_two_iff, twoRepWord_cons_three_four h34]

/-- `R(n) = 2` exactly when either one base-five digit of `n` is `3` or `4` and all the others
are `0` or `2`, or one digit is `1`, the digits below it are `0` or `2`, and the digits above it
are `0` (so the `1` is the leading digit). -/
theorem sumRep_baseFive_eq_two_iff (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 2 ↔ TwoRepWord (Nat.digits 5 n) := by
  rw [ErdosSwarm.Erdos28BaseFiveIntervals.sumRep_baseFive_eq_foldl]
  exact foldl_baseFiveStep_one_zero_fst_eq_two_iff _
    (fun _ hr => Nat.digits_lt_base (by norm_num) hr)

/-- Digit form of the second case: in `Nat.digits` the `1` is the last (leading) digit, since
the leading digit is nonzero. -/
theorem sumRep_baseFive_eq_two_iff' (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n = 2 ↔
      (∃ l₁ d l₂, Nat.digits 5 n = l₁ ++ d :: l₂ ∧ (d = 3 ∨ d = 4) ∧
          ∀ r ∈ l₁ ++ l₂, r = 0 ∨ r = 2) ∨
        (∃ l, Nat.digits 5 n = l ++ [1] ∧ ∀ r ∈ l, r = 0 ∨ r = 2) := by
  rw [sumRep_baseFive_eq_two_iff, TwoRepWord]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨l₁, l₂, h, h₁, h₂⟩
    refine ⟨l₁, ?_, h₁⟩
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l₂', z, rfl⟩
    · exact h
    · exfalso
      have hz : z = 0 := h₂ z (by simp)
      have hn : n ≠ 0 := by
        rintro rfl
        simp at h
      have hlast := Nat.getLast_digit_ne_zero 5 hn
      have heq : (Nat.digits 5 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) = z := by
        simp [h]
      exact hlast (heq.trans hz)
  · rintro ⟨l, h, hl⟩
    exact ⟨l, [], h, hl, by simp⟩

/-- The residues mod `4` of the carry pairs reachable from `(1, 0)`: both coordinates are
`0`, `1` or `2` mod `4`, and not both `1`. -/
def ModFourCarry (p : ℕ × ℕ) : Prop :=
  p.1 % 4 < 3 ∧ p.2 % 4 < 3 ∧ ¬ (p.1 % 4 = 1 ∧ p.2 % 4 = 1)

/-- One base-five step keeps `ModFourCarry`. -/
theorem modFourCarry_baseFiveStep (r : ℕ) {p : ℕ × ℕ} (hp : ModFourCarry p) :
    ModFourCarry (baseFiveStep r p) := by
  obtain ⟨a, b⟩ := p
  unfold ModFourCarry at hp ⊢
  unfold baseFiveStep
  split <;> (simp only; omega)

/-- A base-five word keeps `ModFourCarry`. -/
theorem modFourCarry_foldl (w : List ℕ) {p : ℕ × ℕ} (hp : ModFourCarry p) :
    ModFourCarry (w.foldl (fun p r => baseFiveStep r p) p) := by
  induction w generalizing p with
  | nil => exact hp
  | cons r w ih => exact ih (modFourCarry_baseFiveStep r hp)

/-- `R(n)` is never `3` mod `4`: the carry pair from `(1, 0)` stays in `ModFourCarry`.
In particular `R(n) ≠ 3`, and every odd value of `R` is `1` mod `4`. -/
theorem sumRep_baseFive_mod_four_ne_three (n : ℕ) :
    sumRep (digitFamily 5 {0, 1, 3}) n % 4 ≠ 3 := by
  rw [ErdosSwarm.Erdos28BaseFiveIntervals.sumRep_baseFive_eq_foldl]
  have h := modFourCarry_foldl (Nat.digits 5 n) (p := (1, 0)) (by norm_num [ModFourCarry])
  unfold ModFourCarry at h
  omega

end ErdosSwarm.Erdos28Windows
