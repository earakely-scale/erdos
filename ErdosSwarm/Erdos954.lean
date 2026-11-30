import FormalConjectures.ErdosProblems.«954»

/-!
# Erdős Problem 954: the lower bound `x ≤ solutionCount x`

Write `N m n = pairCount rosen m n`. For `m ≥ 1`, `rosen (m + 1)` is the least `n` with
`N m n < n`, so `n ≤ N m n` for every `n < rosen (m + 1)`. The sequence is strictly increasing:
for `a = rosen m` (with `m ≥ 2`) the pairs counted by `N (m - 1) (a - 1)`, plus the new pair
`(0, m)`, are all counted by `N m a`, so `a ≤ N m a` and hence `rosen (m + 1) > a`.
Since `rosen 2 = 3`, this gives `x < rosen (x + 1)` for `x ≥ 1`, and so `x ≤ N x x`.
-/

open _root_.Erdos954

namespace ErdosSwarm.Erdos954

lemma rosenAux_succ (k i : ℕ) : rosenAux (k + 1) i =
    if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i :=
  rfl

/-- Later stages don't change the values already fixed. -/
lemma rosenAux_add (k j i : ℕ) (hi : i ≤ k + 1) : rosenAux (k + j) i = rosenAux k i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← add_assoc, rosenAux_succ, if_neg (by omega), ih]

lemma rosenAux_eq_rosen (k i : ℕ) (hi : i ≤ k + 1) : rosenAux k i = rosen i := by
  rcases Nat.lt_or_ge i (k + 1) with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
    rw [rosenAux_add i j i (by omega)]
    rfl
  · have : i = k + 1 := by omega
    subst this
    show rosenAux k (k + 1) = rosenAux (k + 1) (k + 1)
    rw [rosenAux_succ, if_neg (by omega)]

/-- `pairCount` only looks at the indices `≤ m`. -/
lemma pairCount_congr {a b : ℕ → ℕ} {m : ℕ} (h : ∀ i ≤ m, a i = b i) (n : ℕ) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  apply Finset.filter_congr
  intro p hp
  simp only [Finset.mem_product, Finset.mem_range] at hp
  rw [h p.1 (by omega), h p.2 (by omega)]

lemma pairCount_mono_m (a : ℕ → ℕ) {m m' : ℕ} (hm : m ≤ m') (n : ℕ) :
    pairCount a m n ≤ pairCount a m' n := by
  unfold pairCount
  apply Finset.card_le_card
  intro p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma pairCount_le (a : ℕ → ℕ) (m n : ℕ) : pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold pairCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- `rosen (m + 1)` is the least `n` with `pairCount rosen m n < n`, for `m ≥ 1`. -/
lemma rosen_succ (m : ℕ) (hm : 1 ≤ m) :
    rosen (m + 1) = sInf {n : ℕ | pairCount rosen m n < n} := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  show rosenAux (k + 2) (k + 2) = _
  rw [rosenAux_succ, if_neg (by omega), rosenAux_succ, if_pos rfl]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [pairCount_congr (b := rosen) (fun i hi => rosenAux_eq_rosen k i hi)]

lemma rosen_set_nonempty (m : ℕ) : {n : ℕ | pairCount rosen m n < n}.Nonempty :=
  ⟨(m + 1) * (m + 1) + 1, by
    show pairCount rosen m _ < _
    have := pairCount_le rosen m ((m + 1) * (m + 1) + 1)
    omega⟩

/-- Every `n` below `rosen (m + 1)` has at least `n` solutions among indices `≤ m`. -/
lemma le_pairCount_of_lt (m : ℕ) (hm : 1 ≤ m) {n : ℕ} (hn : n < rosen (m + 1)) :
    n ≤ pairCount rosen m n := by
  rw [rosen_succ m hm] at hn
  have := Nat.notMem_of_lt_sInf hn
  simp only [Set.mem_ofPred_eq, not_lt] at this
  exact this

lemma rosen_zero' : rosen 0 = 0 := by decide
lemma rosen_one' : rosen 1 = 1 := by decide
lemma rosen_two' : rosen 2 = 3 := by
  show sInf {n : ℕ | pairCount (rosenAux 0) 1 n < n} = 3
  exact IsLeast.csInf_eq (by decide)

/-- The new pair `(0, m)` gives one more solution at `n = rosen m`. -/
lemma pairCount_succ_le (m : ℕ) (hm : 1 ≤ m) :
    pairCount rosen (m - 1) (rosen m - 1) + 1 ≤ pairCount rosen m (rosen m) := by
  unfold pairCount
  have hsub : ((Finset.range (m - 1 + 1) ×ˢ Finset.range (m - 1 + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen m - 1) ⊆
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen m).erase (0, m) := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_erase, ne_eq]
    intro h
    refine ⟨?_, ⟨by omega, by omega⟩, h.2.1, h.2.2.1, by omega⟩
    rintro rfl
    omega
  have hmem : (0, m) ∈ ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen m) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, rosen_zero']
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem] at this
  have hpos : 0 < ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
      fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen m).card :=
    Finset.card_pos.mpr ⟨_, hmem⟩
  omega

/-- For `m ≥ 2`, `rosen m < rosen (m + 1)`. -/
lemma rosen_lt_succ (m : ℕ) (hm : 2 ≤ m) (hpos : 1 ≤ rosen m) : rosen m < rosen (m + 1) := by
  by_contra hcon
  push Not at hcon
  -- `rosen (m + 1) ≤ rosen m`, so `rosen (m + 1)` is a counterexample `n ≤ rosen m`.
  have hmem : pairCount rosen m (rosen (m + 1)) < rosen (m + 1) := by
    have := Nat.sInf_mem (rosen_set_nonempty m)
    rw [← rosen_succ m (by omega)] at this
    exact this
  have hall : ∀ n ≤ rosen m, n ≤ pairCount rosen m n := by
    intro n hn
    rcases Nat.lt_or_ge n (rosen m) with h | h
    · have h' : n < rosen (m - 1 + 1) := by rwa [Nat.sub_add_cancel (by omega)]
      exact (le_pairCount_of_lt (m - 1) (by omega) h').trans
        (pairCount_mono_m rosen (by omega) n)
    · have : n = rosen m := by omega
      subst this
      have h1 : rosen m - 1 < rosen (m - 1 + 1) := by
        rw [Nat.sub_add_cancel (by omega)]; omega
      have := le_pairCount_of_lt (m - 1) (by omega) h1
      have := pairCount_succ_le m (by omega)
      omega
  have := hall _ hcon
  omega

lemma succ_le_rosen (j : ℕ) (hj : 2 ≤ j) : j + 1 ≤ rosen j := by
  induction j, hj using Nat.le_induction with
  | base => rw [rosen_two']
  | succ j hj ih =>
    have := rosen_lt_succ j hj (by omega)
    omega

theorem lower : ∀ x : ℕ, x ≤ solutionCount x := by
  intro x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · exact Nat.zero_le _
  have : x < rosen (x + 1) := by have := succ_le_rosen (x + 1) (by omega); omega
  exact le_pairCount_of_lt x hx this

end ErdosSwarm.Erdos954
