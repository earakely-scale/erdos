import ErdosSwarm

/-! Root-import checks for the link recurrence of the sunflower threshold. -/

open ErdosSwarm.Erdos20
open Erdos20 (f)

/-- The recurrence in full, with only `1 ≤ n` and `2 ≤ k`. -/
example {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    f (n + 1) k - 1 ≤ (k - 1) * ((n + 1) * (f n k - 1) - n) :=
  pred_f_succ_le hn hk

/-- The finite counting step behind it. -/
example {α : Type} [DecidableEq α] {T : Finset (Finset α)} {n d M : ℕ}
    (hu : ∀ A ∈ T, A.card = n + 1) (hdeg : ∀ x, (T.filter (x ∈ ·)).card ≤ M)
    (hdisj : ∀ D ⊆ T, (D : Set (Finset α)).PairwiseDisjoint id → D.card ≤ d) :
    T.card ≤ d * ((n + 1) * M - n) :=
  card_le_of_degree_disjoint hu hdeg hdisj

/-- `f 3 3 ≤ 33` from the accepted `f 2 3 = 7`. -/
example : f 3 3 ≤ 33 := by
  have h : f 3 3 - 1 ≤ (3 - 1) * ((2 + 1) * (f 2 3 - 1) - 2) :=
    pred_f_succ_le (n := 2) (k := 3) (by decide) (by decide)
  rw [f_two_three] at h
  omega

/-- `f 4 3 ≤ 251` by applying the recurrence once more. -/
example : f 4 3 ≤ 251 := by
  have h : f 4 3 - 1 ≤ (3 - 1) * ((3 + 1) * (f 3 3 - 1) - 3) :=
    pred_f_succ_le (n := 3) (k := 3) (by decide) (by decide)
  have h3 : f 3 3 ≤ 33 := f_three_three_le
  omega

example : f 3 3 ≤ 33 := f_three_three_le
example : f 4 3 ≤ 251 := f_four_three_le

#print axioms pred_f_succ_le
#print axioms card_le_of_degree_disjoint
#print axioms f_three_three_le
#print axioms f_four_three_le
