import ErdosSwarm

/-! Root-import checks for the endpoint transfer in equation (5). -/

open Finset
open ErdosSwarm.Erdos530Gap (host)
open ErdosSwarm.Erdos530Gap94
open ErdosSwarm.Erdos530Gap103 (iso)
open ErdosSwarm.Erdos530Gap96 (tent)

example : TransferBudget := transfer_budget

example {M : ℕ} {R : ℝ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hM : 0 < M) (hR : 0 < R) (hS : S ⊆ host M) (hB : B ⊆ host M)
    (hdisj : Disjoint B S) (hm : Matched S B A g) :
    totalScore M R S B g ≤ R + (R / m M) ^ 2 * W 0 *
      (2 * (((B ×ˢ S) \ A).card : ℝ) + 2 * excessBound M S + S.card) :=
  transfer_budget hM hR hS hB hdisj hm

-- The incidences (1,2) and (6,5) have distance one. Translation by 4
-- takes 2 to 6, and translation by -4 takes 5 to 1.
private def shift (x : ℕ) : Bool × ℤ := (false, if x = 1 then 4 else -4)

private theorem matched_pair : Matched {2, 5} {1, 6} {(1, 2), (6, 5)} shift := by
  refine ⟨by decide, ?_, ?_⟩
  · intro p hp a ha b hb
    simp only [mem_insert, mem_singleton] at hp ha hb
    rcases hp with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  · intro p hp r hr hne _
    simp only [mem_insert, mem_singleton] at hp hr
    rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> first | exact (hne rfl).elim | decide

example {R : ℝ} (hR : 0 < R) :
    totalScore 20 R {2, 5} {1, 6} shift ≤ R + (R / m 20) ^ 2 * W 0 *
      (4 + 2 * excessBound 20 {2, 5} + 2) := by
  have h := transfer_budget (M := 20) (by decide) hR (by decide) (by decide) (by decide) matched_pair
  have hn : ((({1, 6} : Finset ℕ) ×ˢ {2, 5}) \ {(1, 2), (6, 5)}).card = 2 := by decide
  have hs : ({2, 5} : Finset ℕ).card = 2 := by decide
  rw [hn, hs] at h
  norm_num at h ⊢
  exact h

-- With R = 1 the transfer to the first incidence is strictly positive.
-- The two scores still sum to exactly two copies of W at distance 1/20.
example :
    let y := point 20 1
    let first := score 1 (y 1) (y 2) (y (iso (shift 1) 2))
    let second := score 1 (y 6) (y 5) (y (iso (shift 6) 5))
    W (1 / 20) < first ∧ first + second = 2 * W (1 / 20) := by
  norm_num [point, score, W, V, tent, endpoint, shift, iso, abs_of_nonneg, abs_of_nonpos,
    min_def, max_def]

#print axioms ErdosSwarm.Erdos530Gap94.transfer_budget
