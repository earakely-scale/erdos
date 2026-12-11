import ErdosSwarm

/-!
# Checks for E1′ `transfer_budget` of the 93/100 plan (Erdős #530)

`transfer_budget` is restated token for token from `Plan.lean` and closed by the library theorem
in `TransferBudget.lean`. Its use in `finite_width` is replayed, `TransferBudget` is applied in
written-out form, and the main steps are restated: the tent mixture `W_eq_tents`, the rectangle
sum `W_sum_le`, the phase average `integral_kernel`, the one-incidence bound `localWeight_le`,
the paired phases `pair_local`, the orientation lemma `partner_neg`, the per-distance bound
`fiber_score_le` and the seed bound `seed_budget`.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93

namespace CheckTransferBudget

theorem transfer_budget : TransferBudget := ErdosSwarm.Erdos530Gap93.transfer_budget

end CheckTransferBudget

/-- The plan's use: `finite_width` with E1′ plugged in. -/
example (hr : FinalRules) (hp : IncidencePacking) (hc : ContinuousLower) : FiniteWidth :=
  width_of_bounds hr hp group_window group_exclusion transfer_budget hc width_row

open ErdosSwarm.Erdos530Gap94 (point Matched) in
/-- `TransferBudget` written out at `n = 288`, i.e. `R = 6/5`. -/
example {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ} (hM : 0 < M)
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hdisj : Disjoint B S) (hm : Matched S B A g) :
    budgetLHS M ((288 : ℕ) / 240) S B g ≤
      ((288 : ℕ) : ℝ) / 240 + W 0 * (((288 : ℕ) : ℝ) / 240) ^ 2 *
        (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / M :=
  transfer_budget hM le_rfl (by norm_num) hS hB hdisj hm

/-- E1a. `W` is a mixture of six Gap96 tents. -/
example (z : ℝ) :
    W z = 287 / 1024 * Erdos530Gap96.tent (1 / 240) z +
      54 / 1024 * Erdos530Gap96.tent (42 / 240) z + 99 / 1024 * Erdos530Gap96.tent (108 / 240) z +
      89 / 1024 * Erdos530Gap96.tent (132 / 240) z +
      332 / 1024 * Erdos530Gap96.tent (156 / 240) z +
      163 / 1024 * Erdos530Gap96.tent (192 / 240) z :=
  TransferBudgetProof.W_eq_tents z

/-- E1a. Even, nonnegative, peaked at `0`. -/
example (z : ℝ) : W (-z) = W z ∧ 0 ≤ W z ∧ W z ≤ W 0 :=
  ⟨TransferBudgetProof.W_even z, TransferBudgetProof.W_nonneg z, TransferBudgetProof.W_le_peak z⟩

/-- E1a. The right-rectangle sum. -/
example {ε : ℝ} (hε : 0 < ε) (M : ℕ) : ∑ d ∈ Finset.Icc 1 M, W (ε * d) ≤ 1 / (2 * ε) :=
  TransferBudgetProof.W_sum_le hε M

/-- E1a. The phase average of the doubled rounded kernel. -/
example (y z : ℝ) :
    ∫ v in (0 : ℝ)..1, 480 * K (node v z - node v y).natAbs = 2 * W (z - y) :=
  (TransferBudgetProof.integral_kernel y z).2

/-- E1b. One incidence costs at most `2 W`. -/
example (R : ℝ) (neg : Bool) (c y z : ℝ) : localWeight R neg c y z ≤ 2 * W (z - y) :=
  TransferBudgetProof.localWeight_le R neg c y z

open ErdosSwarm.Erdos530Gap103 (isoR) in
/-- E1c. A matched pair at a grid radius costs at most `2 W` together. -/
example {n : ℕ} {neg : Bool} {c c' y z ys zs : ℝ}
    (hys : isoR neg c z = ys) (hzs : isoR neg c y = zs) (hinv : isoR neg c' zs = y)
    (hy : y ∈ Set.Icc 0 ((n : ℝ) / 240)) (hys' : ys ∈ Set.Icc 0 ((n : ℝ) / 240)) :
    localWeight ((n : ℝ) / 240) neg c y z + localWeight ((n : ℝ) / 240) neg c' ys zs ≤
      2 * W (z - y) :=
  TransferBudgetProof.pair_local hys hzs hinv hy hys'

open ErdosSwarm.Erdos530Gap103 (iso) in
/-- E1c. Matched partners use maps of the same orientation. -/
example {p q : ℕ × ℕ} {t t' : Bool × ℤ} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2)
    (h1 : (q.1 : ℤ) = iso t p.2) (h2 : (q.2 : ℤ) = iso t p.1)
    (h3 : (p.1 : ℤ) = iso t' q.2) (h4 : (p.2 : ℤ) = iso t' q.1) : t'.1 = t.1 :=
  TransferBudgetProof.partner_neg hp hq h1 h2 h3 h4

open ErdosSwarm.Erdos530Gap94 (Matched) in
/-- E1c–E1d. Each matched distance costs at most twice its kernel weight. -/
example {M n : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hB : B ⊆ host M) (hdisj : Disjoint B S) (hm : Matched S B A g) (d : ℕ) :
    ∑ p ∈ A.filter (fun p => TransferBudgetProof.gap p = d), TransferBudgetProof.incScore M ((n : ℝ) / 240) g p ≤
      2 * W ((n : ℝ) / 240 / M * d) :=
  TransferBudgetProof.fiber_score_le hB hdisj hm d

/-- E1d. The seed and the matched distances against one rectangle sum. -/
example {M : ℕ} {S D : Finset ℕ} (hS : S ⊆ host M) (hD : D ⊆ Finset.Icc 1 M)
    (havoid : ∀ a ∈ S, ∀ b ∈ S, Nat.dist a b ∉ D)
    (φ : ℕ → ℝ) (hpos : ∀ d, 0 ≤ φ d) (hpeak : ∀ d, φ d ≤ φ 0) :
    (∑ a ∈ S, ∑ b ∈ S, φ (Nat.dist a b)) + 2 * ∑ d ∈ D, φ d ≤
      2 * ∑ d ∈ Finset.Icc 1 M, φ d + φ 0 * (2 * excess M S + S.card) :=
  TransferBudgetProof.seed_budget hS hD havoid φ hpos hpeak

/-- info: 'ErdosSwarm.Erdos530Gap93.transfer_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos530Gap93.transfer_budget

/-- info: 'CheckTransferBudget.transfer_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CheckTransferBudget.transfer_budget

/-- info: 'ErdosSwarm.Erdos530Gap93.TransferBudgetProof.pair_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TransferBudgetProof.pair_local
