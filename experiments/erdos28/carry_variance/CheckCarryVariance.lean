import ErdosSwarm

/-! Check the carry variance identity, its uniform bound, and alphabets attaining zero or equality. -/

open ErdosSwarm.Erdos28Windows Finset

example (q : ℕ) (D : Finset ℕ) (θ c : ℝ) :
    ∑ r ∈ range q, (digitResidueMixture q D θ r - c) ^ 2 =
      (∑ r ∈ range q, (digitResidueMixture q D (1 / 2) r - c) ^ 2) +
      (θ - 1 / 2) ^ 2 * ∑ r ∈ range q,
        (((digitResiduePairs q D r).card : ℝ) - (digitResiduePairs q D ((r + q - 1) % q)).card) ^ 2 :=
  digitResidueMixture_variance_eq q D θ c

example {q : ℕ} {D : Finset ℕ} (hq : 2 ≤ q) (hD : D ⊆ range q)
    (h0 : 0 ∈ D) (h1 : 1 ∈ D) (hproper : D ≠ range q) (θ c : ℝ) :
    ((q : ℝ) - 1) / (4 * q) ≤ ∑ r ∈ range q, (digitResidueMixture q D θ r - c) ^ 2 :=
  digitResidueMixture_variance_lower hq hD h0 h1 hproper θ c

-- In radix five, the two carry states give cyclic shifts of the counts 1, 3, 1, 2, 2.
example (θ : ℝ) : ∑ r ∈ range 5, (digitResidueMixture 5 {0, 1, 3} θ r - 9 / 5) ^ 2 =
    3 / 10 + 10 * (θ - 1 / 2) ^ 2 := by
  let P (r : ℕ) := (digitResiduePairs 5 {0, 1, 3} r).card
  have h : P 0 = 1 ∧ P 1 = 3 ∧ P 2 = 1 ∧ P 3 = 2 ∧ P 4 = 2 := by decide
  change ∑ r ∈ range 5, (θ * P r + (1 - θ) * P ((r + 5 - 1) % 5) - 9 / 5) ^ 2 = _
  norm_num [sum_range_succ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  ring

example (θ c : ℝ) : 1 / 5 ≤ ∑ r ∈ range 5, (digitResidueMixture 5 {0, 1, 3} θ r - c) ^ 2 := by
  convert digitResidueMixture_variance_lower (q := 5) (D := {0, 1, 3})
    (by decide) (by decide) (by decide) (by decide) (by decide) θ c using 1
  norm_num

-- In the full alphabet every first digit determines exactly one second digit.
private theorem full_count {q r : ℕ} (hr : r < q) :
    (digitResiduePairs q (range q) r).card = q := by
  let : NeZero q := ⟨by omega⟩
  have residue (a b : ℕ) : (a + b) % q = r ↔ (a : ZMod q) + b = (r : ZMod q) := by
    rw [← (ZMod.val_injective q).eq_iff, ← Nat.cast_add, ZMod.val_natCast,
      ZMod.val_natCast_of_lt hr]
  calc
    _ = (range q).card := by
      apply card_nbij' Prod.fst (fun a : ℕ => (a, ((r : ZMod q) - a).val))
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro a ha
        refine mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_range.mpr (ZMod.val_lt _)⟩, ?_⟩
        apply (residue _ _).mpr
        rw [ZMod.natCast_zmod_val]
        abel
      · intro p hp
        have hsum := (residue p.1 p.2).mp (mem_filter.mp hp).2
        have hb := mem_range.mp (mem_product.mp (mem_filter.mp hp).1).2
        apply Prod.ext
        · rfl
        · change ((r : ZMod q) - p.1).val = p.2
          rw [← hsum, add_sub_cancel_left, ZMod.val_natCast_of_lt hb]
      · intro _ _
        rfl
    _ = q := card_range q

example (q : ℕ) (θ : ℝ) : ∑ r ∈ range q, (digitResidueMixture q (range q) θ r - q) ^ 2 = 0 := by
  apply sum_eq_zero
  intro r hr
  have hr' := mem_range.mp hr
  rw [digitResidueMixture, full_count hr', full_count (Nat.mod_lt _ ((Nat.zero_le r).trans_lt hr'))]
  ring

-- The even digits in radix four give a constant half mixture at center one.
example : ∑ r ∈ range 4, (digitResidueMixture 4 {0, 2} (1 / 2) r - 1) ^ 2 = 0 := by
  let P (r : ℕ) := (digitResiduePairs 4 {0, 2} r).card
  have h : P 0 = 2 ∧ P 1 = 0 ∧ P 2 = 2 ∧ P 3 = 0 := by decide
  change ∑ r ∈ range 4, (1 / 2 * P r + (1 - 1 / 2) * P ((r + 4 - 1) % 4) - (1 : ℝ)) ^ 2 = 0
  norm_num [sum_range_succ, h.1, h.2.1, h.2.2.1, h.2.2.2]

-- The proper covering alphabet {0,1} in radix three attains the lower bound.
example : ∑ r ∈ range 3, (digitResidueMixture 3 {0, 1} (1 / 2) r - 4 / 3) ^ 2 = 1 / 6 := by
  let P (r : ℕ) := (digitResiduePairs 3 {0, 1} r).card
  have h : P 0 = 1 ∧ P 1 = 2 ∧ P 2 = 1 := by decide
  change ∑ r ∈ range 3, (1 / 2 * P r + (1 - 1 / 2) * P ((r + 3 - 1) % 3) - (4 / 3 : ℝ)) ^ 2 = _
  norm_num [sum_range_succ, h.1, h.2.1, h.2.2]

/-- info: 'ErdosSwarm.Erdos28Windows.digitResidueMixture_variance_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitResidueMixture_variance_eq

/-- info: 'ErdosSwarm.Erdos28Windows.digitResidueMixture_variance_lower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms digitResidueMixture_variance_lower
