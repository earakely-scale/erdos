import ErdosSwarm

/-! # Root-import checks for weighted sums, sextuple counts and reflections -/

namespace CheckWeightedPairs

open Finset ErdosSwarm.Erdos530WeightedPairs ErdosSwarm.Erdos530SymbolSpace

noncomputable section

example {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (C : Finset ℝ)
    (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f) (F G : ℝ → ℝ) :
    |∑ p : C × C, F (gap p) * G (total p)| ≤ Real.sqrt C.card *
      Real.sqrt (∑ d ∈ (univ : Finset (C × C)).image gap, F d ^ 2) *
      Real.sqrt (∑ s ∈ (univ : Finset (C × C)).image total, G s ^ 2) := by
  have h := Real.sqrt_le_sqrt (weighted_pairs_sq_le f hf hi F G)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _)), Real.sqrt_mul (Nat.cast_nonneg _)] at h

private theorem sum_pairs (A : Finset ℝ) (g : ℝ → ℝ → ℕ) :
    (∑ p : A × A, g p.1 p.2) = ∑ a ∈ A, ∑ b ∈ A, g a b := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a : A, ∑ b ∈ A, g a b := sum_congr rfl fun a _ => sum_coe_sort A (g a)
    _ = _ := sum_coe_sort A (fun a => ∑ b ∈ A, g a b)

private theorem count_by_values (A : Finset ℝ) (op : ℝ → ℝ → ℝ) (t : ℝ) :
    reps A (fun p => op p.1.1 p.2.1) t =
      ∑ a ∈ A, ∑ b ∈ A, if op a b = t then 1 else 0 := by
  rw [reps, Finset.card_filter]
  exact sum_pairs A (fun a b => if op a b = t then 1 else 0)

private theorem sextuples_as_sum (A : Finset ℝ) :
    (sextuples A).card = ∑ a ∈ A, ∑ b ∈ A,
      (∑ c ∈ A, ∑ d ∈ A, if c - d = a - b then 1 else 0) *
        (∑ e ∈ A, ∑ z ∈ A, if e + z = a + b then 1 else 0) := by
  let n (op : ℝ → ℝ → ℝ) (t : ℝ) := ∑ a ∈ A, ∑ b ∈ A, if op a b = t then 1 else 0
  change _ = ∑ a ∈ A, ∑ b ∈ A, n (· - ·) (a-b) * n (· + ·) (a+b)
  rw [card_sextuples_eq, ← sum_pairs A (fun a b => n (· - ·) (a-b) * n (· + ·) (a+b))]
  apply sum_congr rfl
  intro p _
  exact congrArg₂ Nat.mul (count_by_values A (· - ·) (gap p)) (count_by_values A (· + ·) (total p))

example : (sextuples (∅ : Finset ℝ)).card = 0 := by simp [sextuples_as_sum]

-- One strict example for each inequality in (6), and the two-digit cube attaining both.
set_option maxHeartbeats 2000000 in
example : (sextuples {0, 1, 3}).card = 21 ∧ (sextuples {0, 1, 4, 10}).card = 40 ∧
    (sextuples {0, 1, 3, 4}).card = 64 := by
  norm_num [sextuples_as_sum, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton]

example {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {A C : Finset ℝ}
    (hCA : C ⊆ A) (D : Finset ℝ) (u : ℝ) (f : C → V)
    (hf : PreservesSums C f) (hi : Function.Injective f) :
    (C.card * (reflectedSection A C u).card - 2 * (missedGaps A D).card) ^ 2 ≤
        C.card * D.card ^ 2 ∧
    ((reflectedSection A C u).card ^ 2 - 2 * (missedGaps A D).card) ^ 2 ≤
        (reflectedSection A C u).card * D.card ^ 2 :=
  ⟨reflection_bound hCA D u f hf hi, intersection_bound hCA D u f hf hi⟩

-- The section can use labels computed on the intermediate restriction B.
example {A B C : Finset ℝ} (hCB : C ⊆ B) (hBA : B ⊆ A)
    (hinj : Function.Injective fun c : C => symbol (ZMod 2) B ⟨c.1, hCB c.2⟩)
    (m : ℕ) (D : Finset ℝ) (u : ℝ) :
    m * (univ.filter (fun p : C × C =>
      m ≤ reps A gap (gap p) * reps A total (total p))).card ^ 2 ≤ C.card * A.card ^ 4 ∧
    (C.card * (reflectedSection A C u).card - 2 * (missedGaps A D).card) ^ 2 ≤
      C.card * D.card ^ 2 := by
  let i (c : C) : B := ⟨c.1, hCB c.2⟩
  let f (c : C) := symbol (ZMod 2) B (i c)
  have hf : PreservesSums C f := fun a b c d h =>
    symbol_preservesSums (ZMod 2) B (i a) (i b) (i c) (i d) h
  exact ⟨product_tail_le f hf hinj A m, reflection_bound (hCB.trans hBA) D u f hf hinj⟩

#print axioms card_sameSumAtGap_le
#print axioms card_sextuples_eq
#print axioms card_sextuples_le_labelEnergy
#print axioms labelEnergy_le_cube
#print axioms card_sextuples_le
#print axioms weighted_pairs_sq_le
#print axioms sum_ambient_sqrt_sq_le
#print axioms product_tail_le
#print axioms reflection_bound
#print axioms intersection_bound

end

end CheckWeightedPairs
