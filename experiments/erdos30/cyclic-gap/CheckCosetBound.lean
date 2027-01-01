import ErdosSwarm

/-! Sharp coset discrepancy including the whole group and the index-three quotient. -/
open Finset ErdosSwarm.Erdos30 ErdosSwarm.Erdos530SidonTranslate

example {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (f : G →+ H) (hf : Function.Surjective f) (r : H)
    (S : Finset G) (hS : IsSidon (S : Set G)) (hD : missingDifferences S = ∅) :
    |((S.filter fun x => f x = r).card : ℝ) - S.card / (Fintype.card H : ℝ)| ≤
      (1 - 1 / (Fintype.card H : ℝ)) * Real.sqrt (S.card - 1) :=
  perfect_coset_bound f hf r S hS hD

variable {q m : ℕ} [NeZero m] (hm : m = q^2+q+1) (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (hk : S.card = q+1)
include hm hS hk

example {d : ℕ} (hd : d ∣ m) (a : ℕ) :
    |((S.filter fun x => x.val ≡ a [MOD d]).card : ℝ) - (q+1 : ℝ) / d| ≤
      (1 - 1 / (d : ℝ)) * Real.sqrt q :=
  perfect_residue_bound hm S hS hk hd a

example (a : ℕ) : ((S.filter fun x => x.val ≡ a [MOD 1]).card : ℝ) = q+1 := by
  have h := perfect_residue_bound hm S hS hk (one_dvd m) a
  rw [Nat.cast_one, div_one, div_one, sub_self, zero_mul, abs_nonpos_iff, sub_eq_zero] at h
  exact h

example (h : 3 ∣ m) :
    |((S.filter fun x => x.val ≡ 2 [MOD 3]).card : ℝ) - (q+1 : ℝ) / 3| ≤
      (2/3 : ℝ) * Real.sqrt q := by
  convert perfect_residue_bound hm S hS hk h 2 using 1 <;> norm_num

#print axioms ErdosSwarm.Erdos30.perfect_coset_bound
#print axioms ErdosSwarm.Erdos30.perfect_residue_bound
