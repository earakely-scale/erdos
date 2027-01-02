import ErdosSwarm.Erdos20

/-!
# Controlled products of local matrices

We use coefficients in site-dependent finite bases. A restriction applies one
matrix at each site. Keeping a label at each site allows it to select its own
matrix independently in each column. This is the multilinear step in
[OpenAI, *An exponential bound for sunflowers*, §2.3, Proposition 2.1](https://github.com/openai/math/tree/main/preprints/An-exponential-bound-for-sunflowers-November-24-2026).
-/

namespace ErdosSwarm.Erdos20.Local

open Finset
open scoped Classical

variable {K S L : Type} {D E : S → Type} {n : ℕ}

abbrev Tensor (K : Type) (D : S → Type) := ((s : S) → D s) → K

variable [CommSemiring K]

/-- Product of tensors, grouping factors belonging to the same site. -/
def pair (A : Tensor K D) (B : Tensor K E) : Tensor K (fun s => D s × E s) :=
  fun x => A (fun s => (x s).1) * B (fun s => (x s).2)

/-- Tensor product of n copies, also grouped by site. -/
def copies (n : ℕ) (R : Tensor K D) : Tensor K (fun s => Fin n → D s) :=
  fun x => ∏ j, R (fun s => x s j)

/-- A label selects the local matrix in each column and is retained at output. -/
noncomputable def control (M : ∀ s, L → Fin n → E s → D s → K) (s : S)
    (y : L × (Fin n → E s)) (x : L × (Fin n → D s)) : K :=
  if x.1 = y.1 then ∏ j, M s y.1 j (y.2 j) (x.2 j) else 0

variable [Fintype S] [∀ s, Fintype (D s)]

/-- Contract all input indices. Rows of each matrix index the output basis. -/
noncomputable def act (M : ∀ s, E s → D s → K) (R : Tensor K D) : Tensor K E :=
  fun y => ∑ x, R x * ∏ s, M s (y s) (x s)

def Restricts (R : Tensor K D) (Q : Tensor K E) : Prop :=
  ∃ M : ∀ s, E s → D s → K, act M R = Q

private def unbundle (L : Type) (n : ℕ) (D : S → Type) :
    ((s : S) → L × (Fin n → D s)) ≃ (S → L) × (Fin n → (s : S) → D s) where
  toFun x := (fun s => (x s).1, fun j s => (x s).2 j)
  invFun p s := (p.1 s, fun j => p.2 j s)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Only the input labels equal to the output labels survive. Once fixed, the
sum over all input arrays factors into independent sums over the columns. -/
theorem act_control [Fintype L] (A : (S → L) → K) (R : Tensor K D)
    (M : ∀ s, L → Fin n → E s → D s → K) (y : ∀ s, L × (Fin n → E s)) :
    act (control M) (pair A (copies n R)) y =
      A (fun s => (y s).1) * ∏ j, act (fun s => M s (y s).1 j) R (fun s => (y s).2 j) := by
  unfold act
  rw [← Equiv.sum_comp (unbundle L n D).symm, Fintype.sum_prod_type]
  change (∑ l : S → L, ∑ x : Fin n → (s : S) → D s,
    (A l * ∏ j, R (x j)) * ∏ s, control M s (y s) (l s, fun j => x j s)) = _
  rw [sum_eq_single_of_mem (fun s => (y s).1) (mem_univ _)]
  · rw [Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [control, if_true, prod_mul_distrib, mul_assoc]
    rw [prod_comm (s := univ) (t := univ) (f := fun s j => M s (y s).1 j ((y s).2 j) (x j s))]
  · intro l _ h
    obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    refine sum_eq_zero fun x _ => mul_eq_zero_of_right _ ?_
    exact prod_eq_zero (mem_univ s) (by simp [control, hs])

end ErdosSwarm.Erdos20.Local
