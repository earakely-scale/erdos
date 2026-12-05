import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Erdős problem 530: one integer label vector from a separating family

Second paragraph of "An integer model for arbitrary row labels" in
`experiments/erdos530/lower-middle-energy/NOTES.md`, §2.  There the real row labels
`x_1, …, x_k` satisfy the integer relations `x_i + x_j = x_s + x_t`, the integer vectors
`v_b` (obtained by Cramer's rule) span the kernel of those relations, and "at every pair of
indices some basis vector distinguishes them".  The note then forms an integer combination
`y = Σ_b c_b v_b` with coefficients in `{0, …, C(k,2)}` that distinguishes every pair, of
coordinate size at most `(number of vectors) · C(k,2) · max |v_b i|`.

Lean-checked here, for any finite family of integer vectors (no hypothesis that they come from
Cramer's rule or span anything):

* `exists_coeff_separating`: one step — for `y v : ι → ℤ` some `c ≤ C(k,2)` keeps every pair
  that `y` or `v` distinguishes distinguished by `y + c v`.
* `exists_separating_combination`: coefficients `c b ≤ C(k,2)` such that `Σ_b c_b v_b`
  distinguishes every pair distinguished by some `v_b`, `b ∈ s`.
* `exists_int_labels_of_family`: the resulting labels, with the size bound
  `|y i| ≤ |s| · C(k,2) · M` and every relation `v_b i + v_b j = v_b k + v_b l` (all `b ∈ s`)
  inherited by `y`.
* `exists_int_model_of_family_abs`, `exists_int_model_of_family`: the same for labels
  `x : ι → R` in any type with an addition (the reals in the note): if the family separates the
  pairs that `x` separates and each `v_b` preserves the equal pair sums of `x`, then so does one
  integer vector `y`, with `|y i| ≤ |s| C(k,2) M`, hence of diameter at most `2 |s| C(k,2) M`.

Not here: that such a family exists for real labels (the note's first paragraph, Cramer's rule
and Hadamard's inequality); that is still a paper proof.

The proof is deterministic: where the note takes random coefficients and a union bound, the
coefficients are chosen here one vector at a time (each of the `C(k,2)` pairs excludes at most
one of the `C(k,2) + 1` values of the new coefficient).

Status.  Only this combination step is Lean-checked.  The existence of the family for real
labels with `M ≤ 4^k` (Cramer's rule and Hadamard's inequality, first paragraph of the note's
argument) remains a paper proof, and so does the integer model for real labels as a whole.
-/

namespace ErdosSwarm.Erdos530IntegerModel

open Finset

/-- **One coefficient.**  For integer vectors `y v : ι → ℤ` on `k = Fintype.card ι` indices
there is a coefficient `0 ≤ c ≤ C(k,2)` such that `y + c v` distinguishes every pair of indices
distinguished by `y` or by `v`.

Proof: if every `c` in `{0, …, C(k,2)}` failed at some pair `{i, j}`, two different `c, c'`
would fail at the same pair; subtracting, `(c - c') (v i - v j) = 0`, so `v i = v j` and then
`y i = y j`. -/
theorem exists_coeff_separating {ι : Type*} [Fintype ι] (y v : ι → ℤ) :
    ∃ c : ℕ, c ≤ (Fintype.card ι).choose 2 ∧
      ∀ i j, (y i ≠ y j ∨ v i ≠ v j) → y i + c * v i ≠ y j + c * v j := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, Nat.zero_le _, fun i => isEmptyElim i⟩
  by_contra hcon
  push Not at hcon
  choose! I J hIJ using hcon
  have hne : ∀ c, c ≤ (Fintype.card ι).choose 2 → I c ≠ J c := by
    intro c hc h
    have h1 := (hIJ c hc).1
    rw [h] at h1
    simp at h1
  obtain ⟨c, hc, c', hc', hcc, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range ((Fintype.card ι).choose 2 + 1))
    (t := (Finset.univ : Finset ι).powersetCard 2)
    (f := fun c => ({I c, J c} : Finset ι))
    (by rw [Finset.card_powersetCard, Finset.card_range, Finset.card_univ]; exact Nat.lt_succ_self _)
    (by
      intro c hc
      have hc' : c ≤ (Fintype.card ι).choose 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (hne c hc')⟩))
  have hc := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hc' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc')
  have hf' : ({I c, J c} : Finset ι) = {I c', J c'} := hf
  have key : ∀ a b : ι, (y a ≠ y b ∨ v a ≠ v b) → y a + c * v a = y b + c * v b →
      y a + c' * v a = y b + c' * v b → False := by
    intro a b hab e1 e2
    have e3 : ((c : ℤ) - c') * (v a - v b) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp e3 with h | h
    · exact hcc (by exact_mod_cast sub_eq_zero.mp h)
    · have hv : v a = v b := sub_eq_zero.mp h
      rw [hv] at e1
      have hy : y a = y b := by linarith
      rcases hab with h' | h'
      · exact h' hy
      · exact h' hv
  have h1 : I c ∈ ({I c', J c'} : Finset ι) := by rw [← hf']; simp
  have h2 : J c ∈ ({I c', J c'} : Finset ι) := by rw [← hf']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  obtain ⟨hab, e1⟩ := hIJ c hc
  obtain ⟨-, e2⟩ := hIJ c' hc'
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hne c hc (h1.trans h2.symm)
  · rw [← h1, ← h2] at e2
    exact key _ _ hab e1 e2
  · rw [← h1, ← h2] at e2
    exact key _ _ hab e1 e2.symm
  · exact hne c hc (h1.trans h2.symm)

/-- **A separating combination.**  For a finite family `v b : ι → ℤ`, `b ∈ s`, of integer
vectors on `k = Fintype.card ι` indices there are coefficients `0 ≤ c b ≤ C(k,2)` such that
`Σ_{b ∈ s} c b • v b` distinguishes every pair of indices distinguished by some `v b`, `b ∈ s`.
(Induction on `s` with `exists_coeff_separating`.) -/
theorem exists_separating_combination {ι β : Type*} [Fintype ι] (s : Finset β)
    (v : β → ι → ℤ) :
    ∃ c : β → ℕ, (∀ b, c b ≤ (Fintype.card ι).choose 2) ∧
      ∀ i j, (∃ b ∈ s, v b i ≠ v b j) →
        ∑ b ∈ s, (c b : ℤ) * v b i ≠ ∑ b ∈ s, (c b : ℤ) * v b j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, hsep⟩ := ih
    obtain ⟨c₀, hc₀, h₀⟩ := exists_coeff_separating
      (fun i => ∑ b ∈ s, (c b : ℤ) * v b i) (v a)
    refine ⟨Function.update c a c₀, ?_, ?_⟩
    · intro b
      by_cases hb : b = a
      · rw [hb, Function.update_self]
        exact hc₀
      · rw [Function.update_of_ne hb]
        exact hc b
    · intro i j hij
      have hsum : ∀ l, ∑ b ∈ insert a s, (Function.update c a c₀ b : ℤ) * v b l
          = ∑ b ∈ s, (c b : ℤ) * v b l + c₀ * v a l := by
        intro l
        rw [Finset.sum_insert ha, Function.update_self, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hb ha)]
      rw [hsum, hsum]
      apply h₀
      obtain ⟨b, hb, hbv⟩ := hij
      rcases Finset.mem_insert.mp hb with hba | hb'
      · rw [hba] at hbv
        exact Or.inr hbv
      · exact Or.inl (hsep i j ⟨b, hb', hbv⟩)

/-- **Integer labels from a family.**  For a finite family `v b : ι → ℤ`, `b ∈ s`, with
entries of absolute value at most `M`, there is one integer vector `y` that distinguishes every
pair distinguished by some `v b`, has `|y i| ≤ |s| · C(k,2) · M` (`k = Fintype.card ι`), and
satisfies every relation `y i + y j = y k + y l` satisfied by all the `v b`. -/
theorem exists_int_labels_of_family {ι β : Type*} [Fintype ι] (s : Finset β) (v : β → ι → ℤ)
    (M : ℕ) (hM : ∀ b ∈ s, ∀ i, |v b i| ≤ M) :
    ∃ y : ι → ℤ,
      (∀ i j, (∃ b ∈ s, v b i ≠ v b j) → y i ≠ y j) ∧
      (∀ i, |y i| ≤ s.card * (Fintype.card ι).choose 2 * M) ∧
      (∀ i j k l, (∀ b ∈ s, v b i + v b j = v b k + v b l) → y i + y j = y k + y l) := by
  obtain ⟨c, hc, hsep⟩ := exists_separating_combination s v
  refine ⟨fun i => ∑ b ∈ s, (c b : ℤ) * v b i, hsep, ?_, ?_⟩
  · intro i
    calc |∑ b ∈ s, (c b : ℤ) * v b i| ≤ ∑ b ∈ s, |(c b : ℤ) * v b i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ s, (((Fintype.card ι).choose 2 : ℕ) : ℤ) * M := by
          refine Finset.sum_le_sum fun b hb => ?_
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (by exact_mod_cast hc b) (hM b hb i) (abs_nonneg _)
            (Int.natCast_nonneg _)
      _ = s.card * (Fintype.card ι).choose 2 * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  · intro i j k l h
    show ∑ b ∈ s, (c b : ℤ) * v b i + ∑ b ∈ s, (c b : ℤ) * v b j
      = ∑ b ∈ s, (c b : ℤ) * v b k + ∑ b ∈ s, (c b : ℤ) * v b l
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← mul_add, ← mul_add, h b hb]

/-- **An integer model from a separating family, with bounded entries.**  Let `x : ι → R` be
labels in a type with an addition (the real row labels of the note) and `v b : ι → ℤ`, `b ∈ s`,
integer vectors with entries of absolute value at most `M` such that every pair separated by `x`
is separated by some `v b`, and every `v b` preserves the equal pair sums of `x`.  Then one
integer vector `y` separates every pair that `x` separates, preserves the equal pair sums of
`x`, and has `|y i| ≤ |s| C(k,2) M` for all `i` (`k = Fintype.card ι`). -/
theorem exists_int_model_of_family_abs {ι β R : Type*} [Fintype ι] [Add R] (x : ι → R)
    (s : Finset β) (v : β → ι → ℤ) (M : ℕ) (hM : ∀ b ∈ s, ∀ i, |v b i| ≤ M)
    (hsep : ∀ i j, x i ≠ x j → ∃ b ∈ s, v b i ≠ v b j)
    (hrel : ∀ b ∈ s, ∀ i j k l, x i + x j = x k + x l → v b i + v b j = v b k + v b l) :
    ∃ y : ι → ℤ,
      (∀ i j, x i ≠ x j → y i ≠ y j) ∧
      (∀ i j k l, x i + x j = x k + x l → y i + y j = y k + y l) ∧
      (∀ i, |y i| ≤ ((s.card * (Fintype.card ι).choose 2 * M : ℕ) : ℤ)) := by
  obtain ⟨y, hy, hbound, hsum⟩ := exists_int_labels_of_family s v M hM
  refine ⟨y, fun i j hij => hy i j (hsep i j hij),
    fun i j k l h => hsum i j k l fun b hb => hrel b hb i j k l h, fun i => ?_⟩
  have h := hbound i
  push_cast
  exact h

/-- **An integer model from a separating family.**  In the setting of
`exists_int_model_of_family_abs`, one integer vector `y` separates every pair that `x`
separates, preserves the equal pair sums of `x`, and has `y j - y i ≤ 2 |s| C(k,2) M` for all
`i, j` (`k = Fintype.card ι`).  For `s = ∅` the hypothesis `hsep` says that `x` is constant, and
the bound is `0`: the vector `y` is constant. -/
theorem exists_int_model_of_family {ι β R : Type*} [Fintype ι] [Add R] (x : ι → R)
    (s : Finset β) (v : β → ι → ℤ) (M : ℕ) (hM : ∀ b ∈ s, ∀ i, |v b i| ≤ M)
    (hsep : ∀ i j, x i ≠ x j → ∃ b ∈ s, v b i ≠ v b j)
    (hrel : ∀ b ∈ s, ∀ i j k l, x i + x j = x k + x l → v b i + v b j = v b k + v b l) :
    ∃ y : ι → ℤ,
      (∀ i j, x i ≠ x j → y i ≠ y j) ∧
      (∀ i j k l, x i + x j = x k + x l → y i + y j = y k + y l) ∧
      (∀ i j, y j - y i ≤ ((2 * s.card * (Fintype.card ι).choose 2 * M : ℕ) : ℤ)) := by
  obtain ⟨y, hy, hsum, hbound⟩ := exists_int_model_of_family_abs x s v M hM hsep hrel
  refine ⟨y, hy, hsum, fun i j => ?_⟩
  have hi := abs_le.mp (hbound i)
  have hj := abs_le.mp (hbound j)
  push_cast at hi hj ⊢
  linarith

/-- An instance: the two vectors `(0,0,1,1)` and `(0,1,0,1)` on four indices (the integer
coordinates of the real labels `0, 1, √2, 1 + √2`) give four distinct integers of absolute value
at most `2 · C(4,2) · 1 = 12` with `y 0 + y 3 = y 1 + y 2`. -/
theorem exists_four_labels :
    ∃ y : Fin 4 → ℤ, Function.Injective y ∧ y 0 + y 3 = y 1 + y 2 ∧ ∀ i, |y i| ≤ 12 := by
  have hsep : ∀ i j : Fin 4, i ≠ j → ∃ b ∈ (Finset.univ : Finset (Fin 2)),
      (if b = 0 then (![0, 0, 1, 1] : Fin 4 → ℤ) else ![0, 1, 0, 1]) i
        ≠ (if b = 0 then (![0, 0, 1, 1] : Fin 4 → ℤ) else ![0, 1, 0, 1]) j := by decide
  obtain ⟨y, hy, hbound, hsum⟩ := exists_int_labels_of_family (Finset.univ : Finset (Fin 2))
    (fun b => if b = 0 then ![0, 0, 1, 1] else ![0, 1, 0, 1]) 1 (by decide)
  refine ⟨y, ?_, hsum 0 3 1 2 (by decide), fun i => ?_⟩
  · intro i j hij
    by_contra hne
    exact hy i j (hsep i j hne) hij
  · have h := hbound i
    have h4 : Nat.choose 4 2 = 6 := by decide
    simpa [h4] using h

/-- The same instance through `exists_int_model_of_family_abs` itself: the labels are
`x i = (v₀ i, v₁ i)` in `ℤ × ℤ` (used only through its addition), `s` is the whole of `Fin 2`
and `M = 1`, so the stated bounds are `|y i| ≤ 2 · C(4,2) · 1 = 12` and `y j - y i ≤ 24`. -/
theorem exists_four_labels_of_model :
    ∃ y : Fin 4 → ℤ, Function.Injective y ∧ y 0 + y 3 = y 1 + y 2 ∧
      (∀ i, |y i| ≤ 12) ∧ ∀ i j, y j - y i ≤ 24 := by
  let v : Fin 2 → Fin 4 → ℤ := fun b => if b = 0 then ![0, 0, 1, 1] else ![0, 1, 0, 1]
  let x : Fin 4 → ℤ × ℤ := fun i => (v 0 i, v 1 i)
  have hM : ∀ b ∈ (Finset.univ : Finset (Fin 2)), ∀ i, |v b i| ≤ ((1 : ℕ) : ℤ) := by decide
  have hsep : ∀ i j, x i ≠ x j → ∃ b ∈ (Finset.univ : Finset (Fin 2)), v b i ≠ v b j := by
    decide
  have hrel : ∀ b ∈ (Finset.univ : Finset (Fin 2)), ∀ i j k l,
      x i + x j = x k + x l → v b i + v b j = v b k + v b l := by decide
  have hx : Function.Injective x := by decide
  have h4 : Nat.choose 4 2 = 6 := by decide
  obtain ⟨y, h1, h2, h3⟩ := exists_int_model_of_family_abs x Finset.univ v 1 hM hsep hrel
  have h3' : ∀ i, |y i| ≤ 12 := fun i => by simpa [h4] using h3 i
  refine ⟨y, fun i j hij => ?_, h2 0 3 1 2 (by decide), h3', fun i j => ?_⟩
  · by_contra hne
    exact h1 i j (fun h => hne (hx h)) hij
  · have hi := abs_le.mp (h3' i)
    have hj := abs_le.mp (h3' j)
    linarith

/-- The empty family (`s = ∅`, constant labels, `M = 0`): the model is a constant vector. -/
theorem exists_int_model_of_empty_family {ι R : Type*} [Fintype ι] [Add R] (a : R) :
    ∃ y : ι → ℤ, ∀ i j, y j - y i ≤ 0 := by
  obtain ⟨y, -, -, h⟩ := exists_int_model_of_family (β := Empty) (fun _ : ι => a) ∅
    (fun b => b.elim) 0 (by simp) (by simp) (by simp)
  exact ⟨y, by simpa using h⟩

end ErdosSwarm.Erdos530IntegerModel
