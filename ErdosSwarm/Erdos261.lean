import FormalConjectures.ErdosProblems.«261»

/-!
# Erdős Problem 261: the Borwein–Loring construction and two representations of `7/4`

* Telescoping: `∑_{n<k≤n+m} k/2^k = (n+2)/2^n - (n+m+2)/2^(n+m)`. With `n = 2^(m+1) - m - 2`
  we have `n + m + 2 = 2^(m+1)`, so the right side is `n/2^n` (Borwein–Loring; `m > 0` is not
  needed for the identity).
* For `m ≥ 2` the `m` terms `n+1, …, n+m` witness `Erdos261Prop n`.
* `n = 2^(j+3) - (j+2) - 2` is positive and strictly increasing in `j`, so infinitely many `n`
  have the property (`erdos_261.parts.i`).
* `7/4 = ∑_{k ≥ 1, k ≠ 4} k/2^k = ∑_{k ≥ 1, k ∉ {5,6}} k/2^k`, since `∑ k/2^k = 2` and
  `4/2^4 = 5/2^5 + 6/2^6`. The sum is taken in `ℚ`; it is moved there from `ℝ` along the
  inducing map `Rat.castHom ℝ` (`erdos_261.variants.two_representations`).
-/

open scoped Cardinal
open _root_.Erdos261

namespace ErdosSwarm.Erdos261

/-- Telescoping: `∑_{i<m} (n+1+i)/2^(n+1+i) = (n+2)/2^n - (n+m+2)/2^(n+m)`. -/
lemma sum_range_div_two_pow (n m : ℕ) :
    ∑ i ∈ Finset.range m, ((n + 1 + i : ℕ) : ℚ) / (2 ^ (n + 1 + i) : ℚ) =
      ((n : ℚ) + 2) / 2 ^ n - ((n : ℚ) + m + 2) / 2 ^ (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show n + 1 + m = n + m + 1 by omega, pow_succ]
    field_simp
    ring

/-- The same sum over `Finset.Ioc n (n + m)`. -/
lemma sum_Ioc_div_two_pow (n m : ℕ) :
    ∑ k ∈ Finset.Ioc n (n + m), (k : ℚ) / (2 ^ k : ℚ) =
      ((n : ℚ) + 2) / 2 ^ n - ((n : ℚ) + m + 2) / 2 ^ (n + m) := by
  rw [← sum_range_div_two_pow, ← Finset.Ico_add_one_add_one_eq_Ioc,
    Finset.sum_Ico_eq_sum_range]
  refine Finset.sum_congr (by congr 1; omega) fun i _ => ?_
  push_cast
  rfl

lemma add_two_le_two_pow (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  have := Nat.lt_two_pow_self (n := m + 1)
  omega

/-- Borwein–Loring: with `n = 2^(m+1) - m - 2`, `n/2^n = ∑_{n<k≤n+m} k/2^k`. -/
theorem borwein_loring (m : ℕ) :
    let n := 2 ^ (m + 1) - m - 2
    n / (2 ^ n : ℚ) = ∑ k ∈ Finset.Ioc n (n + m), k / (2 ^ k : ℚ) := by
  intro n
  rw [sum_Ioc_div_two_pow]
  have h1 : n + m + 2 = 2 ^ (m + 1) := by
    have := add_two_le_two_pow m
    omega
  have h2 : ((n : ℚ) + m + 2) = 2 * 2 ^ m := by
    rw [← pow_succ']
    exact_mod_cast h1
  rw [h2, pow_add]
  field_simp
  ring

theorem borwein_loring_property {m : ℕ} (hm : 2 ≤ m) :
    Erdos261Prop (2 ^ (m + 1) - m - 2) := by
  set n := 2 ^ (m + 1) - m - 2 with hn
  refine ⟨m, hm, fun i => n + 1 + i, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (by simpa using h)
  · intro i
    simp only [Pi.one_apply]
    omega
  · rw [borwein_loring m, ← hn, Fin.sum_univ_eq_sum_range (fun i => ((n + 1 + i : ℕ) : ℚ) / (2 ^ (n + 1 + i) : ℚ)),
      sum_range_div_two_pow, sum_Ioc_div_two_pow]

lemma add_five_le_two_pow (j : ℕ) : j + 5 ≤ 2 ^ (j + 3) := by
  have := Nat.lt_two_pow_self (n := j + 2)
  rw [pow_succ]
  omega

/-- `erdos_261.parts.i`: infinitely many `n > 0` have the property. -/
theorem infinite_erdos261Prop : {n : ℕ | 0 < n ∧ Erdos261Prop n}.Infinite := by
  let f : ℕ → ℕ := fun j => 2 ^ (j + 2 + 1) - (j + 2) - 2
  have hmono : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    show 2 ^ (j + 2 + 1) - (j + 2) - 2 < 2 ^ (j + 1 + 2 + 1) - (j + 1 + 2) - 2
    have h := add_five_le_two_pow j
    have e1 : 2 ^ (j + 1 + 2 + 1) = 2 * 2 ^ (j + 3) := by ring
    have e2 : 2 ^ (j + 2 + 1) = 2 ^ (j + 3) := by ring
    rw [e1, e2]
    omega
  refine Set.infinite_of_injective_forall_mem hmono.injective fun j => ⟨?_, ?_⟩
  · show 0 < 2 ^ (j + 2 + 1) - (j + 2) - 2
    have h := add_five_le_two_pow j
    rw [show j + 2 + 1 = j + 3 by ring]
    omega
  · exact borwein_loring_property (m := j + 2) (by omega)

/-- `∑_{x ≥ 0} x / 2^x = 2` in `ℚ`, transferred from `ℝ`. -/
lemma hasSum_div_two_pow : HasSum (fun x : ℕ => (x : ℚ) / 2 ^ x) 2 := by
  have hi : Topology.IsInducing (Rat.castHom ℝ) := Rat.isEmbedding_coe_real.isInducing
  rw [← hi.hasSum_iff]
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have e1 : (⇑(Rat.castHom ℝ) ∘ fun x : ℕ => (x : ℚ) / 2 ^ x) =
      fun n : ℕ => (n : ℝ) * (1 / 2) ^ n := by
    funext x
    simp [div_eq_mul_inv]
  have e2 : (Rat.castHom ℝ) 2 = (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 := by norm_num
  rw [e1, e2]
  exact h

/-- The positive integers without `4`, in increasing order. -/
def a₁ (k : ℕ) : ℕ := if k < 3 then k + 1 else k + 2

/-- The positive integers without `5` and `6`, in increasing order. -/
def a₂ (k : ℕ) : ℕ := if k < 4 then k + 1 else k + 3

lemma hasSum_a₁ : HasSum (fun k => (a₁ k : ℚ) / (2 ^ (a₁ k) : ℚ)) (7 / 4) := by
  rw [← hasSum_nat_add_iff' 3]
  have e : (fun n => (a₁ (n + 3) : ℚ) / (2 ^ (a₁ (n + 3)) : ℚ)) =
      fun n => ((n + 5 : ℕ) : ℚ) / 2 ^ (n + 5) := by
    funext n
    simp [a₁, show n + 3 + 2 = n + 5 by omega]
  rw [e]
  convert (hasSum_nat_add_iff' 5).2 hasSum_div_two_pow using 1
  simp [Finset.sum_range_succ, a₁]
  norm_num

lemma hasSum_a₂ : HasSum (fun k => (a₂ k : ℚ) / (2 ^ (a₂ k) : ℚ)) (7 / 4) := by
  rw [← hasSum_nat_add_iff' 4]
  have e : (fun n => (a₂ (n + 4) : ℚ) / (2 ^ (a₂ (n + 4)) : ℚ)) =
      fun n => ((n + 7 : ℕ) : ℚ) / 2 ^ (n + 7) := by
    funext n
    simp [a₂, show n + 4 + 3 = n + 7 by omega]
  rw [e]
  convert (hasSum_nat_add_iff' 7).2 hasSum_div_two_pow using 1
  simp [Finset.sum_range_succ, a₂]
  norm_num

lemma rep_a₁ : Erdos261InfiniteRepresentation (7 / 4) a₁ := by
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, fun k => ?_, hasSum_a₁.summable,
    hasSum_a₁.tsum_eq.symm⟩
  · simp only [a₁]; split_ifs <;> omega
  · simp only [Pi.one_apply, a₁]; split_ifs <;> omega

lemma rep_a₂ : Erdos261InfiniteRepresentation (7 / 4) a₂ := by
  refine ⟨strictMono_nat_of_lt_succ fun n => ?_, fun k => ?_, hasSum_a₂.summable,
    hasSum_a₂.tsum_eq.symm⟩
  · simp only [a₂]; split_ifs <;> omega
  · simp only [Pi.one_apply, a₂]; split_ifs <;> omega

/-- `erdos_261.variants.two_representations`: `7/4` has two representations. -/
theorem two_le_card_representations :
    ∃ x : ℚ, 2 ≤ Cardinal.mk {a : ℕ → ℕ | Erdos261InfiniteRepresentation x a} := by
  refine ⟨7 / 4, Cardinal.two_le_iff.2 ⟨⟨a₁, rep_a₁⟩, ⟨a₂, rep_a₂⟩, fun h => ?_⟩⟩
  have := congrArg (fun a : {a : ℕ → ℕ | Erdos261InfiniteRepresentation (7 / 4) a} => a.1 3) h
  simp [a₁, a₂] at this

end ErdosSwarm.Erdos261
