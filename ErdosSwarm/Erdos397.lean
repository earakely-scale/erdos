import FormalConjectures.ErdosProblems.«397»

/-!
# Erdős Problem 397: infinitely many equal products of central binomial coefficients

FC asks whether `∏_{i ∈ M} C(2i, i) = ∏_{j ∈ N} C(2j, j)` has only finitely many solutions
with `M` and `N` disjoint. Somani's family (quoted in the FC docstring) says no. For `a ≥ 2`
and `c = 8a² + 8a + 1`,

`C(2a, a) · C(4a+4, 2a+2) · C(2c, c) = C(2a+2, a+1) · C(4a, 2a) · C(2c+2, c+1)`,

so `M a = {a, 2a+2, c}` and `N a = {a+1, 2a, c+1}` is a solution.

Proof of the identity: `Nat.succ_mul_centralBinom_succ` gives
`(n+1) · C(2n+2, n+1) = 2(2n+1) · C(2n, n)`. Applied at `n = a, 2a, 2a+1, c`, it turns the
identity into `4(a+1)(c+1)(4a+1)(4a+3) = 4(2a+1)²(2a+2)(2c+1)`. This holds because
`c + 1 = 2(2a+1)²` and `2c + 1 = (4a+1)(4a+3)`.

* `centralBinom_identity`: the identity, for every `a`.
* `le_c`, `lt_c`: `a ≤ c`, and `2a + 2 < c` once `a ≥ 1`.
* `prod_M`, `prod_N`: for `a ≥ 2` the three elements of `M a` (and of `N a`) are distinct, so
  the Finset products are the three-term products.
* `disjoint_M_N`: `M a` and `N a` are disjoint for `a ≥ 2`.
* `le_of_mem_M`, `M_injective`: every element of `M a` is `≥ a` and `a ∈ M a`, so
  `a ↦ M (a + 2)` is injective.
* `erdos_397`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos397

open Nat

/-- Somani's third index, `c = 8a² + 8a + 1`. -/
def c (a : ℕ) : ℕ := 8 * a ^ 2 + 8 * a + 1

/-- The left index set `{a, 2a + 2, c}`. -/
def M (a : ℕ) : Finset ℕ := {a, 2 * a + 2, c a}

/-- The right index set `{a + 1, 2a, c + 1}`. -/
def N (a : ℕ) : Finset ℕ := {a + 1, 2 * a, c a + 1}

/-- `c + 1 = 2(2a + 1)²`. -/
theorem c_add_one (a : ℕ) : c a + 1 = 2 * (2 * a + 1) ^ 2 := by
  unfold c; ring

/-- `2c + 1 = (4a + 1)(4a + 3)`. -/
theorem two_mul_c_add_one (a : ℕ) : 2 * c a + 1 = (4 * a + 1) * (4 * a + 3) := by
  unfold c; ring

/-- Somani's identity
`C(2a, a) · C(4a+4, 2a+2) · C(2c, c) = C(2a+2, a+1) · C(4a, 2a) · C(2c+2, c+1)`. -/
theorem centralBinom_identity (a : ℕ) :
    centralBinom a * centralBinom (2 * a + 2) * centralBinom (c a) =
      centralBinom (a + 1) * centralBinom (2 * a) * centralBinom (c a + 1) := by
  have h1 := succ_mul_centralBinom_succ a
  have h2 := succ_mul_centralBinom_succ (2 * a)
  have h3 := succ_mul_centralBinom_succ (2 * a + 1)
  have h4 := succ_mul_centralBinom_succ (c a)
  have hK : 0 < (a + 1) * (2 * a + 1) * (2 * a + 2) * (c a + 1) := by positivity
  refine Nat.eq_of_mul_eq_mul_left hK ?_
  have e3 : 2 * a + 1 + 1 = 2 * a + 2 := by ring
  rw [e3] at h3
  have hc : (c a : ℤ) = 8 * a ^ 2 + 8 * a + 1 := by unfold c; push_cast; ring
  zify at h1 h2 h3 h4 ⊢
  linear_combination
    ((a : ℤ) + 1) * (2 * a + 1) * (c a + 1) * centralBinom a * centralBinom (c a) * h3 +
    ((a : ℤ) + 1) * (c a + 1) * centralBinom a * centralBinom (c a) * (2 * (2 * (2 * a + 1) + 1)) *
      h2 -
    (2 * (a : ℤ) + 1) * (2 * a + 2) * centralBinom (2 * a) * (c a + 1) *
      centralBinom (c a + 1) * h1 -
    (2 * (a : ℤ) + 1) * (2 * a + 2) * centralBinom (2 * a) * (2 * (2 * a + 1)) *
      centralBinom a * h4 +
    -4 * ((a : ℤ) + 1) * centralBinom a * centralBinom (2 * a) * centralBinom (c a) * hc

/-- `a ≤ c` for every `a`. -/
theorem le_c (a : ℕ) : a ≤ c a := by
  unfold c; nlinarith

/-- `2a + 2 < c` once `a ≥ 1`. -/
theorem lt_c {a : ℕ} (ha : 1 ≤ a) : 2 * a + 2 < c a := by
  unfold c; nlinarith

/-- For `a ≥ 2` the elements `a, 2a + 2, c` are distinct, so `∏_{M a}` is the three-term
product. -/
theorem prod_M (a : ℕ) (ha : 2 ≤ a) :
    ∏ i ∈ M a, centralBinom i =
      centralBinom a * centralBinom (2 * a + 2) * centralBinom (c a) := by
  have h := lt_c (a := a) (by omega)
  rw [M, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- For `a ≥ 2` the elements `a + 1, 2a, c + 1` are distinct, so `∏_{N a}` is the
three-term product. -/
theorem prod_N (a : ℕ) (ha : 2 ≤ a) :
    ∏ j ∈ N a, centralBinom j =
      centralBinom (a + 1) * centralBinom (2 * a) * centralBinom (c a + 1) := by
  have h := lt_c (a := a) (by omega)
  rw [N, Finset.prod_insert, Finset.prod_insert, Finset.prod_singleton, mul_assoc]
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- For `a ≥ 2`, `M a` and `N a` are disjoint. -/
theorem disjoint_M_N (a : ℕ) (ha : 2 ≤ a) : Disjoint (M a) (N a) := by
  have h := lt_c (a := a) (by omega)
  rw [Finset.disjoint_left]
  intro x hxM hxN
  simp only [M, N, Finset.mem_insert, Finset.mem_singleton] at hxM hxN
  rcases hxM with rfl | rfl | rfl <;> rcases hxN with h' | h' | h' <;> omega

/-- Every element of `M a` is at least `a`. -/
theorem le_of_mem_M {a x : ℕ} (hx : x ∈ M a) : a ≤ x := by
  have h := le_c a
  simp only [M, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> omega

/-- `a ↦ M a` is injective: `a` is the least element of `M a`. -/
theorem M_injective : Function.Injective M := by
  intro a b hab
  have ha : a ∈ M b := hab ▸ (by simp [M] : a ∈ M a)
  have hb : b ∈ M a := hab ▸ (by simp [M] : b ∈ M b)
  exact le_antisymm (le_of_mem_M hb) (le_of_mem_M ha)

/-- Each `(M a, N a)` with `a ≥ 2` is a solution. -/
theorem mem_solutions (a : ℕ) (ha : 2 ≤ a) :
    Disjoint (M a) (N a) ∧ ∏ i ∈ M a, centralBinom i = ∏ j ∈ N a, centralBinom j := by
  refine ⟨disjoint_M_N a ha, ?_⟩
  rw [prod_M a ha, prod_N a ha, centralBinom_identity]

/-- **Erdős #397** (FC `erdos_397`): the set of solutions is infinite. -/
theorem erdos_397 : type_of% @_root_.Erdos397.erdos_397 := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun a : ℕ => (M (a + 2), N (a + 2))) ?_ ?_
  · intro a b hab
    have := M_injective (congrArg Prod.fst hab)
    omega
  · intro a
    exact mem_solutions (a + 2) (by omega)

end ErdosSwarm.Erdos397
