import ErdosSwarm.Erdos530LocalMultiplicity
import ErdosSwarm.Erdos530ConnectedCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős #530 in Lean P9ef: a deletion bound in the maximum degree

Paper: `experiments/erdos530/upper-terminal-hperfect/SIGFOLD2.md` §2 and `SIGFOLD6.md` §2.

**Lean-checked here:** `choose_mul_le` (`C(Δ j, j - 1) ≤ j (3Δ)^(j - 1)`);
`ncard_connected_le_sum` (at most `∑ i < a, (3Δ)^i` connected sets of at most `a` vertices contain a
given vertex, in a graph of maximum degree at most `Δ`); `exists_hPerfect_deletion_of_degree` (the
deletion bound of `Erdos530LocalMultiplicity` with that sum in place of the local multiplicity).

**Not Lean-checked:** the terminal outputs, and the lower bounds on the local multiplicity obtained
from them. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- `(1 + 1/n)^n ≤ 3`, without division. -/
lemma succ_pow_le_three_mul (n : ℕ) (hn : 1 ≤ n) : (n + 1) ^ n ≤ 3 * n ^ n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 1) ≤ n * Real.exp (1 / n) := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (n : ℝ))) hn'.le
    have e : (n : ℝ) * (1 / n + 1) = n + 1 := by field_simp; ring
    linarith
  have h2 : ((n : ℝ) + 1) ^ n ≤ 3 * (n : ℝ) ^ n := by
    calc ((n : ℝ) + 1) ^ n ≤ (n * Real.exp (1 / n)) ^ n := by gcongr
      _ = Real.exp 1 * (n : ℝ) ^ n := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_one_div_cancel hn'.ne', mul_comm]
      _ ≤ 3 * (n : ℝ) ^ n := by
          gcongr; linarith [Real.exp_one_lt_d9]
  exact_mod_cast h2

/-- `j ^ (j - 1) ≤ 3 ^ (j - 1) j!`, with `j = i + 1`. -/
lemma succ_pow_le_three_pow_mul_factorial (i : ℕ) :
    (i + 1) ^ i ≤ 3 ^ i * (i + 1).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc (i + 1 + 1) ^ (i + 1) ≤ 3 * (i + 1) ^ (i + 1) := succ_pow_le_three_mul _ (by omega)
      _ = 3 * (i + 1) * (i + 1) ^ i := by ring
      _ ≤ 3 * (i + 1 + 1) * (3 ^ i * (i + 1).factorial) := by gcongr; omega
      _ = 3 ^ (i + 1) * (i + 1 + 1).factorial := by rw [Nat.factorial_succ (i + 1)]; ring

/-- **Result 1.** `C(Δ j, j - 1) ≤ j (3Δ)^(j - 1)`. -/
theorem choose_mul_le (Δ j : ℕ) (hj : 1 ≤ j) :
    (Δ * j).choose (j - 1) ≤ j * (3 * Δ) ^ (j - 1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [Nat.add_sub_cancel]
  refine Nat.le_of_mul_le_mul_left ?_ i.factorial_pos
  calc i.factorial * (Δ * (i + 1)).choose i ≤ (Δ * (i + 1)) ^ i := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
    _ = Δ ^ i * (i + 1) ^ i := mul_pow ..
    _ ≤ Δ ^ i * (3 ^ i * (i + 1).factorial) := by
        gcongr; exact succ_pow_le_three_pow_mul_factorial i
    _ = i.factorial * ((i + 1) * (3 * Δ) ^ i) := by rw [Nat.factorial_succ, mul_pow]; ring

/-- **Result 2.** In a graph of maximum degree at most `Δ`, at most `∑ i < a, (3Δ)^i` connected sets
of at most `a` vertices contain a given vertex. -/
theorem ncard_connected_le_sum [Fintype V] {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) (x : V) (a : ℕ) :
    {U : Finset V | x ∈ U ∧ U.card ≤ a ∧ (G.induce (U : Set V)).Connected}.ncard ≤
      ∑ i ∈ Finset.range a, (3 * Δ) ^ i := by
  classical
  let S : ℕ → Finset (Finset V) := fun i => Finset.univ.filter fun U =>
    x ∈ U ∧ U.card = i + 1 ∧ (G.induce (U : Set V)).Connected
  have hS : ∀ i, (S i).card ≤ (3 * Δ) ^ i := fun i => by
    have h := (mul_ncard_connected_le hΔ x (Nat.le_add_left 1 i)).trans
      (choose_mul_le Δ (i + 1) (Nat.le_add_left 1 i))
    rw [Nat.add_sub_cancel] at h
    have e : (S i).card =
        {U : Finset V | x ∈ U ∧ U.card = i + 1 ∧ (G.induce (U : Set V)).Connected}.ncard := by
      rw [← Set.ncard_coe_finset]; congr 1; ext U; simp [S]
    rw [e]
    exact Nat.le_of_mul_le_mul_left h i.succ_pos
  calc _ ≤ ((Finset.range a).biUnion S).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun U hU => ?_) (Finset.finite_toSet _)
        obtain ⟨hx, ha, hc⟩ := hU
        have := Finset.card_pos.2 ⟨x, hx⟩
        exact Finset.mem_biUnion.2 ⟨U.card - 1, Finset.mem_range.2 (by omega),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, by omega, hc⟩⟩
    _ ≤ ∑ i ∈ Finset.range a, (S i).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun i _ => hS i

/-- **Result 3.** The deletion bound `exists_hPerfect_deletion_of_local_multiplicity`, with the
local multiplicity bounded through the maximum degree `Δ` and the largest obstruction size `a`. -/
theorem exists_hPerfect_deletion_of_degree [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : V → ℤ} (hp : Function.Injective p) (l : V → V → ℤ ⊕ ℤ)
    (hl : ∀ u v, G.Adj u v → l u v = .inl (p u + p v) ∨ l u v = .inr |p u - p v|)
    (hsymm : ∀ u v, l u v = l v u)
    (N : Finset (Set (ℤ ⊕ ℤ))) (hN : ∀ U, IsObstruction G U → signature G l U ∈ N)
    {s₁ : Set (ℤ ⊕ ℤ) → ℤ} {B g q : Set (ℤ ⊕ ℤ) → ℕ}
    (hB : ∀ σ ∈ N, 0 < B σ ∧ 0 < g σ ∧ B σ ≤ g σ * q σ)
    (hS : ∀ σ ∈ N, ∀ s, .inl s ∈ σ → |s - s₁ σ| ≤ B σ ∧ (g σ : ℤ) ∣ s - s₁ σ)
    (hD : ∀ σ ∈ N, ∀ d : ℤ, .inr d ∈ σ → d ≤ B σ ∧ (g σ : ℤ) ∣ d)
    {q₀ a Δ : ℕ} (hq₀ : ∀ σ ∈ N, q σ ≤ q₀) (ha : ∀ U, IsObstruction G U → U.card ≤ a)
    (hΔ : ∀ v, (G.neighborSet v).ncard ≤ Δ) :
    ∃ Q : Finset (Finset V), (Q : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ Q, IsObstruction G U) ∧
      ∃ C : Finset V, C.card ≤
          4 * q₀ * (1 + a * (∑ i ∈ Finset.range a, (3 * Δ) ^ i - 1)) * Q.card ∧
        HPerfect (G.induce {v | v ∉ C}) := by
  obtain ⟨Q, hd, hQ, C, hC, hG⟩ := exists_hPerfect_deletion_of_local_multiplicity hp l hl hsymm N hN
    hB hS hD hq₀ ha (μ := ∑ i ∈ Finset.range a, (3 * Δ) ^ i) fun x => by
      refine le_trans ?_ (ncard_connected_le_sum hΔ x a)
      refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans
        (Set.ncard_image_le (f := fun U : Finset V => signature G l U) (Set.toFinite _))
      rintro σ ⟨U, hU, hx, rfl⟩
      exact ⟨U, ⟨hx, ha U hU, hU.connected⟩, rfl⟩
  exact ⟨Q, hd, hQ, C, hC.trans (by gcongr; exact min_le_right _ _), hG⟩

end ErdosSwarm.Erdos530HPerfect
