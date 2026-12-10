import Mathlib
import FormalConjectures.ErdosProblems.«198»

/-!
# Erdős #198: a Sidon set that meets every infinite arithmetic progression

FC `Erdos198.erdos_198` says it is not true that every Sidon set `A ⊆ ℕ` misses some infinite
arithmetic progression. FC `Erdos198.erdos_198.variants.concrete` names the witness
`A = {n ! + n | n}` (found by AlphaProof).

* Sidon: write `g n = n ! + n`. Then `g` is strictly increasing and `2 * g n ≤ g (n + 1)`, so
  each element of `A` is at least twice every smaller element, and all elements are positive.
  In such a set, if `i₁ + i₂ = j₁ + j₂` then the largest of the four terms occurs on both sides
  (otherwise the other side sums to at most that term), so the pairs agree
  (`isSidon_of_two_mul_le`).
* Every infinite progression `{a + n • d}` has `d ≠ 0` (a progression with `d = 0` is the single
  point `a`). Put `m = a + d`. Then `d ∣ m !`, say `m ! = d * q`, and
  `g m = a + (q + 1) • d` lies in the progression.

Lean-checked; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace ErdosSwarm.Erdos198

open Nat

/-- A set of positive naturals in which every element is at least twice each smaller element
is a Sidon set. -/
theorem isSidon_of_two_mul_le {A : Set ℕ} (hpos : ∀ a ∈ A, 0 < a)
    (htwo : ∀ a ∈ A, ∀ b ∈ A, a < b → 2 * a ≤ b) : IsSidon A := by
  have key : ∀ a ∈ A, ∀ b ∈ A, b ≤ a ∨ 2 * a ≤ b := fun a ha b hb => by
    by_cases hab : a < b
    · exact Or.inr (htwo a ha b hb hab)
    · exact Or.inl (by omega)
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
  have := hpos i₁ hi₁; have := hpos i₂ hi₂; have := hpos j₁ hj₁; have := hpos j₂ hj₂
  have := key i₁ hi₁ j₁ hj₁; have := key j₁ hj₁ i₁ hi₁
  have := key i₁ hi₁ j₂ hj₂; have := key j₂ hj₂ i₁ hi₁
  have := key i₂ hi₂ j₁ hj₁; have := key j₁ hj₁ i₂ hi₂
  have := key i₂ hi₂ j₂ hj₂; have := key j₂ hj₂ i₂ hi₂
  omega

/-- The sequence `n ! + n`. -/
def g (n : ℕ) : ℕ := n ! + n

theorem two_mul_g_le_succ (n : ℕ) : 2 * g n ≤ g (n + 1) := by
  have hf := Nat.factorial_pos n
  unfold g
  rw [Nat.factorial_succ]
  rcases n with _ | k
  · simp
  · nlinarith [Nat.mul_le_mul_left k hf]

theorem g_lt_succ (n : ℕ) : g n < g (n + 1) := by
  have := two_mul_g_le_succ n
  have : 0 < g n := by unfold g; have := Nat.factorial_pos n; omega
  omega

theorem g_strictMono : StrictMono g := strictMono_nat_of_lt_succ g_lt_succ

/-- The range of `g` is a Sidon set. -/
theorem isSidon_range_g : IsSidon (Set.range g) := by
  apply isSidon_of_two_mul_le
  · rintro _ ⟨n, rfl⟩
    unfold g
    have := Nat.factorial_pos n
    omega
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hlt
    have hmn : m + 1 ≤ n := g_strictMono.lt_iff_lt.mp hlt
    exact (two_mul_g_le_succ m).trans (g_strictMono.monotone hmn)

/-- An infinite arithmetic progression in `ℕ` contains a value of `g`. -/
theorem exists_g_mem {Y : Set ℕ} (hY : Y.IsAPOfLength ⊤) : ∃ m, g m ∈ Y := by
  obtain ⟨a, d, hcard, hYeq⟩ := hY
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : Y ⊆ {a} := by
      intro x hx
      rw [hYeq] at hx
      obtain ⟨n, _, rfl⟩ := hx
      simp
    exact (Set.encard_eq_top_iff.mp hcard) ((Set.finite_singleton a).subset hsub)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hd) (Nat.le_add_left d a)
  refine ⟨a + d, ?_⟩
  rw [hYeq]
  refine ⟨q + 1, ENat.natCast_lt_top _, ?_⟩
  simp only [g, smul_eq_mul, hq]
  ring

/-- `{n ! + n | n}` is the range of `g`. -/
theorem setOf_eq_range_g : {x | ∃ n, n ! + n = x} = Set.range g := rfl

theorem erdos_198_variants_concrete :
    type_of% @_root_.Erdos198.erdos_198.variants.concrete := by
  refine ⟨_, rfl, isSidon_range_g, fun Y hY => ?_⟩
  obtain ⟨m, hm⟩ := exists_g_mem hY
  exact ⟨g m, ⟨m, rfl⟩, hm⟩

theorem erdos_198 : type_of% @_root_.Erdos198.erdos_198 := by
  intro h
  obtain ⟨Y, hY, hsub⟩ := h (Set.range g) isSidon_range_g
  obtain ⟨m, hm⟩ := exists_g_mem hY
  exact hsub hm ⟨m, rfl⟩

end ErdosSwarm.Erdos198
