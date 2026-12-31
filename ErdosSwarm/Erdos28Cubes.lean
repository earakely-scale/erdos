import ErdosSwarm.Erdos28FiniteObstruction

/-!
# Erdős Problem 28: only sets without large Hilbert cubes matter

Suppose `A` contains the cube `a + ∑ i ∈ I, d i`, `I ⊆ Fin h`, and its `2 ^ h` subset sums are
distinct. Pairing each `I` with its complement gives `2 ^ h` ordered representations of
`2 a + ∑ i, d i`. So a set whose ordered representation counts are at most `B` contains no such
cube of dimension `B`.

A set with unbounded counts already has infinite limsup, because the count at `n` is at most
`n + 1`. So Problem 28 is equivalent to its restriction to sets that miss a point of every such
cube of some fixed dimension. This is only a reformulation: it does not decide Problem 28.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset
open scoped Pointwise

/-- A cube of dimension `h` in `A` with distinct subset sums gives at least `2 ^ h` ordered
representations of the sum of its two extreme points. -/
theorem two_pow_le_sumRep_of_cube {A : Set ℕ} {h a : ℕ} {d : Fin h → ℕ}
    (hd : Function.Injective fun I : Finset (Fin h) => ∑ i ∈ I, d i)
    (hA : ∀ I : Finset (Fin h), a + ∑ i ∈ I, d i ∈ A) :
    2 ^ h ≤ sumRep A (2 * a + ∑ i, d i) := by
  classical
  have hcard : #(univ : Finset (Finset (Fin h))) = 2 ^ h := by simp
  rw [← hcard, sumRep_def]
  refine card_le_card_of_injOn (fun I => (a + ∑ i ∈ I, d i, a + ∑ i ∈ Iᶜ, d i))
    (fun I _ => ?_) (fun I _ J _ hIJ => hd ?_)
  · have hsum := sum_add_sum_compl I d
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp only; omega), hA I, hA Iᶜ⟩
  · exact Nat.add_left_cancel (congrArg Prod.fst hIJ)

/-- Problem 28 is equivalent to its restriction to sets that, for some dimension `h`, contain
no `h`-dimensional cube with distinct subset sums. -/
theorem erdos_28_iff_cube_free :
    (type_of% @_root_.Erdos28.erdos_28) ↔
      ∀ A : Set ℕ, (A + A)ᶜ.Finite →
        (∃ h : ℕ, ∀ (a : ℕ) (d : Fin h → ℕ),
          (Function.Injective fun I : Finset (Fin h) => ∑ i ∈ I, d i) →
          ∃ I : Finset (Fin h), a + ∑ i ∈ I, d i ∉ A) →
        limsup (fun n : ℕ => (sumRep A n : ℕ∞)) atTop = ⊤ := by
  classical
  refine ⟨fun h A hA _ => h A hA, fun h A hA => ?_⟩
  by_cases hbd : ∃ B, ∀ n, sumRep A n ≤ B
  · obtain ⟨B, hB⟩ := hbd
    refine h A hA ⟨B, fun a d hd => ?_⟩
    by_contra! hcube
    exact (Nat.lt_two_pow_self (n := B)).not_ge
      ((two_pow_le_sumRep_of_cube hd hcube).trans (hB _))
  push Not at hbd
  refine ENat.eq_top_iff_forall_ge.mpr fun m => le_limsup_of_frequently_le ?_
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn⟩ := hbd (m + N)
  have hle : sumRep A n ≤ n + 1 := by
    rw [sumRep_def]
    exact (card_filter_le _ _).trans_eq (Nat.card_antidiagonal n)
  exact ⟨n, by omega, by exact_mod_cast (by omega : m ≤ sumRep A n)⟩

end ErdosSwarm.Erdos28
