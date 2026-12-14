import Mathlib
import FormalConjectures.ErdosProblems.«639»

/-!
# Erdős Problem 639: the half-split colouring leaves `⌊n² / 4⌋` edges uncovered (`n ≥ 6`)

Formal Conjectures' `Erdos639.uncoveredEdges C` (FC `639.lean`, line 71) is the set of edges of a
2-coloured `K_n` that lie in no monochromatic triangle. `Erdos639.erdos_639.variants.exact`
(FC `639.lean`, line 81) says that the largest number of such edges is
`if n ≤ 5 then n.choose 2 else if n = 6 then 10 else n ^ 2 / 4` [KeSu04, Theorem 1.1].
This file proves the lower half of the `n ≥ 7` branch (and `⌊n² / 4⌋` at `n = 6`), and the
`n ≥ 10` branch from FC's `erdos_639.variants.ten_le` taken as a hypothesis. So it is a
**partial result** of `erdos_639.variants.exact` and has no `Results` entry.

* `halfColouring n`: colour `{x, y}` with `0` when exactly one of `x, y` is `< n / 2`, and with
  `1` otherwise.
* A colour-`0` (cross) edge lies in no colour-`0` triangle, because a vertex `z` can't be on the
  far side of both ends. For `n ≥ 6` both sides have at least 3 vertices, so every colour-`1`
  (same-side) edge `{x, y}` lies in a colour-`1` triangle `{x, y, z}`
  (`uncoveredEdges_halfColouring`).
* The cross edges are the image of `low ×ˢ high` under `s(·, ·)`, injectively, so there are
  `n / 2 * (n - n / 2) = n ^ 2 / 4` of them (`ncard_uncoveredEdges_halfColouring`).
* `isGreatest_of_ten_le`: with FC's `ten_le` as a hypothesis, `n ^ 2 / 4` is the maximum for
  `n ≥ 10`.
-/

open Finset

namespace ErdosSwarm.Erdos639HalfSplit

/-- The half-split colouring of `K_n`: `0` across the split at `n / 2`, `1` inside a side. -/
def halfColouring (n : ℕ) : Sym2 (Fin n) → Fin 2 :=
  Sym2.lift ⟨fun x y => if (x.val < n / 2 ↔ y.val < n / 2) then 1 else 0, fun x y => by
    simp only [Iff.comm]⟩

theorem halfColouring_mk {n : ℕ} (x y : Fin n) :
    halfColouring n s(x, y) = if (x.val < n / 2 ↔ y.val < n / 2) then 1 else 0 := rfl

/-- The vertices below the split. -/
def low (n : ℕ) : Finset (Fin n) := {i | i.val < n / 2}

/-- The vertices at or above the split. -/
def high (n : ℕ) : Finset (Fin n) := {i | ¬ i.val < n / 2}

theorem card_low (n : ℕ) : #(low n) = n / 2 := by
  rw [low, Fin.card_filter_val_lt]; omega

theorem card_high (n : ℕ) : #(high n) = n - n / 2 := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i : Fin n => i.val < n / 2)
  rw [Finset.card_univ, Fintype.card_fin] at this
  have hl := card_low n
  rw [low] at hl
  rw [high]
  omega

/-- A side with at least 3 vertices has a vertex other than `x` and `y`. -/
theorem exists_third {n : ℕ} {S : Finset (Fin n)} (hS : 3 ≤ #S) (x y : Fin n) :
    ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  obtain ⟨z, hz, hzn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {x, y}) (t := S) (lt_of_lt_of_le (Nat.lt_of_le_of_lt Finset.card_le_two (by omega)) hS)
  refine ⟨z, hz, ?_, ?_⟩ <;> rintro rfl <;> simp at hzn

/-- For `n ≥ 6`, the uncovered edges of the half-split colouring are its colour-`0` edges. -/
theorem uncoveredEdges_halfColouring {n : ℕ} (hn : 6 ≤ n) :
    Erdos639.uncoveredEdges (halfColouring n) = {e | halfColouring n e = 0} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
  simp only [Erdos639.uncoveredEdges, Set.mem_ofPred_eq, halfColouring_mk]
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    have hxy : (x.val < n / 2 ↔ y.val < n / 2) := by
      by_contra h'; exact hc (if_neg h')
    by_cases hx : x.val < n / 2
    · obtain ⟨z, hz, hzx, hzy⟩ := exists_third (S := low n) (by rw [card_low]; omega) x y
      simp only [low, mem_filter, mem_univ, true_and] at hz
      exact h x y rfl ⟨z, hzx, hzy, by simp [hx, hz, hxy.1 hx], by simp [hx, hz, hxy.1 hx]⟩
    · obtain ⟨z, hz, hzx, hzy⟩ := exists_third (S := high n) (by rw [card_high]; omega) x y
      simp only [high, mem_filter, mem_univ, true_and] at hz
      have hy : ¬ y.val < n / 2 := fun hy => hx (hxy.2 hy)
      exact h x y rfl ⟨z, hzx, hzy, by simp [hx, hz, hy], by simp [hx, hz, hy]⟩
  · intro h0
    have hxy : ¬ (x.val < n / 2 ↔ y.val < n / 2) := by
      intro h'; rw [if_pos h'] at h0; exact absurd h0 (by decide)
    refine ⟨fun hd => hxy (by rw [Sym2.mk_isDiag_iff.mp hd]), ?_⟩
    rintro a b hab ⟨z, -, -, h1, h2⟩
    rw [if_neg hxy] at h1 h2
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · split_ifs at h1 h2 <;>
        first | exact absurd h1 (by decide) | exact absurd h2 (by decide) | tauto

/-- `⌊n / 2⌋ · ⌈n / 2⌉ = ⌊n² / 4⌋`. -/
theorem half_mul_half (n : ℕ) : n / 2 * (n - n / 2) = n ^ 2 / 4 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2 * k / 2 = k by omega, show 2 * k - k = k by omega,
      show (2 * k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  · rw [show (2 * k + 1) / 2 = k by omega, show 2 * k + 1 - k = k + 1 by omega,
      show (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) by ring,
      Nat.add_mul_div_left _ _ (by norm_num)]
    simp

/-- For `n ≥ 6`, the half-split colouring of `K_n` leaves exactly `n ^ 2 / 4` edges uncovered. -/
theorem ncard_uncoveredEdges_halfColouring {n : ℕ} (hn : 6 ≤ n) :
    (Erdos639.uncoveredEdges (halfColouring n)).ncard = n ^ 2 / 4 := by
  have hset : Erdos639.uncoveredEdges (halfColouring n) =
      ↑((low n ×ˢ high n).image fun p => s(p.1, p.2)) := by
    rw [uncoveredEdges_halfColouring hn]
    ext e
    induction e using Sym2.ind with
    | _ x y =>
    simp only [Set.mem_ofPred_eq, halfColouring_mk, coe_image, coe_product, Set.mem_image,
      Set.mem_prod, mem_coe, low, high, mem_filter, mem_univ, true_and, Prod.exists]
    constructor
    · intro h0
      have hxy : ¬ (x.val < n / 2 ↔ y.val < n / 2) := by
        intro h'; rw [if_pos h'] at h0; exact absurd h0 (by decide)
      by_cases hx : x.val < n / 2
      · exact ⟨x, y, ⟨hx, fun hy => hxy ⟨fun _ => hy, fun _ => hx⟩⟩, rfl⟩
      · exact ⟨y, x, ⟨by tauto, hx⟩, Sym2.eq_swap⟩
    · rintro ⟨a, b, ⟨ha, hb⟩, hab⟩
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [if_neg (by tauto)]
      · rw [if_neg (by tauto)]
  rw [hset, Set.ncard_coe_finset, card_image_of_injOn, card_product, card_low, card_high,
    half_mul_half]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [coe_product, Set.mem_prod, mem_coe, low, high, mem_filter, mem_univ,
    true_and] at hab hcd
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hcd.1 hab.2

/-- For `n ≥ 6`, some 2-colouring of `K_n` leaves exactly `n ^ 2 / 4` edges uncovered. -/
theorem exists_uncoveredEdges_ncard_eq {n : ℕ} (hn : 6 ≤ n) :
    ∃ C : Sym2 (Fin n) → Fin 2, (Erdos639.uncoveredEdges C).ncard = n ^ 2 / 4 :=
  ⟨halfColouring n, ncard_uncoveredEdges_halfColouring hn⟩

/-- The `n ≥ 10` branch of FC's `erdos_639.variants.exact`, from FC's
`erdos_639.variants.ten_le` (the upper bound) taken as a hypothesis. -/
theorem isGreatest_of_ten_le (h : type_of% @Erdos639.erdos_639.variants.ten_le) {n : ℕ}
    (hn : 10 ≤ n) :
    IsGreatest (Set.range fun C : Sym2 (Fin n) → Fin 2 => (Erdos639.uncoveredEdges C).ncard)
      (n ^ 2 / 4) :=
  ⟨⟨halfColouring n, ncard_uncoveredEdges_halfColouring (by omega)⟩,
    by rintro _ ⟨C, rfl⟩; exact h n hn C⟩

end ErdosSwarm.Erdos639HalfSplit
