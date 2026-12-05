import ErdosSwarm

/-!
# Triple spans on digit levels

In the three-dimensional eight-digit box, squared norm 41 occurs 15 times.
The plane through `(0,4,5)`, `(0,5,4)` and `(1,2,6)` contains 12 of these points
modulo 101. At prime 43, three points of squared norm 50 become collinear.
-/

namespace Erdos530LevelSpanCheck

open Finset ErdosSwarm.Erdos530ProjectionMoments ErdosSwarm.Erdos530LevelSpan
open scoped Classical

example {p r t : ℕ} [Fact p.Prime] (hp : 98 < p) {X T : Finset (Fin r → ZMod p)}
    (hbox : ∀ x ∈ X, ∀ i, (x i).val < 8)
    (hlevel : ∀ x ∈ X, ∑ i, (x i).val ^ 2 = t) (hT : T ∈ X.powersetCard 3) :
    ¬ Collinear (ZMod p) (T : Set (Fin r → ZMod p)) ∧ spanCount (ZMod p) X T ≤ 16 :=
  ⟨not_collinear_of_digit_level hp hbox hlevel hT, spanCount_le_16_of_digit_level hp hbox hlevel hT⟩

/-- The level hypothesis is preserved when ordinary integer digits are reduced. -/
example {p r t : ℕ} [Fact p.Prime] (hp : 98 < p) (Y : Finset (Fin r → ℤ))
    (hbox : ∀ y ∈ Y, ∀ i, 0 ≤ y i ∧ y i ≤ 7) (hnorm : ∀ y ∈ Y, ∑ i, y i ^ 2 = (t : ℤ))
    {T : Finset (Fin r → ZMod p)} (hT : T ∈ (Y.image fun y i => (y i : ZMod p)).powersetCard 3) :
    spanCount (ZMod p) (Y.image fun y i => (y i : ZMod p)) T ≤ 16 := by
  have hval {y} (hy : y ∈ Y) (i : Fin r) : ((y i : ZMod p).val : ℤ) = y i := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hbox y hy i).1 (by have := (hbox y hy i).2; omega)]
  apply spanCount_le_16_of_digit_level hp (t := t) _ _ hT
  · intro x hx i
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact_mod_cast (hval hy i).trans_lt ((hbox y hy i).2.trans_lt (by decide : (7 : ℤ) < 8))
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact_mod_cast (show ∑ i, ((y i : ZMod p).val : ℤ) ^ 2 = (t : ℤ) by
      simpa only [hval hy] using hnorm y hy)

private abbrev K := ZMod 101
private abbrev V := Fin 3 → K
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def digits : Finset K := (range 8).image fun n : ℕ => (n : K)

private def level : Finset V :=
  (Fintype.piFinset fun _ : Fin 3 => digits).filter fun x => ∑ i, (x i).val ^ 2 = 41

private def a : V := ![0, 4, 5]
private def b : V := ![0, 5, 4]
private def c : V := ![1, 2, 6]
private def triple : Finset V := {a, b, c}

private def sumPlane : AffineSubspace K V where
  carrier := {x | x 0 + x 1 + x 2 = 9}
  smul_vsub_vadd_mem' u x y z hx hy hz := by
    change x 0 + x 1 + x 2 = 9 at hx
    change y 0 + y 1 + y 2 = 9 at hy
    change z 0 + z 1 + z 2 = 9 at hz
    change u * (x 0 - y 0) + z 0 + (u * (x 1 - y 1) + z 1) + (u * (x 2 - y 2) + z 2) = 9
    calc
      _ = u * ((x 0 + x 1 + x 2) - (y 0 + y 1 + y 2)) + (z 0 + z 1 + z 2) := by ring
      _ = 9 := by rw [hx, hy, hz]; ring

private theorem mem_span (x : V) :
    x ∈ affineSpan K (triple : Set V) ↔ x 0 + x 1 + x 2 = 9 := by
  let P := affineSpan K (triple : Set V)
  constructor
  · intro hx
    have hle : P ≤ sumPlane := by
      apply affineSpan_le.mpr
      simp only [triple, coe_insert, coe_singleton, Set.insert_subset_iff, Set.singleton_subset_iff]
      change (a 0 + a 1 + a 2 = 9) ∧ (b 0 + b 1 + b 2 = 9) ∧ c 0 + c 1 + c 2 = 9
      decide
    exact hle hx
  · intro hsum
    have ha : a ∈ P := subset_affineSpan K _ (show a ∈ triple by simp [triple])
    have hb : b ∈ P := subset_affineSpan K _ (show b ∈ triple by simp [triple])
    have hc : c ∈ P := subset_affineSpan K _ (show c ∈ triple by simp [triple])
    let v := x 0 • (c - a) + (x 1 - 4 + 2 * x 0) • (b - a)
    have hv : v ∈ P.direction := P.direction.add_mem
      (P.direction.smul_mem _ (P.vsub_mem_direction hc ha))
      (P.direction.smul_mem _ (P.vsub_mem_direction hb ha))
    have hx : v + a = x := by
      have h₂ : x 2 = 9 - x 0 - x 1 := by
        calc
          _ = (x 0 + x 1 + x 2) - x 0 - x 1 := by ring
          _ = _ := by rw [hsum]
      funext i
      fin_cases i <;> simp [v, a, b, c, Pi.add_apply, smul_eq_mul, h₂] <;> ring
    rw [← hx]
    exact AffineSubspace.vadd_mem_of_mem_direction hv ha

private theorem level_box (x : V) (hx : x ∈ level) (i : Fin 3) : (x i).val < 8 := by
  have h := Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i
  obtain ⟨n, hn, he⟩ := mem_image.mp h
  have h8 := mem_range.mp hn
  rw [← he, ZMod.val_natCast_of_lt (show n < 101 by omega)]
  exact h8

private theorem level_norm (x : V) (hx : x ∈ level) : ∑ i, (x i).val ^ 2 = 41 :=
  (mem_filter.mp hx).2

example : level.card = 15 ∧ triple ∈ level.powersetCard 3 ∧
    ¬ Collinear K (triple : Set V) ∧ spanCount K level triple ≤ 16 ∧ spanCount K level triple = 12 := by
  have ht : triple ∈ level.powersetCard 3 := by
    apply mem_powersetCard.mpr
    constructor
    · simp only [triple, insert_subset_iff, singleton_subset_iff]
      decide
    · decide
  refine ⟨by decide, ht, not_collinear_of_digit_level (by decide) level_box level_norm ht,
    spanCount_le_16_of_digit_level (by decide) level_box level_norm ht, ?_⟩
  unfold spanCount
  trans (level.filter fun x => x 0 + x 1 + x 2 = 9).card
  · exact congrArg Finset.card (filter_congr fun x _ => mem_span x)
  · decide

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

/-- The three cyclic permutations of `(0,1,7)` have equal integer squared norm.
They lie on one modular line at a prime which already distinguishes all eight digits. -/
example :
    let a : Fin 3 → ZMod 43 := ![0, 1, 7]
    let b : Fin 3 → ZMod 43 := ![1, 7, 0]
    let c : Fin 3 → ZMod 43 := ![7, 0, 1]
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ x ∈ ({a, b, c} : Finset _), ∑ i, (x i).val ^ 2 = 50) ∧
      Collinear (ZMod 43) ({c, a, b} : Set _) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · exact collinear_insert_of_mem_affineSpan_pair
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨7, by decide⟩)

end Erdos530LevelSpanCheck
