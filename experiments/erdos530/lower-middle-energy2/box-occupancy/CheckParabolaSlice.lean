import ErdosSwarm

/-! # Root-import checks for the number of points on a random parabola -/

namespace CheckParabolaSlice

open Finset ErdosSwarm.Erdos530ParabolaSlice
open scoped BigOperators

section Field

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

-- The averages range over the entire plane of slope and intercept choices.
example (I : Finset (F × F)) (f : F → F) :
    (∑ s : F × F, ((graphSlice I f s).card : ℝ)) / (Fintype.card F : ℝ) ^ 2 =
      (I.card : ℝ) / Fintype.card F := by
  simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, sq] using
    expect_card_graphSlice I f

example (I : Finset (F × F)) (f : F → F) :
    let q : ℝ := Fintype.card F
    let j (x : F) : ℝ := (univ.filter fun y => (x, y) ∈ I).card
    let V := (𝔼 s : F × F, (((I.filter fun z => z.2 = f z.1 + s.1 * z.1 + s.2).card : ℝ) -
      (I.card : ℝ) / q) ^ 2)
    V = (∑ x, j x * (q - j x)) / q ^ 2 ∧ V ≤ q / 4 :=
  ⟨variance_card_graphSlice I f, variance_card_graphSlice_le I f⟩

example (f : F → F) :
    (𝔼 s, ((graphSlice ∅ f s).card : ℝ)) = 0 ∧
      (𝔼 s, ((graphSlice ∅ f s).card : ℝ) ^ 2) = 0 := by
  constructor
  · simpa using expect_card_graphSlice ∅ f
  · simpa [columnSize] using variance_card_graphSlice ∅ f

example (f : F → F) :
    (𝔼 s, ((graphSlice univ f s).card : ℝ)) = Fintype.card F ∧
      (𝔼 s, (((graphSlice univ f s).card : ℝ) - Fintype.card F) ^ 2) = 0 := by
  have hq : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · simpa [Fintype.card_prod, hq] using expect_card_graphSlice univ f
  · simpa [columnSize, Fintype.card_prod, hq] using variance_card_graphSlice univ f

end Field

private abbrev K := ZMod 3
private abbrev Plane := K × K
private def triangle : Finset Plane := univ.filter fun z => z.1.val + z.2.val ≤ 2

example :
    let count (n : ℕ) := (univ.filter fun s : Plane =>
      (graphSlice triangle (fun x => x ^ 2) s).card = n).card
    triangle.card = 6 ∧ count 1 = 2 ∧ count 2 = 5 ∧ count 3 = 2 := by decide +kernel

-- Direct counts over all nine parabolas, independent of the moment formulas.
example :
    (𝔼 s, ((graphSlice triangle (fun x => x ^ 2) s).card : ℝ)) = 2 ∧
      (𝔼 s, (((graphSlice triangle (fun x => x ^ 2) s).card : ℝ) - 2) ^ 2) = 4 / 9 := by
  have h₁ : (∑ s : Plane, (graphSlice triangle (fun x => x ^ 2) s).card) = 18 := by decide +kernel
  have h₂ : (∑ s : Plane, (((graphSlice triangle (fun x => x ^ 2) s).card : ℤ) - 2) ^ 2) = 4 := by
    decide +kernel
  have h₁' : (∑ s : Plane, ((graphSlice triangle (fun x => x ^ 2) s).card : ℝ)) = 18 := by
    exact_mod_cast h₁
  have h₂' : (∑ s : Plane, (((graphSlice triangle (fun x => x ^ 2) s).card : ℝ) - 2) ^ 2) = 4 := by
    exact_mod_cast h₂
  norm_num [Fintype.expect_eq_sum_div_card, Fintype.card_prod, ZMod.card, h₁', h₂']

-- A balanced binary plane set attains the bound q/4 for every profile.
private def binaryLine : Finset (ZMod 2 × ZMod 2) := {(0, 0), (1, 0)}

example (f : ZMod 2 → ZMod 2) :
    (𝔼 s, (((graphSlice binaryLine f s).card : ℝ) - 1) ^ 2) = 1 / 2 := by
  have hI : binaryLine.card = 2 := by decide
  have hj : ∀ x, columnSize binaryLine x = 1 := by decide +kernel
  have h := variance_card_graphSlice binaryLine f
  norm_num [hI, hj, ZMod.card] at h
  exact h

-- A noninjective source map hits exactly two points of this particular parabola.
private def reduceToLine (n : ℕ) : Plane := (n, 0)

example : 1 ∈ range 6 ∧ 4 ∈ range 6 ∧ reduceToLine 1 = reduceToLine 4 := by decide

example : ∃ S ⊆ range 6, IsSidon (S : Set ℕ) ∧
    S.image reduceToLine = {(1, 0), (2, 0)} ∧ Set.InjOn reduceToLine (S : Set ℕ) ∧ S.card = 2 := by
  have h2 : (2 : K) ≠ 0 := by decide
  obtain ⟨S, hS, hs, himg, hinj, hcard⟩ := exists_sidon_representatives_parabolaSlice h2
    (range 6) reduceToLine (fun a _ b _ c _ d _ e => by
      apply Prod.ext
      · change (a : K) + (b : K) = (c : K) + (d : K)
        exact_mod_cast congrArg (Nat.cast (R := K)) e
      · rfl) (0, 2)
  have hcurve :
      graphSlice ((range 6).image reduceToLine) (fun x => x ^ 2) (0, 2) =
        {(1, 0), (2, 0)} := by decide +kernel
  exact ⟨S, hS, hs, himg.trans hcurve, hinj, hcard.trans (hcurve ▸ by decide)⟩

#print axioms ErdosSwarm.Erdos530ParabolaSlice.expect_card_graphSlice
#print axioms ErdosSwarm.Erdos530ParabolaSlice.variance_card_graphSlice
#print axioms ErdosSwarm.Erdos530ParabolaSlice.variance_card_graphSlice_le
#print axioms ErdosSwarm.Erdos530ParabolaSlice.isSidon_parabolaSlice
#print axioms ErdosSwarm.Erdos530ParabolaSlice.exists_sidon_representatives_parabolaSlice

end CheckParabolaSlice
