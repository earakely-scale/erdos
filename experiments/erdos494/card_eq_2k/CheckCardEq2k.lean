import ErdosSwarm

/-!
# Check: Erdős #494, a `2k`-set is not determined by its `k`-sums (Tao); the product version

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos494/card_eq_2k/CheckCardEq2k.lean`
-/

open Complex Finset

-- The FC statements, taken verbatim by `type_of%`.
example : type_of% @_root_.Erdos494.erdos_494.variants.card_eq_2k :=
  ErdosSwarm.Results.erdos_494_variants_card_eq_2k

example : type_of% @_root_.Erdos494.erdos_494.variants.product :=
  ErdosSwarm.Results.erdos_494_variants_product

-- The same statements, written out as in FC 494.lean.
example : ∀ k > 2, ¬Erdos494.Erdos494Unique k (2 * k) :=
  ErdosSwarm.Results.erdos_494_variants_card_eq_2k

example : ∃ (A B : Finset ℂ), 3 < A.card ∧ A.card = B.card ∧ (0 : ℂ) ∉ A ∧ (0 : ℂ) ∉ B ∧
    Erdos494.prodMultiset A 3 = Erdos494.prodMultiset B 3 ∧ A ≠ B :=
  ErdosSwarm.Results.erdos_494_variants_product

-- The definitions, unfolded.
example (k card : ℕ) : Erdos494.Erdos494Unique k card ↔
    ∀ A B : Finset ℂ, A.card = card → B.card = card →
      Erdos494.sumMultiset A k = Erdos494.sumMultiset B k → A = B := Iff.rfl

example (A : Finset ℂ) (k : ℕ) :
    Erdos494.sumMultiset A k = (A.powersetCard k).val.map fun s => s.sum id := rfl

example (A : Finset ℂ) (k : ℕ) :
    Erdos494.prodMultiset A k = (A.powersetCard k).val.map fun s => s.prod id := rfl

-- The key step: a zero-sum `2k`-set and its negative have the same `k`-sums.
example (A : Finset ℂ) (k : ℕ) (hA : A.card = 2 * k) (hs : A.sum id = 0) :
    Erdos494.sumMultiset A k = Erdos494.sumMultiset (A.map (Equiv.neg ℂ).toEmbedding) k :=
  ErdosSwarm.Erdos494.sumMultiset_neg A k hA hs

-- The witness at `k = 3`: `A = {-15, 1, 2, 3, 4, 5}`, with 6 elements and sum 0.
example : ErdosSwarm.Erdos494.total 3 = 15 := by decide

example : ErdosSwarm.Erdos494.taoSet 3 = {-15, 1, 2, 3, 4, 5} := by
  rw [ErdosSwarm.Erdos494.taoSet, ErdosSwarm.Erdos494.pos,
    show ErdosSwarm.Erdos494.total 3 = 15 by decide, show 2 * 3 - 1 = 5 from rfl,
    show range 5 = {0, 1, 2, 3, 4} by decide]
  simp only [image_insert, image_singleton]
  norm_num

example : (ErdosSwarm.Erdos494.taoSet 3).card = 6 ∧ (ErdosSwarm.Erdos494.taoSet 3).sum id = 0 :=
  ⟨ErdosSwarm.Erdos494.card_taoSet (by norm_num), ErdosSwarm.Erdos494.sum_taoSet 3⟩

example : (1 : ℂ) ∈ ErdosSwarm.Erdos494.taoSet 3 ∧ (-1 : ℂ) ∉ ErdosSwarm.Erdos494.taoSet 3 :=
  ⟨ErdosSwarm.Erdos494.one_mem_taoSet (by norm_num),
    ErdosSwarm.Erdos494.neg_one_notMem_taoSet (by norm_num)⟩

-- The product example: `ζ = e^{2πi/6}` is a primitive sixth root of unity, and
-- `A = {1, ζ, ζ², ζ⁴}`, `B = {1, ζ², ζ³, ζ⁴}`.
example : IsPrimitiveRoot (exp (2 * Real.pi * I / 6)) 6 :=
  ErdosSwarm.Erdos494.isPrimitiveRoot_zeta6

example : ErdosSwarm.Erdos494.prodA =
    {1, ErdosSwarm.Erdos494.zeta6, ErdosSwarm.Erdos494.zeta6 ^ 2,
      ErdosSwarm.Erdos494.zeta6 ^ 4} := by
  have h (i : Fin 6) : ErdosSwarm.Erdos494.zpow6 i = ErdosSwarm.Erdos494.zeta6 ^ (i : ℕ) := rfl
  simp only [ErdosSwarm.Erdos494.prodA, map_insert, map_singleton, h]
  simp

example : ErdosSwarm.Erdos494.prodB =
    {1, ErdosSwarm.Erdos494.zeta6 ^ 2, ErdosSwarm.Erdos494.zeta6 ^ 3,
      ErdosSwarm.Erdos494.zeta6 ^ 4} := by
  have h (i : Fin 6) : ErdosSwarm.Erdos494.zpow6 i = ErdosSwarm.Erdos494.zeta6 ^ (i : ℕ) := rfl
  simp only [ErdosSwarm.Erdos494.prodB, map_insert, map_singleton, h]
  simp

-- In exponents mod 6, both triple-products are `{0, 1, 3, 5}` (that is, `1, ζ, ζ³, ζ⁵`).
example : ((({0, 1, 2, 4} : Finset (Fin 6)).powersetCard 3).val.map
    fun t : Finset (Fin 6) => (∑ i ∈ t, (i : ℕ)) % 6) = {3, 5, 1, 0} := by decide

example : ((({0, 2, 3, 4} : Finset (Fin 6)).powersetCard 3).val.map
    fun t : Finset (Fin 6) => (∑ i ∈ t, (i : ℕ)) % 6) = {5, 0, 1, 3} := by decide

#print axioms ErdosSwarm.Results.erdos_494_variants_card_eq_2k
#print axioms ErdosSwarm.Results.erdos_494_variants_product
