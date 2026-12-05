import ErdosSwarm

/-! # The integer maximum over the full preimage of the sampled graph -/

namespace CheckParabolaPreimage

open Filter Finset ErdosSwarm.Erdos530DigitTuple ErdosSwarm.Erdos530ParabolaSlice
  ErdosSwarm.Erdos530ParabolaConcentration ErdosSwarm.Erdos530ParabolaPreimage
open scoped BigOperators Pointwise Topology

private abbrev Maps (r p : ℕ) [Fact p.Prime] :=
  (Fin r → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p

private noncomputable local instance (r p : ℕ) [Fact p.Prime] : Fintype (Maps r p) := FunLike.fintype _

private theorem card_samples (r p : ℕ) [Fact p.Prime] :
    Fintype.card (ParabolaSample r p) = p ^ (2 * r + 2) := by
  let e : (Fin r → ZMod p × ZMod p) ≃ Maps r p :=
    ((Pi.basisFun (ZMod p) (Fin r)).constr (ZMod p)).toEquiv
  rw [Fintype.card_prod, ← Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_add, pow_mul, sq]

-- Test the equation for each source row, keeping every row that passes it.
private def preimageByEquation {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : Finset ℤ :=
  (X.filter fun x => let z := u.1 (modRow p x)
                     z.2 = z.1 ^ 2 + u.2.1 * z.1 + u.2.2).image encodeRow

private theorem preimageByEquation_eq {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (u : ParabolaSample r p) : preimageByEquation X u = integerPreimage X u := by
  apply congrArg (Finset.image encodeRow)
  apply filter_congr
  intro x hx
  simp only [projectedSlice, graphSlice, mem_filter]
  exact ⟨fun heq => ⟨mem_image_of_mem u.1 (mem_image_of_mem _ hx), heq⟩, And.right⟩

example {r p : ℕ} [Fact p.Prime] (hp : 14 < p) (X : Finset (Fin r → Fin 8)) (u : ParabolaSample r p) :
    let A := X.image (modRow p)
    let D := ((A - A).erase 0).filter fun d => u.1 d = 0
    let H := (projectedSlice X u).card
    let M := (preimageByEquation X u).maxSidonSubsetCard
    (0 : ℝ) ≤ (M : ℝ) - H ∧ (M : ℝ) - H ≤ (D.card : ℝ) / 2 := by
  dsimp only
  rw [preimageByEquation_eq]
  obtain ⟨hlo, hhi⟩ := preimage_comparison hp X u
  refine ⟨sub_nonneg.mpr (by exact_mod_cast hlo), (le_div_iff₀ (by norm_num)).2 ?_⟩
  rw [← Nat.cast_sub hlo, mul_comm]
  exact_mod_cast hhi

example {r p : ℕ} [Fact p.Prime] (hp : 14 < p) (X : Finset (Fin r → Fin 8)) :
    (∑ u : ParabolaSample r p,
      (((preimageByEquation X u).maxSidonSubsetCard : ℝ) - (projectedSlice X u).card)) /
      (p : ℝ) ^ (2 * r + 2) ≤ ((15 : ℝ) ^ r - 1) / (2 * (p : ℝ) ^ 2) := by
  simp only [preimageByEquation_eq]
  have h := expect_preimage_excess_le hp X
  rw [Fintype.expect_eq_sum_div_card, card_samples, Nat.cast_pow] at h
  exact h

-- A single R works for the L¹ and probability errors of both quantities.
example {B ε δ : ℝ} (hB : 0 < B) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
        let M := fun u : ParabolaSample r p => (preimageByEquation X u).maxSidonSubsetCard
        let H := fun u : ParabolaSample r p => (projectedSlice X u).card
        let g := fun u => ((M u : ℝ) - H u) / p
        let e := fun u => (M u : ℝ) / p - (1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2)))
        (𝔼 u, |g u|) < ε ∧ ((univ.filter fun u => δ ≤ |g u|).card : ℝ) / (p : ℝ) ^ (2 * r + 2) < ε ∧
        (𝔼 u, |e u|) < ε ∧ ((univ.filter fun u => δ ≤ |e u|).card : ℝ) / (p : ℝ) ^ (2 * r + 2) < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_preimage_concentration hB hε hδ)
  refine ⟨R, fun r hr p _ X hX hρ => ?_⟩
  have h := hR r hr p X hX hρ
  dsimp only [preimageFraction, sliceFraction] at h
  rw [card_samples, Nat.cast_pow] at h
  simpa only [preimageByEquation_eq, sub_div] using h

-- The target Sidon set can be chosen after viewing each map.
example {r p : ℕ → ℕ} [∀ i, Fact (p i).Prime]
    (A : ∀ i, Finset (Fin (r i) → ZMod (p i)))
    (T : ∀ i, Maps (r i) (p i) → Finset (ZMod (p i) × ZMod (p i)))
    (hT : ∀ i L, IsSidon (↑(T i L) : Set (ZMod (p i) × ZMod (p i))))
    (hd : Tendsto (fun i => ((((A i - A i).erase 0).card : ℝ) / (p i : ℝ) ^ 3)) atTop (𝓝 0)) :
    (Tendsto (fun i => 𝔼 L, |planeExcess (A i) L (T i L)|) atTop (𝓝 0)) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (fun i => ((univ.filter fun L => δ ≤ |planeExcess (A i) L (T i L)|).card : ℝ) /
        Fintype.card (Maps (r i) (p i))) atTop (𝓝 0) := by
  exact tendsto_planeExcess_of_sparse_differences (fun i => ZMod (p i)) (fun i => Fin (r i) → ZMod (p i))
    A T (fun i L => Set.IsSidon.subset (hT i L) inter_subset_right) (by simpa only [ZMod.card] using hd)

-- At p = 13, two legal digits can already sum to the field zero.
example :
    let a : Fin 1 → Fin 8 := fun _ => 7
    let b : Fin 1 → Fin 8 := fun _ => 6
    let z : Fin 1 → Fin 8 := fun _ => 0
    modRow 13 a + modRow 13 b = modRow 13 z + modRow 13 z ∧
      encodeRow a + encodeRow b ≠ encodeRow z + encodeRow z := by decide +kernel

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev K := ZMod 17
private def triangle : Finset (Fin 2 → Fin 8) :=
  {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0]}

-- L(x,y) = (x,0) and the graph y = x² - x retain both columns x = 0,1.
private def horizontal : Maps 2 17 := (LinearMap.proj (R := K) (φ := fun _ : Fin 2 => K) 0).prod 0

example :
    let u : ParabolaSample 2 17 := (horizontal, (-1, 0))
    integerPreimage triangle u = {0, 1, 16, 17, 32} ∧
      (projectedSlice triangle u).card = 2 ∧ (integerPreimage triangle u).maxSidonSubsetCard = 4 := by
  decide +kernel

-- For the zero map, the graph through the origin retains the whole triangle.
example :
    let u : ParabolaSample 2 17 := (0, (0, 0))
    (projectedSlice triangle u).card = 1 ∧ (integerPreimage triangle u).maxSidonSubsetCard = 4 := by
  decide +kernel

#print axioms modRow_add_eq_iff
#print axioms maxSidonSubsetCard_encodeRow_eq
#print axioms occupied_le_maxSidonSubsetCard
#print axioms preimage_comparison
#print axioms card_nonzero_digit_differences_le
#print axioms expect_preimage_excess_le
#print axioms expect_abs_planeExcess_le
#print axioms tendsto_planeExcess_of_sparse_differences
#print axioms eventually_preimage_concentration

end CheckParabolaPreimage
