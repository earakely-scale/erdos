import ErdosSwarm

/-! # Root-import checks for simultaneous concentration with a shared translation -/

namespace CheckTemplateConcentration

open Filter Finset ErdosSwarm.Erdos530DigitTuple ErdosSwarm.Erdos530ParabolaPreimage
  ErdosSwarm.Erdos530KernelDifferences ErdosSwarm.Erdos530TemplateConcentration
open scoped Pointwise Topology

private noncomputable local instance (r p : ℕ) [Fact p.Prime] : Fintype (PlaneMap r p) :=
  FunLike.fintype _

private theorem card_maps (r p : ℕ) [Fact p.Prime] :
    Fintype.card (PlaneMap r p) = p ^ (2 * r) := by
  let e : (Fin r → Plane p) ≃ PlaneMap r p := ((Pi.basisFun (ZMod p) (Fin r)).constr (ZMod p)).toEquiv
  rw [← Fintype.card_congr e]
  simp only [Plane, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card, pow_mul, sq]

private theorem card_map_shifts (r p : ℕ) [Fact p.Prime] :
    Fintype.card (PlaneMap r p × Plane p) = p ^ (2 * r + 2) := by
  rw [Fintype.card_prod, card_maps, pow_add]
  simp only [Plane, Fintype.card_prod, ZMod.card, sq]

private theorem map_fraction {r p : ℕ} [Fact p.Prime] (P : PlaneMap r p → Prop) [DecidablePred P] :
    ((univ.filter P).card : ℝ) / (p : ℝ) ^ (2 * r) = eventFraction P := by
  rw [eventFraction_eq_card, card_maps, Nat.cast_pow]

private theorem joint_fraction {r p : ℕ} [Fact p.Prime] (P : PlaneMap r p × Plane p → Prop)
    [DecidablePred P] : ((univ.filter P).card : ℝ) / (p : ℝ) ^ (2 * r + 2) = eventFraction P := by
  rw [eventFraction_eq_card, card_map_shifts, Nat.cast_pow]

-- Test membership by subtracting the same z from the image of each original row.
private def maximumByDifference {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (L : PlaneMap r p) (z : Plane p) (T : Finset (Plane p)) : ℕ :=
  ((X.filter fun x => L (modRow p x) - z ∈ T).image encodeRow).maxSidonSubsetCard

private theorem maximumByDifference_eq {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (L : PlaneMap r p) (z : Plane p) (T : Finset (Plane p)) :
    maximumByDifference X L z T = integerMaximum X L z T := by
  apply congrArg (fun Y : Finset (Fin r → Fin 8) => (Y.image encodeRow).maxSidonSubsetCard)
  apply filter_congr
  intro x _
  rw [mem_vadd_finset]
  constructor
  · intro hx
    exact ⟨L (modRow p x) - z, hx, by change z + (_ - z) = _; abel⟩
  · rintro ⟨y, hy, heq⟩
    simpa only [← heq, vadd_eq_add, add_sub_cancel_left] using hy

-- The finite inequality uses p^(2r+2) joint outcomes and p^(2r) maps for each common term.
example {r p K : ℕ} [Fact p.Prime] (hp : 14 < p) {η : ℝ} (hη : 0 < η)
    (X : Finset (Fin r → Fin 8)) (T : PlaneMap r p → Fin K → Finset (Plane p))
    (hs : ∀ L j, IsSidon (T L j : Set (Plane p))) (ht : ∀ L j, (T L j).card = p) :
    let A := X.image (modRow p)
    let c := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
    let D := fun L : PlaneMap r p => ((A - A).erase 0).filter fun d => L d = 0
    ((univ.filter fun u : PlaneMap r p × Plane p => ∃ j : Fin K,
      3 * η ≤ |(maximumByDifference X u.1 u.2 (T u.1 j) : ℝ) / p - c|).card : ℝ) /
        (p : ℝ) ^ (2 * r + 2) ≤
      (K : ℝ) * (p - 1 : ℝ) / (2 * (p : ℝ) ^ 2 * η ^ 2) +
        ((univ.filter fun L : PlaneMap r p => η ≤ |((A.image L).card : ℝ) / (p : ℝ) ^ 2 - c|).card : ℝ) /
          (p : ℝ) ^ (2 * r) +
        ((univ.filter fun L : PlaneMap r p => η ≤ ((D L).card : ℝ) / (2 * p)).card : ℝ) /
          (p : ℝ) ^ (2 * r) := by
  dsimp only
  rw [joint_fraction, map_fraction, map_fraction]
  simp only [maximumByDifference_eq]
  exact simultaneous_deviation_le hp hη X T hs ht _

example {r p : ℕ} [Fact p.Prime] {η : ℝ} (hη : 0 < η) (X : Finset (Fin r → Fin 8)) :
    let A := X.image (modRow p)
    ((univ.filter fun L : PlaneMap r p => η ≤
      ((((A - A).erase 0).filter fun d => L d = 0).card : ℝ) / (2 * p)).card : ℝ) / (p : ℝ) ^ (2 * r) ≤
      ((15 : ℝ) ^ r - 1) / (2 * (p : ℝ) ^ 3 * η) := by
  dsimp only
  rw [map_fraction]
  exact kernel_deviation_le X hη

example {r p : ℕ} [Fact p.Prime] (X : Finset (Fin r → Fin 8))
    (T : PlaneMap r p → Fin 0 → Finset (Plane p)) (a δ : ℝ) :
    eventFraction (fun u : PlaneMap r p × Plane p => ∃ j : Fin 0,
      δ ≤ |(maximumByDifference X u.1 u.2 (T u.1 j) : ℝ) / p - a|) = 0 := by
  simp [eventFraction_eq_card]

-- The same R handles every list up to the envelope and every selector of j after observing (L,z).
example (k : ℕ → ℕ) (hk : Tendsto (fun p : ℕ => (k p : ℝ) / p) atTop (𝓝 0))
    {B δ ε : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (p : ℕ) [Fact p.Prime] (X : Finset (Fin r → Fin 8)),
      8 ^ r ≤ (49 * r + 1) * X.card → (X.card : ℝ) / (p : ℝ) ^ 2 ≤ B →
      ∀ K ≤ k p, ∀ (T : PlaneMap r p → Fin K → Finset (Plane p)),
      (∀ L j, IsSidon (T L j : Set (Plane p))) → (∀ L j, (T L j).card = p) →
      let c := 1 - Real.exp (-((X.card : ℝ) / (p : ℝ) ^ 2))
      let bad := fun (u : PlaneMap r p × Plane p) (j : Fin K) =>
        δ ≤ |(maximumByDifference X u.1 u.2 (T u.1 j) : ℝ) / p - c|
      eventFraction (fun u => ∃ j, bad u j) < ε ∧
        ∀ choose : PlaneMap r p × Plane p → Fin K, eventFraction (fun u => bad u (choose u)) < ε := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_simultaneous_concentration k hk hB hδ hε)
  refine ⟨R, fun r hr p _ X hX hρ K hK T hs ht => ?_⟩
  dsimp only
  simp only [maximumByDifference_eq]
  have hall := hR r hr p X hX hρ K hK T hs ht
  refine ⟨hall, fun choose => ?_⟩
  exact (eventFraction_mono fun u hu => ⟨choose u, hu⟩).trans_lt hall

#print axioms eventFraction_eq_card
#print axioms eventFraction_mono
#print axioms abs_maximum_sub_hits_le_kernel
#print axioms kernel_deviation_le
#print axioms simultaneous_deviation_le
#print axioms eventually_simultaneous_concentration
#print axioms eventually_digit_difference_bound_lt
#print axioms mul_fraction_ge_le_expect_abs

end CheckTemplateConcentration
