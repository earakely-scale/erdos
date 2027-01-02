import ErdosSwarm

/-! Check the probability formulation, diagonal contribution and the two-petal endpoint. -/

open Finset ErdosSwarm.Erdos20
open _root_.Erdos20 (f)
open scoped Classical

variable {I α : Type} [Fintype I] {n k C : ℕ}

example (A : I → Set α) (w : I → ℝ) :
    flowerMass k (fun i : I × I => Set.sumEquiv.symm (A i.1, A i.2))
      (fun i => w i.1 * w i.2) = flowerMass k A w ^ 2 :=
  flowerMass_square A w k

example (hn : 1 ≤ n) (hk : 2 ≤ k) {F : Set (Set α)} [Fintype F]
    (hu : ∀ A ∈ F, A.ncard = n) (hf : ¬ ∃ S ⊆ F, S.ncard = k ∧ IsSunflower S)
    (w : F → ℝ) : flowerMass k Subtype.val w = ∑ A, w A ^ k :=
  flowerMass_of_free hn hk hu hf w

example (hk : 2 ≤ k) (hC : 1 ≤ C) :
    (∀ n ≥ 1, f n k ≤ C ^ n + 1) ↔
    ∀ n ≥ 1, ∀ (J β : Type) [Fintype J] (A : J → Set β), (∀ i, (A i).ncard = n) →
      ∀ w : J → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        1 ≤ ((C : ℝ) ^ n) ^ (k - 1) *
          ∑ x : Fin k → J, if ∃ R, ∀ i j, i ≠ j → A (x i) ∩ A (x j) = R
            then ∏ i, w (x i) else 0 :=
  f_le_pow_add_one_iff_density hk hC

example : FlowerDensity 2 1 := by
  apply (f_le_pow_add_one_iff_density le_rfl le_rfl).mp
  intro d _
  rw [one_pow]
  apply Nat.sInf_le
  intro β F h
  obtain ⟨A, B, ne, sub⟩ := (Set.one_lt_ncard_iff_nontrivial_and_finite.mp h.2).1.pair_subset
  exact ⟨{A, B}, sub, Set.ncard_pair ne, A ∩ B,
    Set.pairwise_pair.mpr fun _ => ⟨rfl, Set.inter_comm B A⟩⟩

example : (type_of% @_root_.Erdos20.erdos_20) ↔
    ∀ k ≥ 2, ∃ C : ℕ, 1 ≤ C ∧ FlowerDensity k C :=
  erdos_20_iff_density

#print axioms ErdosSwarm.Erdos20.flowerMass_square
#print axioms ErdosSwarm.Erdos20.density_of_f_le
#print axioms ErdosSwarm.Erdos20.flowerMass_of_free
#print axioms ErdosSwarm.Erdos20.f_le_pow_add_one_iff_density
#print axioms ErdosSwarm.Erdos20.erdos_20_iff_density
