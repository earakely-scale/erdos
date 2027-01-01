import ErdosSwarm.Erdos20Product

/-!
# Counting sunflower witnesses in a sample

Positions are distinct, but their values may coincide. Removing the first
position of each ordered witness leaves a sunflower-free family with each
value repeated fewer than k times.
-/

namespace ErdosSwarm.Erdos20

open Finset
open _root_.Erdos20 (f)
open scoped Classical

variable {α : Type} {m n k : ℕ}

/-- Equal pairwise intersections, including the case of a constant tuple. -/
def FlowerTuple (A : Fin k → Set α) : Prop :=
  ∃ R, ∀ i j, i ≠ j → A i ∩ A j = R

/-- Ordered tuples of distinct positions whose values have equal pairwise intersections. -/
noncomputable def sampleFlowers (k : ℕ) (A : Fin m → Set α) : Finset (Fin k ↪ Fin m) :=
  univ.filter fun e => FlowerTuple (A ∘ e)

private theorem residual_card_le (hn : 1 ≤ n) (hk : 2 ≤ k) (A : Fin m → Set α)
    (hu : ∀ i, (A i).ncard = n) (S : Finset (Fin m))
    (hs : ∀ e : Fin k ↪ Fin m, (∀ i, e i ∈ S) → ¬ FlowerTuple (A ∘ e)) :
    S.card ≤ (k - 1) * (f n k - 1) := by
  have fiber (B : Set α) : #{i ∈ S | A i = B} ≤ k - 1 := by
    by_contra! h
    let D := S.filter fun i => A i = B
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card ↥D by
        rw [Fintype.card_fin, Fintype.card_coe]
        unfold D
        omega)
    have mem (i) := mem_filter.mp (e i).property
    apply hs (e.trans (Function.Embedding.subtype (· ∈ D))) (fun i => (mem i).1)
    refine ⟨B, fun i j _ => ?_⟩
    change A (e i) ∩ A (e j) = B
    rw [(mem i).2, (mem j).2, Set.inter_self]
  have few : (S.image A).card < f n k := by
    apply (lt_f_iff_exists_sunflower_free hn hk).mpr
    refine ⟨α, ↑(S.image A), ?_, (Set.ncard_coe_finset _).ge, ?_⟩
    · intro B hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      exact hu i
    rintro ⟨T, hT, hc, R, hR⟩
    let := (Set.finite_of_ncard_pos (show 0 < T.ncard by omega)).fintype
    let b := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard T).trans hc)).symm
    have lift (i : Fin k) : ∃ j ∈ S, A j = (b i).val := mem_image.mp (hT (b i).property)
    choose e he eq using lift
    have inj : Function.Injective e := fun i j hij =>
      b.injective (Subtype.ext ((eq i).symm.trans ((congrArg A hij).trans (eq j))))
    apply hs ⟨e, inj⟩ he
    refine ⟨R, fun i j hij => ?_⟩
    change A (e i) ∩ A (e j) = R
    rw [eq, eq]
    exact hR (b i).property (b j).property (fun h => hij (b.injective (Subtype.ext h)))
  calc
    S.card = ∑ B ∈ S.image A, #{i ∈ S | A i = B} :=
      card_eq_sum_card_fiberwise (fun _ hi => mem_image_of_mem A hi)
    _ ≤ ∑ _B ∈ S.image A, (k - 1) := sum_le_sum fun B _ => fiber B
    _ = (k - 1) * (S.image A).card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A deletion bound for sampling with replacement. -/
theorem sample_card_le (hn : 1 ≤ n) (hk : 2 ≤ k) (A : Fin m → Set α)
    (hu : ∀ i, (A i).ncard = n) :
    m ≤ (k - 1) * (f n k - 1) + (sampleFlowers k A).card := by
  let j : Fin k := ⟨0, by omega⟩
  let D := (sampleFlowers k A).image fun e => e j
  have h := residual_card_le hn hk A hu (univ \ D) (by
    intro e he hf
    exact (mem_sdiff.mp (he j)).2 (mem_image_of_mem (fun u : Fin k ↪ Fin m => u j)
      (show e ∈ sampleFlowers k A from mem_filter.mpr ⟨mem_univ _, hf⟩)))
  have eq := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_univ, Fintype.card_fin] at eq
  exact eq.ge.trans (Nat.add_le_add h (show D.card ≤ (sampleFlowers k A).card from card_image_le))

end ErdosSwarm.Erdos20
