import ErdosSwarm.Erdos20Packing
import ErdosSwarm.Erdos20RankTwoExact

/-!
# Degrees in four-petal-free triple families

Erasing a point from each triple through it leaves a family of pairs
with no four-petal sunflower. Apply the rank-two threshold and count
incidences. In particular eight points support at most 26 triples.
-/

namespace ErdosSwarm.Erdos20.Pack

open Finset
open _root_.Erdos20 (f)

variable {I α : Type} [Fintype I] [DecidableEq α] {A : I → Finset α}

theorem triple_degree_le_ten (inj : Function.Injective A) (size : ∀ i, (A i).card = 3)
    (free : ∀ S, Flower A S → S.card < 4) (x : α) :
    (univ.filter fun i => x ∈ A i).card ≤ 10 := by
  classical
  let U := univ.filter fun i => x ∈ A i
  let B := fun i : U => (A i.val).erase x
  have mem (i : U) : x ∈ A i.val := (mem_filter.mp i.property).2
  have pack : Pack 4 (Fintype.card U) 2 (Fintype.card U) := by
    refine ⟨α, U, inferInstance, B, rfl, ?_, ?_, ?_, fun S _ => S.card_le_univ⟩
    · intro i j eq
      apply Subtype.ext
      apply inj
      rw [← insert_erase (mem i), ← insert_erase (mem j)]
      exact congrArg (insert x) eq
    · intro i
      simp only [B, card_erase_of_mem (mem i), size]
    · intro S h
      rw [← card_image_of_injective S Subtype.val_injective]
      apply free
      intro y i hi j hj ne yi yj l hl
      obtain ⟨i,hsi,rfl⟩ := mem_image.mp hi
      obtain ⟨j,hsj,rfl⟩ := mem_image.mp hj
      obtain ⟨l,hsl,rfl⟩ := mem_image.mp hl
      by_cases eq : y = x
      · exact eq.symm ▸ mem l
      exact (mem_erase.mp (h y i hsi j hsj (fun e => ne (congrArg Subtype.val e))
        (mem_erase.mpr ⟨eq, yi⟩) (mem_erase.mpr ⟨eq, yj⟩) l hsl)).2
  have h := pack.lt_f (by decide) (by decide)
  have two : f 2 4 = 11 := f_two_succ 3 (by decide)
  rw [Fintype.card_coe, two] at h
  exact Nat.le_of_lt_succ h

theorem triple_incidence_bound [Fintype α] (inj : Function.Injective A)
    (size : ∀ i, (A i).card = 3) (free : ∀ S, Flower A S → S.card < 4) :
    3 * Fintype.card I ≤ 10 * Fintype.card α := by
  classical
  calc
    _ = ∑ i, (A i).card := by simp [size, mul_comm]
    _ = ∑ i, ∑ x : α, if x ∈ A i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      simp
    _ = ∑ x : α, (univ.filter fun i => x ∈ A i).card := by
      rw [sum_comm]
      simp
    _ ≤ ∑ _ : α, 10 := sum_le_sum fun x _ => triple_degree_le_ten inj size free x
    _ = _ := by simp [mul_comm]

theorem triples_le_twenty_six [Fintype α] (small : Fintype.card α ≤ 8)
    (inj : Function.Injective A) (size : ∀ i, (A i).card = 3)
    (free : ∀ S, Flower A S → S.card < 4) : Fintype.card I ≤ 26 := by
  have := triple_incidence_bound inj size free
  omega

end ErdosSwarm.Erdos20.Pack
