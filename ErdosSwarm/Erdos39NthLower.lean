import ErdosSwarm.Erdos329
import Mathlib.Data.Nat.Nth

/-!
# Erdős #39: the `n`-th element of an infinite Sidon set is at least `n² / 4`

List an infinite Sidon set `A ⊆ ℕ` increasingly, counting from `0`. The `n` elements with indices
`1, …, n` are positive and at most the `n`-th one, so the counting bound `Erdos329.sidon_card_sq`
gives `n² ≤ 4 · Nat.nth (· ∈ A) n`.
-/

namespace ErdosSwarm.Erdos39

theorem sq_le_four_mul_nth_of_isSidon {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite) (n : ℕ) :
    n ^ 2 ≤ 4 * Nat.nth (· ∈ A) n := by
  classical
  have hmono : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono hi
  let F : Finset ℕ := (Finset.Icc 1 n).image (Nat.nth (· ∈ A))
  have hcard : F.card = n := by
    rw [Finset.card_image_of_injective _ hmono.injective, Nat.card_Icc, Nat.add_sub_cancel]
  have hFS : IsSidon (F : Set ℕ) := Set.IsSidon.subset hA <| by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.nth_mem_of_infinite hi i
  have hFN : ∀ x ∈ F, x ∈ Finset.Icc 1 (Nat.nth (· ∈ A) n) := by
    intro x hx
    obtain ⟨i, hin, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_Icc] at hin
    have h0 : Nat.nth (· ∈ A) 0 < Nat.nth (· ∈ A) i := hmono (by omega)
    exact Finset.mem_Icc.mpr ⟨by omega, hmono.monotone hin.2⟩
  have h := Erdos329.sidon_card_sq hFS hFN
  rw [hcard] at h
  nlinarith [h]

end ErdosSwarm.Erdos39
