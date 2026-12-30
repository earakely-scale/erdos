import ErdosSwarm.Erdos30Search
import Mathlib.Data.Nat.Nth

/-!
# Sidon sets in arbitrary windows (Erdős Problems 30 and 39)

`h N` is defined with Sidon subsets of `[1, N]`. Translating a set keeps it Sidon, so `h N` is also
the largest size of a Sidon set in any window of `N` consecutive naturals. Exact values of `h`
therefore bound the distances between elements of an infinite Sidon set: `h 25 = 6` shows that seven
consecutive elements span a distance of at least `25`, while counting differences gives only `21`.

This is a supporting lemma. It does not bear on the open question of either problem.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- The image of a Sidon set is Sidon if the map only shifts its elements: `f x + c = x + d`. -/
private lemma isSidon_image_shift {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {f : ℕ → ℕ} {c d : ℕ}
    (hf : ∀ x ∈ S, f x + c = x + d) :
    IsSidon ((S.image f : Finset ℕ) : Set ℕ) ∧ (S.image f).card = S.card := by
  constructor
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ he
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi₂)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj₂)
    have h1 := hf _ hx₁
    have h2 := hf _ hy₁
    have h3 := hf _ hx₂
    have h4 := hf _ hy₂
    rcases hS x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · refine Finset.card_image_of_injOn fun x hx y hy he => ?_
    have h1 := hf x hx
    have h2 := hf y hy
    omega

/-- `h N` is at least `k` exactly if the window `[a, a + N)` contains a Sidon set of `k` elements.
The start `a` of the window does not matter. -/
theorem le_h_iff_exists_window (a N k : ℕ) :
    k ≤ h N ↔ ∃ S ⊆ Finset.Ico a (a + N), IsSidon (S : Set ℕ) ∧ S.card = k := by
  constructor
  · intro hk
    obtain ⟨F, hF, hS, hc⟩ := exists_eq_h N
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (hk.trans_eq hc.symm)
    have hr : ∀ x ∈ T, 1 ≤ x ∧ x ≤ N := fun x hx => Finset.mem_Icc.1 (hF (hT hx))
    have hTS : IsSidon (T : Set ℕ) := fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ =>
      hS i₁ (hT hi₁) j₁ (hT hj₁) i₂ (hT hi₂) j₂ (hT hj₂)
    obtain ⟨h1, h2⟩ := isSidon_image_shift (f := fun x => x + a - 1) (c := 1) (d := a) hTS
      fun x hx => by have := hr x hx; omega
    refine ⟨_, fun y hy => ?_, h1, h2.trans hTc⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := hr x hx
    rw [Finset.mem_Ico]
    omega
  · rintro ⟨S, hSa, hS, rfl⟩
    have hr : ∀ x ∈ S, a ≤ x ∧ x < a + N := fun x hx => Finset.mem_Ico.1 (hSa hx)
    obtain ⟨h1, h2⟩ := isSidon_image_shift (f := fun x => x + 1 - a) (c := a) (d := 1) hS
      fun x hx => by have := hr x hx; omega
    rw [← h2]
    refine card_le_h h1 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := hr x hx
    rw [Finset.mem_Icc]
    omega

/-- The `k + 1` elements with indices `n, ..., n + k` of an infinite Sidon set fit in a window whose
length is their distance plus one. -/
theorem lt_h_nth_sub_nth {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite) (n k : ℕ) :
    k < h (Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n + 1) := by
  have hm : StrictMono (Nat.nth (· ∈ A)) := Nat.nth_strictMono hi
  have hmem : ∀ i, Nat.nth (· ∈ A) i ∈ A := Nat.nth_mem_of_infinite hi
  refine Nat.lt_of_succ_le ((le_h_iff_exists_window (Nat.nth (· ∈ A) n) _ _).2
    ⟨(Finset.Icc n (n + k)).image (Nat.nth (· ∈ A)), fun y hy => ?_, ?_, ?_⟩)
  · obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi'
    have h3 := hm.monotone h1
    have h4 := hm.monotone h2
    rw [Finset.mem_Ico]
    omega
  · have hsub : ∀ x ∈ (((Finset.Icc n (n + k)).image (Nat.nth (· ∈ A)) : Finset ℕ) : Set ℕ),
        x ∈ A := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hmem i
    exact fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ =>
      hA i₁ (hsub _ hi₁) j₁ (hsub _ hj₁) i₂ (hsub _ hi₂) j₂ (hsub _ hj₂)
  · rw [Finset.card_image_of_injective _ hm.injective, Nat.card_Icc]
    omega

/-- Seven consecutive elements of an infinite Sidon set span a distance of at least `25`. -/
theorem twentyFive_le_nth_add_six_sub_nth {A : Set ℕ} (hA : IsSidon A) (hi : A.Infinite) (n : ℕ) :
    25 ≤ Nat.nth (· ∈ A) (n + 6) - Nat.nth (· ∈ A) n := by
  by_contra hlt
  have h1 := lt_h_nth_sub_nth hA hi n 6
  have h2 := h_mono (show Nat.nth (· ∈ A) (n + 6) - Nat.nth (· ∈ A) n + 1 ≤ 25 by omega)
  have h3 : h 25 = 6 := h_eq_six_of_le_twentyFive (by norm_num) le_rfl
  omega

end ErdosSwarm.Erdos30
