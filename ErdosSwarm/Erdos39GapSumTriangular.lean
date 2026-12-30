import ErdosSwarm.Erdos329
import Mathlib.Data.Nat.Nth

/-!
# Sums of consecutive gaps in infinite Sidon sets (Erdős Problem 39)

The gaps between consecutive elements of an infinite Sidon set are distinct positive integers, so
any `k` consecutive gaps add up to at least `1 + 2 + ... + k = k (k + 1) / 2`.
-/

namespace ErdosSwarm.Erdos39

open Finset

/-- A finite set of positive integers has sum at least `1 + 2 + ... + #s`. -/
private lemma card_mul_succ_le_two_mul_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    s.card * (s.card + 1) ≤ 2 * ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => (hm m h).false
    have hcard : s.card + 1 ≤ m := by
      have hsub : s ⊆ Ioo 0 m := fun x hx =>
        mem_Ioo.2 ⟨hs x (mem_insert_of_mem hx), hm x hx⟩
      have h := card_le_card hsub
      have hpos := hs m (mem_insert_self m s)
      rw [Nat.card_Ioo] at h
      omega
    have h := ih fun x hx => hs x (mem_insert_of_mem hx)
    rw [card_insert_of_notMem hms, sum_insert hms]
    nlinarith

/-- Any `k` consecutive gaps of an infinite Sidon set add up to at least `k (k + 1) / 2`. -/
theorem mul_succ_le_two_mul_nth_add_sub_nth_of_isSidon {A : Set ℕ} (hA : IsSidon A)
    (hi : A.Infinite) (n k : ℕ) :
    k * (k + 1) ≤ 2 * (Nat.nth (· ∈ A) (n + k) - Nat.nth (· ∈ A) n) := by
  let a := Nat.nth (· ∈ A)
  have hmono : StrictMono a := Nat.nth_strictMono hi
  have hmem : ∀ i, a i ∈ A := Nat.nth_mem_of_infinite hi
  let g : ℕ → ℕ := fun i => a (n + (i + 1)) - a (n + i)
  have hlt : ∀ i, a (n + i) < a (n + (i + 1)) := fun i => hmono (by omega)
  have hinj : Function.Injective g := by
    intro i j hij
    have h1 := hlt i
    have h2 := hlt j
    have hsum : a (n + (i + 1)) + a (n + j) = a (n + (j + 1)) + a (n + i) := by
      simp only [g] at hij
      omega
    rcases hA _ (hmem _) _ (hmem _) _ (hmem _) _ (hmem _) hsum with h | h
    · have := hmono.injective h.2
      omega
    · exact (h1.ne' h.1).elim
  have h := card_mul_succ_le_two_mul_sum ((range k).image g) fun x hx => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact Nat.sub_pos_of_lt (hlt i)
  rw [card_image_of_injective _ hinj, card_range, sum_image hinj.injOn] at h
  have htel : ∑ i ∈ range k, g i = a (n + k) - a n :=
    sum_range_tsub (f := fun i => a (n + i)) (hmono.monotone.comp fun _ _ h => by omega) k
  rwa [htel] at h

end ErdosSwarm.Erdos39
