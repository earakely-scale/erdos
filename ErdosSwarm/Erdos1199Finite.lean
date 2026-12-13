import ErdosSwarm.Erdos1199Hindman

/-!
# Erdős #1199: the finite version holds

FC's `erdos_1199` (open) asks whether every 2-colouring of `ℕ` has an infinite `A` with `A + A`
monochromatic, and `ErdosSwarm.Erdos1199.three` (Hindman) shows that some 3-colouring blocks
every infinite `A`. The block needs `A` to be infinite: for every finite colouring and every `m`
there is an `m`-element `A` with `A + A` monochromatic (`exists_finset_mono_sumset`).

Proof. Apply van der Waerden (Mathlib's `Combinatorics.exists_mono_homothetic_copy`) to
`n ↦ color (2 n)` with `S = range (2 m)`. It gives `a > 0` and `b` such that
`color (2 (a s + b))` is constant for `s < 2 m`. Take `A = {b + 2 a i : i < m}`. Then
`(b + 2 a i) + (b + 2 a j) = 2 (a (i + j) + b)` with `i + j < 2 m`, so `A + A` lies in that
monochromatic set, and `#A = m` because `i ↦ b + 2 a i` is injective for `a > 0`.
-/

namespace ErdosSwarm.Erdos1199

open Pointwise

/-- **Finite version of Erdős #1199**: for every finite colouring of `ℕ` and every `m`, some
`m`-element set `A` has `A + A` monochromatic (van der Waerden on the even numbers). -/
theorem exists_finset_mono_sumset {κ : Type*} [Finite κ] (color : ℕ → κ) (m : ℕ) :
    ∃ A : Finset ℕ, A.card = m ∧
      ∀ n ∈ ((A : Set ℕ) + A), ∀ n' ∈ ((A : Set ℕ) + A), color n = color n' := by
  obtain ⟨a, ha, b, c, hc⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range (2 * m)) (fun n => color (2 * n))
  refine ⟨(Finset.range m).image (fun i => b + 2 * a * i), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    intro i j hij
    have h : 2 * a * i = 2 * a * j := by simpa using hij
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · have key : ∀ n ∈ (((Finset.range m).image (fun i => b + 2 * a * i) : Finset ℕ) : Set ℕ) +
        (((Finset.range m).image (fun i => b + 2 * a * i) : Finset ℕ) : Set ℕ), color n = c := by
      rintro n ⟨x, hx, y, hy, rfl⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      have h := hc (i + j) (Finset.mem_range.2 (by omega))
      simp only [smul_eq_mul] at h
      rw [← h]
      congr 1
      ring
    intro n hn n' hn'
    rw [key n hn, key n' hn']

end ErdosSwarm.Erdos1199
