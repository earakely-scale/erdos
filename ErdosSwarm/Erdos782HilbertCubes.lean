import FormalConjectures.ErdosProblems.«782»

/-!
# Erdős #782 (ii): Hilbert cubes of dimension 3 in the squares

FC's `erdos_782.parts.ii` (open) asks for Hilbert cubes `a + {0, b₁} + ⋯ + {0, b_d}` of every
dimension `d` with all points square and every `b_i ≠ 0`. This file settles the dimensions
`d ≤ 3`, with explicit witnesses.

* `hilbertCube_four_squares`: `4 + {0, 4485} + {0, 7392} + {0, 20160}` lies in the squares.
  Its eight points are `2², 67², 86², 142², 109², 157², 166², 179²`. The generators are distinct
  and positive, and `a₀ = 4 ≥ 0`, which are the side conditions in FC's
  `erdos_782.variants.dietmann_elsholtz`.
* `exists_hilbertCube_three`: such a cube exists in dimension 3.
* `hilbertCube_subset_of_castLE`: dropping generators keeps a cube inside a set.
* `erdos_782_parts_ii_le_three`: the body of FC's `erdos_782.parts.ii` for every `d ≤ 3`.

The witness came from a brute-force search: `a = A²`, `b_i = B_i² − A²`, and `A, B_i ≤ 300`.
Bremner, Elsholtz and Ulas [BEU26] prove that there are infinitely many cubes of dimension 3.
Dimension 4 stays open, and so does FC's statement for `d ≥ 4`.
-/

namespace ErdosSwarm.Erdos782HilbertCubes

open Erdos782

/-- The generators of the dimension-3 witness. -/
def gens : Fin 3 → ℤ := ![4485, 7392, 20160]

/-- Every subset sum of `gens`, shifted by `4`, is the square of one of eight explicit integers. -/
theorem four_add_sum_gens_eq_sq :
    ∀ ε : Finset (Fin 3), ∃ r ∈ ({2, 67, 86, 142, 109, 157, 166, 179} : Finset ℤ),
      4 + ∑ i ∈ ε, gens i = r ^ 2 := by
  decide +kernel

/-- `4 + {0, 4485} + {0, 7392} + {0, 20160}` consists of squares. -/
theorem hilbertCube_four_squares : hilbertCube 4 gens ⊆ {n : ℤ | IsSquare n} := by
  rintro x ⟨ε, rfl⟩
  obtain ⟨r, -, hr⟩ := four_add_sum_gens_eq_sq ε
  exact ⟨r, by rw [hr, sq]⟩

/-- The generators of the witness are distinct. -/
theorem gens_injective : Function.Injective gens := by
  decide

/-- The generators of the witness are positive. -/
theorem gens_pos : ∀ i, 0 < gens i := by
  decide

/-- A Hilbert cube of dimension 3 in the squares, with distinct positive generators and
`a₀ ≥ 0`. -/
theorem exists_hilbertCube_three :
    ∃ (a : ℤ) (b : Fin 3 → ℤ), 0 ≤ a ∧ Function.Injective b ∧ (∀ i, 0 < b i) ∧
      hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  ⟨4, gens, by norm_num, gens_injective, gens_pos, hilbertCube_four_squares⟩

/-- Dropping generators keeps a Hilbert cube inside any set that contains it. -/
theorem hilbertCube_subset_of_castLE {n d : ℕ} (h : d ≤ n) (a : ℤ) (b : Fin n → ℤ)
    {S : Set ℤ} (hS : hilbertCube a b ⊆ S) : hilbertCube a (b ∘ Fin.castLE h) ⊆ S := by
  rintro x ⟨ε, rfl⟩
  refine hS ⟨ε.map (Fin.castLEEmb h), ?_⟩
  rw [Finset.sum_map]
  rfl

/-- The body of FC's `erdos_782.parts.ii` for every dimension `d ≤ 3`. The generators are
moreover distinct and positive. -/
theorem erdos_782_parts_ii_le_three :
    ∀ d ≤ 3, ∃ (a : ℤ) (b : Fin d → ℤ), (∀ i, b i ≠ 0) ∧ hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  fun _ hd => ⟨4, gens ∘ Fin.castLE hd, fun _ => (gens_pos _).ne',
    hilbertCube_subset_of_castLE hd 4 gens hilbertCube_four_squares⟩

/-- The same, with FC's side conditions from `dietmann_elsholtz`: `a₀ ≥ 0` and distinct
positive generators. -/
theorem exists_hilbertCube_le_three (d : ℕ) (hd : d ≤ 3) :
    ∃ (a : ℤ) (b : Fin d → ℤ), 0 ≤ a ∧ Function.Injective b ∧ (∀ i, 0 < b i) ∧
      hilbertCube a b ⊆ {n : ℤ | IsSquare n} :=
  ⟨4, gens ∘ Fin.castLE hd, by norm_num, gens_injective.comp (Fin.castLE_injective hd),
    fun _ => gens_pos _, hilbertCube_subset_of_castLE hd 4 gens hilbertCube_four_squares⟩

end ErdosSwarm.Erdos782HilbertCubes
