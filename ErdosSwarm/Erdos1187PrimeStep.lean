import FormalConjectures.ErdosProblems.«1187»

/-! # Prime differences in Erdős problem 1187

Formal Conjectures gives the colouring of the integers by their residues modulo four.
Two integers of the same colour differ by a multiple of four.
-/

namespace ErdosSwarm.Erdos1187

/-- Adding a prime changes the residue modulo four. -/
theorem prime_step_ne (a : ℤ) (p : ℕ) (hp : p.Prime) :
    ((a + p : ℤ) : ZMod 4) ≠ (a : ZMod 4) := by
  intro h
  have hp₀ : (p : ZMod 4) = 0 := by simpa using h
  have hfour : 4 = p := (Nat.dvd_prime_two_le hp (by decide)).mp
    ((ZMod.natCast_eq_zero_iff p 4).mp hp₀)
  exact (by decide : ¬ Nat.Prime 4) (hfour ▸ hp)

/-- The first two terms of a three-term progression with prime step have different colours. -/
theorem parts_ii : type_of% @_root_.Erdos1187.erdos_1187.parts.ii := by
  intro h
  obtain ⟨a, p, S, hp, hS, γ, hcolor⟩ := h 3 le_rfl (ZMod 4) (fun n ↦ (n : ZMod 4))
  have hfirst : a ∈ S := by
    rw [hS.eq]
    exact ⟨0, by norm_num, by simp⟩
  have hsecond : a + p ∈ S := by
    rw [hS.eq]
    exact ⟨1, by norm_num, by simp⟩
  exact prime_step_ne a p hp ((hcolor _ hsecond).trans (hcolor _ hfirst).symm)

end ErdosSwarm.Erdos1187
