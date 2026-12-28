import FormalConjecturesForMathlib.Combinatorics.Basic

/-!
# Erdős #530 — Sidon sets of naturals in the integers

Casting into ℤ preserves and reflects equality of pair sums.
-/

namespace ErdosSwarm

theorem isSidon_image_natCast {A : Set ℕ} (hA : IsSidon A) :
    IsSidon ((Nat.cast : ℕ → ℤ) '' A) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
  simp only [← Nat.cast_add, Nat.cast_inj]
  exact hA a ha b hb c hc d hd

end ErdosSwarm
