import ErdosSwarm.Erdos530Box
import Mathlib.Data.Fintype.Fin

/-!
# Counting box points over quotient residues for Erdős Problem 530
-/

namespace ErdosSwarm.Erdos530

open Finset

/-- Reducing `x + e*q` modulo `q` recovers the residue of `x`. -/
theorem castHom_boxPoint {q w L : ℕ} (p : Fin w × Fin L) :
    ZMod.castHom (dvd_mul_left q L) (ZMod q) (boxPoint q p) = (p.1.val : ZMod q) := by
  simp [boxPoint]

/-- Each `x < w` whose residue belongs to `R` contributes all `L` choices of sheet. -/
theorem card_filter_boxPoint_castHom_mem {q w L : ℕ} (R : Finset (ZMod q)) :
    ((univ : Finset (Fin w × Fin L)).filter fun p =>
      ZMod.castHom (dvd_mul_left q L) (ZMod q) (boxPoint q p) ∈ R).card
      = L * ((range w).filter fun x : ℕ => (x : ZMod q) ∈ R).card := by
  simp_rw [castHom_boxPoint]
  rw [← univ_product_univ, filter_product_left (fun x : Fin w => (x.val : ZMod q) ∈ R),
    card_product, card_univ, Fintype.card_fin, Nat.mul_comm]
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, filter_map, card_map]
  simp

end ErdosSwarm.Erdos530
