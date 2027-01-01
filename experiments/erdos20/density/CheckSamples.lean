import ErdosSwarm

/-! Test the deletion estimate on empty and constant samples. -/

open Finset ErdosSwarm.Erdos20
open _root_.Erdos20 (f)
open scoped Classical

example {α : Type} {n k m : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (A : Fin m → Set α) (hu : ∀ i, (A i).ncard = n) :
    m ≤ (k - 1) * (f n k - 1) +
      #{e : Fin k ↪ Fin m | ∃ R, ∀ i j, i ≠ j → A (e i) ∩ A (e j) = R} :=
  sample_card_le hn hk A hu

example (A : Fin 0 → Set ℕ) : (sampleFlowers 3 A).card = 0 := by
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr fun e _ => Fin.elim0 (e 0)

example (B : Set ℕ) : (sampleFlowers 3 (fun _ : Fin 3 => B)).card = 6 := by
  have e : sampleFlowers 3 (fun _ : Fin 3 => B) = univ :=
    eq_univ_iff_forall.mpr fun _ =>
      mem_filter.mpr ⟨mem_univ _, B, fun _ _ _ => Set.inter_self _⟩
  rw [e, card_univ, Fintype.card_embedding_eq, Fintype.card_fin]
  decide

#print axioms ErdosSwarm.Erdos20.sample_card_le
