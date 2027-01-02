import ErdosSwarm

/-! Shared-label restriction through the library root. -/

open ErdosSwarm.Erdos20.Local

variable {K S α : Type} [CommSemiring K] [Fintype S] {D E : S → Type}
    [∀ s, Fintype (D s)] {k n N : ℕ} {w : Fin N → Fin n → α}

example (hw : Function.Injective w) (hf : Free k w)
    {a : Fin k → Fin N} (ha : ¬ ∀ i j, a i = a j) :
    ∃ j, ¬ ((∀ i l, w (a i) j = w (a l) j) ∨ Function.Injective (fun i => w (a i) j)) :=
  exists_bad_column hw hf ha

example {g : S → Fin k} {R : Tensor K D} {Q : Tensor K E} {M : ∀ s, α → E s → D s → K}
    (returns : ∀ a : Fin k → α, Constant a → act (fun s => M s (a (g s))) R = Q)
    (kills : ∀ a : Fin k → α, ¬ Admissible a → act (fun s => M s (a (g s))) R = 0)
    (hg : Function.Surjective g) (hw : Function.Injective w)
    (hf : ¬ ∃ T : Set (Fin N), T.ncard = k ∧ ∀ j,
      (∀ a ∈ T, ∀ b ∈ T, w a j = w b j) ∨ Set.InjOn (fun a => w a j) T) :
    Restricts (pair (grouped K g N) (copies n R)) (pair (shared K S N) (copies n Q)) :=
  ColumnTest.restricts (M := M) ⟨returns, kills⟩ hg hw hf

-- Two repeated rows and one different row give a bad column, even with only two labels.
example : ¬ Admissible (fun i : Fin 3 => (if i = 0 then 0 else 1 : Fin 2)) := by
  rintro (h | h)
  · have := h 0 1
    simp at this
  · exact (by decide : (1 : Fin 3) ≠ 2) (h (by decide))

#print axioms ErdosSwarm.Erdos20.Local.exists_bad_column
#print axioms ErdosSwarm.Erdos20.Local.ColumnTest.restricts
