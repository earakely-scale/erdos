import ErdosSwarm

/-! Controlled contraction through the library root. -/

open ErdosSwarm.Erdos20 ErdosSwarm.Erdos20.Local

variable {K S L : Type} [CommSemiring K] [Fintype S] [Fintype L]
    {D E : S → Type} [∀ s, Fintype (D s)] {n : ℕ}

example (A : (S → L) → K) (R : Tensor K D)
    (M : ∀ s, L → Fin n → E s → D s → K) (y : ∀ s, L × (Fin n → E s)) :
    act (control M) (pair A (copies n R)) y =
      A (fun s => (y s).1) * ∏ j, act (fun s => M s (y s).1 j) R (fun s => (y s).2 j) :=
  act_control A R M y

example (A : (S → L) → K) (R : Tensor K D)
    (M : ∀ s, L → Fin 0 → E s → D s → K) (y : ∀ s, L × (Fin 0 → E s)) :
    act (control M) (pair A (copies 0 R)) y = A (fun s => (y s).1) := by
  simp [act_control]

/-- The factorization with every definition written out. -/
example [DecidableEq S] [DecidableEq L] (A : (S → L) → K) (R : ((s : S) → D s) → K)
    (M : ∀ s, L → Fin n → E s → D s → K) (y : ∀ s, L × (Fin n → E s)) :
    (∑ x : (s : S) → L × (Fin n → D s),
      (A (fun s => (x s).1) * ∏ j, R (fun s => (x s).2 j)) *
        ∏ s, if (x s).1 = (y s).1 then ∏ j, M s (y s).1 j ((y s).2 j) ((x s).2 j) else 0) =
      A (fun s => (y s).1) *
        ∏ j, ∑ x : (s : S) → D s, R x * ∏ s, M s (y s).1 j ((y s).2 j) (x s) := by
  have h := act_control A R M y
  simp only [act, pair, copies, Local.control] at h
  convert h

/-- The local matrices vanish between different labels. -/
example (M : ∀ s, L → Fin n → E s → D s → K) (s : S)
    (y : L × (Fin n → E s)) (x : L × (Fin n → D s)) (h : x.1 ≠ y.1) :
    Local.control M s y x = 0 := by
  simp [Local.control, h]

#print axioms ErdosSwarm.Erdos20.Local.act_control
