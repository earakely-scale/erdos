import ErdosSwarm

/-! Tests for extraction and lifting over arbitrary ground types. -/

open ErdosSwarm.Erdos20 Finset

variable {α : Type*} [DecidableEq α] {C n k : ℕ} {T : Finset (Finset α)}

example (hu : ∀ A ∈ T, A.card = n) (h : C ^ n < T.card) :
    ∃ K : Finset α, K.card < n ∧ (∀ B ∈ coreLink T K, B.card = n - K.card) ∧
      C ^ (n - K.card) < (coreLink T K).card ∧ StrictSpread C (coreLink T K) ∧
      ∀ S : Finset α, S.Nonempty →
        C ^ S.card * #{B ∈ coreLink T K | S ⊆ B} ≤ C ^ (n - K.card) :=
  exists_strictSpread_coreLink hu h

example (K : Finset α) :
    coreLink T K = (T.filter fun A => K ⊆ A).image (· \ K) := rfl

example (K : Finset α) (h : HasFlower k (coreLink T K)) :
    ∃ G ⊆ T, G.card = k ∧ ∃ R : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = R :=
  h.of_coreLink

example (h : StrictSpread C T) (x : α) : C * #{A ∈ T | x ∈ A} < T.card := by
  simpa using h {x} (singleton_nonempty _)

example (hu : ∀ A ∈ T, A.card = n) (h : C ^ n < T.card) :
    ∃ K : Finset α, K.card < n ∧ ∃ U ⊆ coreLink T K, (∀ B ∈ U, B.card = n - K.card) ∧
      U.card = C ^ (n - K.card) + 1 ∧ StrictSpread C U :=
  exists_exact_strictSpread_link hu h

#print axioms coreLink_card
#print axioms mem_coreLink_iff
#print axioms HasFlower.of_coreLink
#print axioms exists_strictSpread_coreLink
#print axioms exists_exact_strictSpread_link
