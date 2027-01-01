import ErdosSwarm

/-! Sharp coset bound at order four and an obstruction at order sixteen. -/
open ErdosSwarm ErdosSwarm.Erdos30 Finset

private def D : Finset (ZMod 21) := {3,6,7,12,14}

theorem four_sharp : D.card = 5 ∧ IsSidon (D : Set (ZMod 21)) ∧
    (∀ x ∈ D, ¬ IsUnit x) ∧
    |((D.filter fun x => x.val ≡ 0 [MOD 3]).card : ℝ) - 5/3| =
      (1-1/3) * Real.sqrt 4 := by
  refine ⟨by decide,?_,?_,?_⟩
  · rw [isSidon_iff_injOn_sub, ← coe_offDiag, ← card_image_iff]
    decide +kernel
  · intro x hx
    have h : ∀ x ∈ D, ¬x.val.Coprime 21 := by rw [← filter_eq_self]; decide +kernel
    simpa only [ZMod.natCast_zmod_val, ZMod.isUnit_iff_coprime] using
      (mt (ZMod.isUnit_iff_coprime x.val 21).mp (h x hx))
  · rw [show (D.filter fun x => x.val ≡ 0 [MOD 3]).card = 3 by decide]
    norm_num [show Real.sqrt 4 = 2 by norm_num]

private def A : Finset (ZMod 273) :=
  {39,59,78,83,89,91,118,125,156,166,178,181,182,199,227,236,250}

theorem sixteen_obstruction : A.card = 17 ∧ IsSidon (A : Set (ZMod 273)) ∧
    (∀ x ∈ A, 2*x ∈ A) ∧ 39 ∈ A ∧
    ∀ t : Fin 7, (t.val : ZMod 273)*39 ∈ A →
      ¬∃ x ∈ A, IsUnit x ∧ x.val ≡ 2*t.val [MOD 7] := by
  refine ⟨by decide,?_,?_,by decide,?_⟩
  · rw [isSidon_iff_injOn_sub, ← coe_offDiag, ← card_image_iff]
    decide +kernel
  · rw [← filter_eq_self]
    decide +kernel
  · have h : ∀ x ∈ A, x.val.Coprime 273 →
        ∀ t : Fin 7, (t.val : ZMod 273)*39 ∈ A → ¬x.val ≡ 2*t.val [MOD 7] := by
      rw [← filter_eq_self]
      decide +kernel
    rintro t ht ⟨x,hx,hu,he⟩
    have hc := (ZMod.isUnit_iff_coprime x.val 273).mp (by rwa [ZMod.natCast_zmod_val])
    exact h x hx hc t ht he

#print axioms four_sharp
#print axioms sixteen_obstruction
