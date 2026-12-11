import ErdosSwarm

/-! # Checking Erdős Problem 477, `variants.S_sq` (the squares have no complement in `ℤ`) -/

open Polynomial Set ErdosSwarm.Erdos477

/-- The FC statement, restated token for token, proved by the module theorem. -/
example :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  ErdosSwarm.Erdos477.S_sq

/-- The same literal statement, proved by the Results export. -/
example :
    letI f := X ^ 2
    ∀ A : Set ℤ, ∃ z, ¬ ∃! a ∈ A ×ˢ (Set.range f.eval), z = a.1 + a.2 :=
  ErdosSwarm.Results.erdos_477_variants_S_sq

/-- Both exports have the FC type. -/
example : type_of% @_root_.Erdos477.erdos_477.variants.S_sq := ErdosSwarm.Erdos477.S_sq
example : type_of% @_root_.Erdos477.erdos_477.variants.S_sq :=
  ErdosSwarm.Results.erdos_477_variants_S_sq

/-- `UniqueRep` is the negated body of the FC statement, for every `A`. -/
example (A : Set ℤ) :
    UniqueRep A ↔ ∀ z, ∃! a ∈ A ×ˢ (Set.range (X ^ 2 : ℤ[X]).eval), z = a.1 + a.2 :=
  Iff.rfl

/- ## The two difference-of-squares identities, on instances -/

/-- `X ^ 2` evaluates to the square. -/
example : (X ^ 2 : ℤ[X]).eval (-3) = 9 := by rw [eval_X_sq]; norm_num

/-- An odd difference: `7 = 4² - 3²` (`k = 3`). -/
example : (7 : ℤ) = (3 + 1) ^ 2 - 3 ^ 2 := by norm_num

/-- A multiple of `4`: `8 = 3² - 1²` (`k = 2`, `(k + 1)² - (k - 1)²`). -/
example : (8 : ℤ) = (2 + 1) ^ 2 - (2 - 1) ^ 2 := by norm_num

/-- A difference `≡ 2 (mod 4)` is not a difference of two squares (checked mod 4). -/
example : ∀ j k : ℤ, k ^ 2 - j ^ 2 ≠ 6 := by
  intro j k h
  have h4 : (k : ZMod 4) ^ 2 - (j : ZMod 4) ^ 2 = 6 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) h
  exact (by decide : ∀ x y : ZMod 4, x ^ 2 - y ^ 2 ≠ 6) _ _ h4

/- ## The lemmas on instances -/

/-- `sub_emod_four`: `0` and `7` cannot both lie in a set with unique representation. -/
example (A : Set ℤ) (h : UniqueRep A) (h0 : (0 : ℤ) ∈ A) (h7 : (7 : ℤ) ∈ A) : False := by
  have := sub_emod_four h h7 h0 (by norm_num)
  norm_num at this

/-- `sub_emod_four`: nor can `0` and `8`. -/
example (A : Set ℤ) (h : UniqueRep A) (h0 : (0 : ℤ) ∈ A) (h8 : (8 : ℤ) ∈ A) : False := by
  have := sub_emod_four h h8 h0 (by norm_num)
  norm_num at this

/-- `eq_of_add_sq_eq`: `0 + 2² = 3 + 1²` forces `0 = 3`, so `{0, 3}` has no unique
representation. -/
example (h : UniqueRep {0, 3}) : False := by
  have := eq_of_add_sq_eq h (a := 0) (b := 3) (j := 2) (k := 1) (by simp) (by simp) (by norm_num)
  norm_num at this

/-- Uniqueness fails for `A = {0, 1}`: `1 = 0 + 1² = 1 + 0²`. -/
example : ¬ ∃! a ∈ ({0, 1} : Set ℤ) ×ˢ (Set.range (X ^ 2 : ℤ[X]).eval), (1 : ℤ) = a.1 + a.2 := by
  rintro ⟨p, -, huniq⟩
  have h1 := huniq (0, 1) ⟨Set.mk_mem_prod (by simp) ⟨1, by simp⟩, by norm_num⟩
  have h2 := huniq (1, 0) ⟨Set.mk_mem_prod (by simp) ⟨0, by simp⟩, by norm_num⟩
  have := h1.trans h2.symm
  simp at this

/-- Existence fails for `A = {0, 2}` (differences `≡ 2 (mod 4)`): `-1` is below `A`. -/
example : ¬ ∃ a ∈ ({0, 2} : Set ℤ) ×ˢ (Set.range (X ^ 2 : ℤ[X]).eval), (-1 : ℤ) = a.1 + a.2 := by
  rintro ⟨p, hp, hz⟩
  obtain ⟨ha, k, hk⟩ := Set.mem_prod.1 hp
  have hk' : p.2 = k ^ 2 := by rw [← hk]; exact eval_X_sq k
  have hk0 : 0 ≤ p.2 := hk' ▸ sq_nonneg k
  rcases ha with ha | ha <;> rw [ha] at hz <;> omega

/-- `exists_le` gives an element of `A` at or below any `z`. -/
example (A : Set ℤ) (h : UniqueRep A) : ∃ a ∈ A, a ≤ -100 := exists_le h (-100)

/-- And `not_uniqueRep` rules out every `A`, for example the empty set and all of `ℤ`. -/
example : ¬ UniqueRep ∅ := not_uniqueRep ∅
example : ¬ UniqueRep univ := not_uniqueRep univ

/- ## Axioms -/

/-- info: 'ErdosSwarm.Erdos477.S_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.S_sq

/--
info: 'ErdosSwarm.Results.erdos_477_variants_S_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ErdosSwarm.Results.erdos_477_variants_S_sq

/-- info: 'ErdosSwarm.Erdos477.not_uniqueRep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.not_uniqueRep

/-- info: 'ErdosSwarm.Erdos477.sub_emod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.sub_emod_four

/-- info: 'ErdosSwarm.Erdos477.eq_of_add_sq_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.eq_of_add_sq_eq

/-- info: 'ErdosSwarm.Erdos477.exists_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ErdosSwarm.Erdos477.exists_le
