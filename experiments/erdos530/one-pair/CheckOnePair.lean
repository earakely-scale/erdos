import ErdosSwarm

/-! Check the one-pair colouring and the role of the midpoint hypothesis. -/

example (G : SimpleGraph ℤ) (s d : ℤ) (hd : 0 < d)
    (h : ∀ x y, G.Adj x y → x + y = s ∨ |x - y| = d)
    (hmid : ∀ x y, G.Adj x y → 2 * x ≠ s) : G.Colorable 2 :=
  ErdosSwarm.Erdos530OnePair.colorable_two_of_pair G s d hd h hmid

example : (SimpleGraph.fromRel fun x y : ℤ => x + y = 5 ∨ |x - y| = 3).Colorable 2 := by
  refine ErdosSwarm.Erdos530OnePair.colorable_two_of_pair _ 5 3 (by norm_num) ?_
    (fun x _ _ => by omega)
  rintro x y ⟨_, h | h⟩
  · exact h
  · rcases h with h | h
    · left
      omega
    · right
      rwa [abs_sub_comm]

/-- For sum four and length one, the midpoint two lies on the triangle 1, 2, 3. -/
example : ¬ (SimpleGraph.fromRel fun x y : ℤ => x + y = 4 ∨ |x - y| = 1).Colorable 2 := by
  rintro ⟨C⟩
  have pigeonhole : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
  exact pigeonhole (C 1) (C 2) (C 3) (C.valid (by decide)) (C.valid (by decide))
    (C.valid (by decide))
