import ErdosSwarm

/-!
Draft for part 3 (t-1c3e067977), not imported anywhere. `cover5 refs` checks that every
`a < b < c < d < e < 27` has a prefix containing the profiles of a refutation in `refs`, pruning
as `verify.py` does. `not_equations_of_cover5` combines it with the soundness of `checkRef`.
On a local branch with the data of `gen_lean.py`, `cover5 refs0 = true` and
`cover5 refs1 = true` closed by `decide +kernel` (about 107 s of kernel time for the two
together, with load average about 10).
-/

namespace ErdosSwarm.Erdos91.ThreeDistance.Cert

/-- Some refutation in `refs` uses only entries of `pre`. -/
def covers (refs : List Ref) (pre : List ℕ) : Bool :=
  refs.any (fun r => r.P.all (fun i => pre.contains i))

/-- Every `a < b < c < d < e < 27` has a prefix containing the profiles of a refutation. -/
def cover5 (refs : List Ref) : Bool :=
  (List.range 27).all fun a => covers refs [a] ||
  (List.range 27).all fun b => Nat.ble b a || covers refs [a, b] ||
  (List.range 27).all fun c => Nat.ble c b || covers refs [a, b, c] ||
  (List.range 27).all fun d => Nat.ble d c || covers refs [a, b, c, d] ||
  (List.range 27).all fun e => Nat.ble e d || covers refs [a, b, c, d, e]

theorem exists_of_covers {refs : List Ref} {pre : List ℕ} {Q : ℕ → Prop}
    (h : covers refs pre = true) (hpre : ∀ i ∈ pre, Q i) : ∃ r ∈ refs, ∀ i ∈ r.P, Q i := by
  simp only [covers, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun i hi => hpre i (by simpa using h i hi)⟩

theorem exists_of_cover5 {refs : List Ref} (h : cover5 refs = true) {a b c d e : ℕ}
    (he : e < 27) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ∃ r ∈ refs, ∀ i ∈ r.P, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e := by
  have hd : d < 27 := by omega
  have hc : c < 27 := by omega
  have hb : b < 27 := by omega
  have ha : a < 27 := by omega
  simp only [cover5, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  rcases h a ha with h | h
  · exact exists_of_covers h (by simp)
  rcases h b hb with (h | h) | h
  · simp only [Nat.ble_eq] at h; omega
  · exact exists_of_covers h (by simp)
  rcases h c hc with (h | h) | h
  · simp only [Nat.ble_eq] at h; omega
  · exact exists_of_covers h (by simp)
  rcases h d hd with (h | h) | h
  · simp only [Nat.ble_eq] at h; omega
  · exact exists_of_covers h (by simp)
  rcases h e he with h | h
  · simp only [Nat.ble_eq] at h; omega
  · exact exists_of_covers h (by simp)

/-- If every refutation checks and every five-set is covered, no set of at least five
profiles satisfies the equations. -/
theorem not_equations_of_cover5 {refs : List Ref} {x y : ℝ} {base : ℕ} (hL : Labels x y base)
    (hc : refs.all (checkRef base) = true) (hcov : cover5 refs = true)
    {S : Finset (Fin 27)} (hS : 5 ≤ S.card) : ¬ Equations x y (lab x y base) S := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hS
  set f := T.orderEmbOfFin hT
  have hmono : ∀ k l : Fin 5, k < l → ((f k : Fin 27) : ℕ) < (f l : ℕ) := fun k l hkl =>
    f.strictMono hkl
  have hmem : ∀ k : Fin 5, f k ∈ S := fun k => hTS (T.orderEmbOfFin_mem hT k)
  obtain ⟨r, hr, hP⟩ := exists_of_cover5 hcov (f 4).isLt (hmono 0 1 (by decide))
    (hmono 1 2 (by decide)) (hmono 2 3 (by decide)) (hmono 3 4 (by decide))
  refine not_equations_of_checkRef hL (List.all_eq_true.mp hc r hr) fun i hi => ?_
  rcases hP i hi with h | h | h | h | h <;> exact ⟨_, hmem _, h.symm⟩

end ErdosSwarm.Erdos91.ThreeDistance.Cert

open ErdosSwarm.Erdos91.ThreeDistance.Cert in
#print axioms not_equations_of_cover5
