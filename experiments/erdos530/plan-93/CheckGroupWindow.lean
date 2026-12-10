import ErdosSwarm

/-!
# Checks for the group-window brief G2 of the 93/100 plan (Erdős #530)

`group_window` is restated token for token from `Plan.lean` and closed by the library theorem
in `GroupWindow.lean`. The examples restate its two assertions, apply it with no outsiders
(a Sidon seed then gives `|S|² ≤ (1 + θ) M (1 + |S|/(θM))` and `|S|² - |S| ≤ 2M`), and check
that `group` keeps an outsider whose image lies in the seed and drops one whose image does not.
-/

open ErdosSwarm ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap94 (Matched)

theorem group_window' : GroupWindow := group_window

/-- The weighted window, for one group and every `θ > 0`. -/
example {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ} (hM : 0 < M)
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hd : Disjoint B S) (hm : Matched S B A g)
    (t : Bool × ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g t).card) ^ 2 ≤
      (1 + θ) * M * (1 + (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / (θ * M)) :=
  (group_window hM hS hB hd hm).1 t θ hθ

/-- The distance count, with groups of size at most `H`. -/
example {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ} (hM : 0 < M)
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hd : Disjoint B S) (hm : Matched S B A g) {H : ℝ}
    (hH : ∀ t : Bool × ℤ, ((group S B g t).card : ℝ) ≤ H) :
    (S.card : ℝ) ^ 2 + B.card * (2 * S.card - H) ≤
      2 * M + (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) :=
  (group_window hM hS hB hd hm).2 H hH

theorem matched_empty (S : Finset ℕ) : Matched S ∅ ∅ (fun _ => (false, 0)) := by
  refine ⟨Finset.empty_subset _, ?_, ?_⟩ <;> simp

/-- No outsiders and a Sidon seed: the window bound. -/
example {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M) (hs : IsSidon (S : Set ℕ))
    {θ : ℝ} (hθ : 0 < θ) : (S.card : ℝ) ^ 2 ≤ (1 + θ) * M * (1 + S.card / (θ * M)) := by
  have h := (group_window hM hS (Finset.empty_subset _) (Finset.disjoint_empty_left S)
    (matched_empty S)).1 (false, 0) θ hθ
  simpa [group, excess_eq_zero_of_sidon M hs] using h

/-- No outsiders and a Sidon seed: the distance count. -/
example {M : ℕ} (hM : 0 < M) {S : Finset ℕ} (hS : S ⊆ host M) (hs : IsSidon (S : Set ℕ)) :
    (S.card : ℝ) ^ 2 - S.card ≤ 2 * M := by
  have h := (group_window hM hS (Finset.empty_subset _) (Finset.disjoint_empty_left S)
    (matched_empty S)).2 0 (fun t => by simp [group])
  simp [excess_eq_zero_of_sidon M hs] at h
  linarith

/-- The translation by `-2` maps the outsider `3` into the seed `{1}`: it forms a group. -/
example : group {1} {3} (fun _ => (false, -2)) (false, -2) = {3} := by
  ext u
  simp [group, Erdos530Gap103.iso]
  omega

/-- The translation by `5` maps `3` outside the seed: the outsider is left out. -/
example : group {1} {3} (fun _ => (false, 5)) (false, 5) = ∅ := by
  ext u
  simp [group, Erdos530Gap103.iso]
  omega

/--
info: 'ErdosSwarm.Erdos530Gap93.group_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms group_window

/--
info: 'ErdosSwarm.Erdos530Gap93.GroupWindowProof.weighted_window' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GroupWindowProof.weighted_window

/--
info: 'ErdosSwarm.Erdos530Gap93.GroupWindowProof.distance_count' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms GroupWindowProof.distance_count
