import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos30SmallValues

/-!
# Searching for Sidon subsets of an interval

At position `lo`, bit `d` of `R` records a mark at distance `d` below `lo`, and bit
`d` of `D` records a difference already used by two earlier marks. Taking `lo`
would create all the differences in `R`, so it is forbidden if the masks overlap.
Advancing to the next position shifts the distances in `R` up by one.

For soundness we follow an arbitrary Sidon set through the search. Only the
forward implications from set bits to actual marks and differences are needed.
-/

namespace ErdosSwarm.Erdos30

local notation "h" => _root_.Erdos30.h

/-- Return true if the search rules out adding `n` marks in the next `w` positions. -/
def noExt : ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, _, _ => false
  | 0, _ + 1, _, _ => true
  | w + 1, n + 1, R, D =>
    Nat.blt w n || (noExt w (n + 1) (2 * R) D &&
      (!(Nat.beq (R &&& D) 0) || noExt w n (2 * (R ||| 1)) (D ||| R)))

private def marks (S : Finset ℕ) (lo R : ℕ) : Prop :=
  ∀ d, R.testBit d → 0 < d ∧ ∃ a ∈ S, a + d = lo

private def differences (S : Finset ℕ) (lo D : ℕ) : Prop :=
  ∀ d, D.testBit d → 0 < d ∧ ∃ a ∈ S, ∃ b ∈ S, a + d = b ∧ b < lo

private theorem advance {S : Finset ℕ} {lo R : ℕ}
    (hR : ∀ d, R.testBit d → ∃ a ∈ S, a + d = lo) :
    marks S (lo + 1) (2 * R) := by
  intro d hd
  change (2 ^ 1 * R).testBit d = true at hd
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨a, ha, he⟩ := hR _ hd.2
  exact ⟨hd.1, a, ha, by omega⟩

private theorem disjoint_masks {S : Finset ℕ} {lo R D : ℕ}
    (hS : IsSidon (S : Set ℕ)) (hlo : lo ∈ S)
    (hR : marks S lo R) (hD : differences S lo D) : R &&& D = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff]
  intro hboth
  rw [Bool.and_eq_true] at hboth
  obtain ⟨hr, hd⟩ := hboth
  obtain ⟨hdpos, a, ha, he⟩ := hR d hr
  obtain ⟨_, b, hb, c, hc, hbc, hclo⟩ := hD d hd
  have hsum : lo + b = a + c := by omega
  rcases hS lo hlo a ha b hb c hc hsum with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega

private theorem noExt_sound {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {w n lo R D : ℕ} (hsearch : noExt w n R D = true)
    (hR : marks S lo R) (hD : differences S lo D)
    (hbound : ∀ x ∈ S, x < lo + w) : (S.filter (lo ≤ ·)).card < n := by
  have hwidth {lo w : ℕ} (hb : ∀ x ∈ S, x < lo + w) : (S.filter (lo ≤ ·)).card ≤ w := by
    have hsub : S.filter (lo ≤ ·) ⊆ Finset.Ico lo (lo + w) := by
      intro x hx
      obtain ⟨hxS, hxl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Ico.mpr ⟨hxl, hb x hxS⟩
    simpa using Finset.card_le_card hsub
  induction w generalizing n lo R D with
  | zero =>
    cases n with
    | zero => simp [noExt] at hsearch
    | succ n => exact (hwidth hbound).trans_lt (Nat.succ_pos n)
  | succ w ih =>
    cases n with
    | zero => simp [noExt] at hsearch
    | succ n =>
      rw [noExt, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at hsearch
      rcases hsearch with hshort | ⟨hskip, htake⟩
      · exact (hwidth hbound).trans_lt (Nat.succ_lt_succ hshort)
      have hnext : ∀ x ∈ S, x < lo + 1 + w := fun x hx => by
        have := hbound x hx
        omega
      have hdNext : differences S (lo + 1) D := by
        intro d hd
        obtain ⟨hp, a, ha, b, hb, he, hb'⟩ := hD d hd
        exact ⟨hp, a, ha, b, hb, he, by omega⟩
      by_cases hlo : lo ∈ S
      · rw [disjoint_masks hS hlo hR hD, Nat.beq_refl] at htake
        change noExt w n (2 * (R ||| 1)) (D ||| R) = true at htake
        have hr : marks S (lo + 1) (2 * (R ||| 1)) := by
          apply advance
          intro d hd
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at hd
          rcases hd with hr | rfl
          · exact (hR d hr).2
          · exact ⟨lo, hlo, rfl⟩
        have hd : differences S (lo + 1) (D ||| R) := by
          intro d hd
          rw [Nat.testBit_or, Bool.or_eq_true] at hd
          rcases hd with hd | hr
          · exact hdNext d hd
          · obtain ⟨hp, a, ha, he⟩ := hR d hr
            exact ⟨hp, a, ha, lo, hlo, he, by omega⟩
        have heq : S.filter (lo ≤ ·) = insert lo (S.filter (lo + 1 ≤ ·)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert]
          grind
        rw [heq, Finset.card_insert_of_notMem (by simp)]
        exact Nat.succ_lt_succ (ih htake hr hd hnext)
      · have hr : marks S (lo + 1) (2 * R) := advance fun d hd => (hR d hd).2
        have heq : S.filter (lo ≤ ·) = S.filter (lo + 1 ≤ ·) := by
          ext x
          simp only [Finset.mem_filter]
          grind
        rw [heq]
        exact ih hskip hr hdNext hnext

/-- A successful exclusion from empty masks gives an upper bound for `h N`. -/
theorem h_lt_of_noExt {N k : ℕ} (hsearch : noExt N k 0 0 = true) : h N < k := by
  obtain ⟨S, hsub, hS, hcard⟩ := exists_eq_h N
  have heq : S.filter (1 ≤ ·) = S :=
    Finset.filter_true_of_mem fun _ hx => (Finset.mem_Icc.mp (hsub hx)).1
  rw [← hcard, ← heq]
  apply noExt_sound hS hsearch (by simp [marks]) (by simp [differences])
  intro x hx
  have := (Finset.mem_Icc.mp (hsub hx)).2
  omega

set_option maxRecDepth 100000 in
private theorem noExt_twentyFive : noExt 25 7 0 0 = true := by decide +kernel

/-- Six marks fit at 18, and the search excludes seven even at 25. -/
theorem h_eq_six_of_le_twentyFive {N : ℕ} (h18 : 18 ≤ N) (h25 : N ≤ 25) : h N = 6 :=
  le_antisymm ((h_mono h25).trans (Nat.le_of_lt_succ (h_lt_of_noExt noExt_twentyFive)))
    (six_le_h_eighteen.trans (h_mono h18))

end ErdosSwarm.Erdos30
