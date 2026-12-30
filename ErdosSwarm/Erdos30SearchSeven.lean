import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos30SmallValues

/-!
# The maximum Sidon size is seven for interval lengths 26 through 34

The search in `Erdos30Search` can skip a branch when fewer positions remain
than marks needed. Here we use a stronger test. If the first entry of a
certified list is `m`, even a fresh interval of width less than `m` cannot
hold as many marks as the length of the list. Taking a mark removes the
first entry. Skipping a position leaves the list intact.

We extend the known bound at 28 one position at a time. At width `M` we
can then use `M` as the first entry, eliminating the entire branch where
the first position is skipped.
-/

namespace ErdosSwarm.Erdos30

open Finset

local notation "h" => _root_.Erdos30.h

/-- Each entry is a lower bound on the width needed for the corresponding
number of marks, counting down from the length of the list. -/
def Good : List ℕ → Prop
  | [] => True
  | m :: L => (∀ w < m, h w ≤ L.length) ∧ Good L

/-- Search for an exclusion of `L.length` more marks in the next `w` positions.
The bits of `R` give distances to earlier marks and those of `D` give used differences. -/
def noFit : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, [], _, _ => false
  | 0, _ :: _, _, _ => true
  | w + 1, m :: L, R, D =>
    Nat.blt (w + 1) m || (noFit w (m :: L) (2 * R) D &&
      (!(Nat.beq (R &&& D) 0) || noFit w L (2 * (R ||| 1)) (D ||| R)))

/-- Translate the remaining marks into `[1, w]` to apply an interval bound. -/
theorem card_filter_le_h {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {lo w : ℕ} (hbound : ∀ x ∈ S, x < lo + w) : (S.filter (lo ≤ ·)).card ≤ h w := by
  let f := fun x : ℕ => x + 1 - lo
  have hinj : Set.InjOn f (↑(S.filter (lo ≤ ·)) : Set ℕ) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    dsimp [f] at he
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_h
  · simp only [IsSidon, mem_coe, mem_image, mem_filter]
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb, hb'⟩, rfl⟩
      _ ⟨c, ⟨hc, hc'⟩, rfl⟩ _ ⟨d, ⟨hd, hd'⟩, rfl⟩ he
    dsimp [f] at he
    rcases hS a ha b hb c hc d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxS, hxlo⟩ := mem_filter.mp hx
    have := hbound x hxS
    apply mem_Icc.mpr
    dsimp [f]
    omega

-- We only need that each set bit has a witness in the given Sidon set.
private def MarksAt (S : Finset ℕ) (lo R : ℕ) : Prop :=
  ∀ d, R.testBit d → 0 < d ∧ ∃ a ∈ S, a + d = lo

private def UsedAt (S : Finset ℕ) (lo D : ℕ) : Prop :=
  ∀ d, D.testBit d → ∃ a ∈ S, a + d ∈ S ∧ a + d < lo

private theorem shift_marks {S : Finset ℕ} {lo R : ℕ}
    (hR : ∀ d, R.testBit d → ∃ a ∈ S, a + d = lo) : MarksAt S (lo + 1) (2 * R) := by
  intro d hd
  change (2 ^ 1 * R).testBit d = true at hd
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨a, ha, he⟩ := hR _ hd.2
  exact ⟨hd.1, a, ha, by omega⟩

-- A shared bit would give the two representations lo + b = a + (b + d).
private theorem masks_and_eq_zero {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {lo R D : ℕ} (hlo : lo ∈ S) (hR : MarksAt S lo R) (hD : UsedAt S lo D) :
    R &&& D = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff]
  intro hboth
  rw [Bool.and_eq_true] at hboth
  obtain ⟨hr, hd⟩ := hboth
  obtain ⟨hpos, a, ha, he⟩ := hR d hr
  obtain ⟨b, hb, hbd, hlt⟩ := hD d hd
  rcases hS lo hlo a ha b hb (b + d) hbd (by omega) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega

private theorem noFit_sound {S : Finset ℕ} (hS : IsSidon (S : Set ℕ))
    {w lo R D : ℕ} {L : List ℕ} (hg : Good L) (hs : noFit w L R D = true)
    (hr : MarksAt S lo R) (hd : UsedAt S lo D)
    (hb : ∀ x ∈ S, x < lo + w) : (S.filter (lo ≤ ·)).card < L.length := by
  induction w generalizing L lo R D with
  | zero =>
    cases L with
    | nil => simp [noFit] at hs
    | cons m L =>
      have := card_filter_le_h hS hb
      rw [h_zero] at this
      exact this.trans_lt (Nat.succ_pos _)
  | succ w ih =>
    cases L with
    | nil => simp [noFit] at hs
    | cons m L =>
      rw [noFit, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at hs
      rcases hs with hshort | ⟨hskip, htake⟩
      · exact Nat.lt_succ_of_le ((card_filter_le_h hS hb).trans (hg.1 _ hshort))
      have hb' : ∀ x ∈ S, x < lo + 1 + w := fun x hx => by
        have := hb x hx
        omega
      have hd' : UsedAt S (lo + 1) D := by
        intro d hbit
        obtain ⟨a, ha, had, hlt⟩ := hd d hbit
        exact ⟨a, ha, had, Nat.lt_succ_of_lt hlt⟩
      -- Follow the branch taken by S. In the take branch, R gives all new differences.
      by_cases hlo : lo ∈ S
      · rw [masks_and_eq_zero hS hlo hr hd, Nat.beq_refl] at htake
        change noFit w L (2 * (R ||| 1)) (D ||| R) = true at htake
        have hrTake : MarksAt S (lo + 1) (2 * (R ||| 1)) := by
          apply shift_marks
          intro d hbit
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at hbit
          rcases hbit with hbit | rfl
          · exact (hr d hbit).2
          · exact ⟨lo, hlo, rfl⟩
        have hdTake : UsedAt S (lo + 1) (D ||| R) := by
          intro d hbit
          rw [Nat.testBit_or, Bool.or_eq_true] at hbit
          rcases hbit with hbit | hbit
          · exact hd' d hbit
          · obtain ⟨a, ha, he⟩ := (hr d hbit).2
            exact ⟨a, ha, he.symm ▸ hlo, by omega⟩
        have heq : S.filter (lo ≤ ·) = insert lo (S.filter (lo + 1 ≤ ·)) := by
          ext x
          simp only [mem_filter, mem_insert]
          grind
        rw [heq, card_insert_of_notMem (by simp)]
        exact Nat.succ_lt_succ (ih hg.2 htake hrTake hdTake hb')
      · have hrSkip : MarksAt S (lo + 1) (2 * R) :=
          shift_marks fun d hbit => (hr d hbit).2
        have heq : S.filter (lo ≤ ·) = S.filter (lo + 1 ≤ ·) := by
          ext x
          simp only [mem_filter]
          grind
        rw [heq]
        exact ih hg hskip hrSkip hd' hb'

/-- Starting with certified width bounds and empty masks, a successful
exclusion bounds the maximum Sidon size on the whole interval. -/
theorem h_lt_of_noFit {N : ℕ} {L : List ℕ} (hg : Good L)
    (hs : noFit N L 0 0 = true) : h N < L.length := by
  obtain ⟨S, hsub, hS, hc⟩ := exists_eq_h N
  have heq : S.filter (1 ≤ ·) = S :=
    filter_true_of_mem fun _ hx => (mem_Icc.mp (hsub hx)).1
  rw [← hc, ← heq]
  apply noFit_sound hS hg hs (by simp [MarksAt]) (by simp [UsedAt])
  intro x hx
  have := (mem_Icc.mp (hsub hx)).2
  omega

private theorem good_cons {L : List ℕ} {n : ℕ} (hu : h n ≤ L.length)
    (hg : Good L) : Good ((n + 1) :: L) :=
  ⟨fun _ hw => (h_mono (Nat.le_of_lt_succ hw)).trans hu, hg⟩

private theorem good_five : Good [12, 7, 4, 2, 1] :=
  good_cons h_eleven.le (good_cons h_six.le (good_cons h_three.le
    (good_cons h_one.le (good_cons h_zero.le trivial))))

set_option maxRecDepth 100000 in
private theorem search_six : noFit 17 [6, 12, 7, 4, 2, 1] 0 0 = true := by decide +kernel

private theorem good_six : Good [18, 12, 7, 4, 2, 1] := by
  have hu : h 17 ≤ 5 :=
    Nat.le_of_lt_succ (h_lt_of_noFit (good_cons (h_le_self 5) good_five) search_six)
  exact good_cons hu good_five

set_option maxRecDepth 100000 in
private theorem search_seven : noFit 25 [22, 18, 12, 7, 4, 2, 1] 0 0 = true := by decide +kernel

private theorem good_seven : Good [26, 18, 12, 7, 4, 2, 1] := by
  have h21 : h 21 ≤ 6 := (h_eq_six (by decide) le_rfl).le
  have hu : h 25 ≤ 6 :=
    Nat.le_of_lt_succ (h_lt_of_noFit (good_cons h21 good_six) search_seven)
  exact good_cons hu good_six

private theorem extend_seven {M : ℕ} (hprev : h (M - 1) ≤ 7)
    (hs : noFit M [M, 26, 18, 12, 7, 4, 2, 1] 0 0 = true) : h M ≤ 7 := by
  have hg : Good [M, 26, 18, 12, 7, 4, 2, 1] :=
    ⟨fun _ hw => (h_mono (by omega)).trans hprev, good_seven⟩
  exact Nat.le_of_lt_succ (h_lt_of_noFit hg hs)

set_option maxRecDepth 100000 in
private theorem h_thirtyFour_le : h 34 ≤ 7 := by
  have h28 : h 28 ≤ 7 := (h_eq_seven (by decide) le_rfl).le
  have h29 := extend_seven (M := 29) h28 (by decide +kernel)
  have h30 := extend_seven (M := 30) h29 (by decide +kernel)
  have h31 := extend_seven (M := 31) h30 (by decide +kernel)
  have h32 := extend_seven (M := 32) h31 (by decide +kernel)
  have h33 := extend_seven (M := 33) h32 (by decide +kernel)
  exact extend_seven (M := 34) h33 (by decide +kernel)

/-- Seven marks fit at 26, and the search excludes eight through 34. -/
theorem h_eq_seven_of_le_thirtyFour {N : ℕ} (h1 : 26 ≤ N) (h2 : N ≤ 34) : h N = 7 :=
  le_antisymm ((h_mono h2).trans h_thirtyFour_le) (seven_le_h_twentySix.trans (h_mono h1))

end ErdosSwarm.Erdos30
