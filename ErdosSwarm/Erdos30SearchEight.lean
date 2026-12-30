import ErdosSwarm.Erdos30
import ErdosSwarm.Erdos30SmallValues
import ErdosSwarm.Erdos30Search

/-!
# The maximum Sidon size is eight for interval lengths 35 through 44

If `h (M - 1) ≤ n`, then a Sidon set of `n + 1` marks in `[1, M]` contains both ends of the
interval. The search `noSpan` uses this in two ways, besides the width limits for each number of
remaining marks.

* The last position `E` is a mark. So a mark at `lo < E` also uses the difference `E - lo`, long
  before the search reaches `E`.
* The reflection `x ↦ M + 1 - x` is again such a set. One of the two has at most half of the marks
  in the last `c ≤ M / 2` positions, so only sets with at most `t` marks there are searched,
  where `n ≤ 2 * t`.

`h_le_of_noSpan` is the resulting bound on `h M`, for every `M`. We apply it for one `M` after the
other, since each step needs the bound at `M - 1`.
-/

namespace ErdosSwarm.Erdos30

open Finset

local notation "h" => _root_.Erdos30.h

/-- `WidthLimits [m₁, …, mₖ]`: an interval shorter than `mᵢ` holds at most `k - i` marks. -/
def WidthLimits : List ℕ → Prop
  | [] => True
  | m :: L => (∀ w < m, h w ≤ L.length) ∧ WidthLimits L

/-- Search for an exclusion of `L.length` more marks in the next `w` positions, where the last
position is a mark and the last `c` positions hold at most `t` marks. The bits of `R` are the
distances to earlier marks. Those of `D` are the differences used by two earlier marks, or by an
earlier mark and the last position. -/
def noSpan (c t : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | _, [], _, _ => false
  | 0, _ :: _, _, _ => true
  | w + 1, m :: L, R, D =>
    Nat.blt (w + 1) m || (Nat.ble (w + 1) c && Nat.ble t L.length) ||
      (noSpan c t w (m :: L) (2 * R) D &&
        ((Nat.blt 0 w && (!(Nat.beq (R &&& D) 0) || !(Nat.beq ((D ||| R) &&& 2 ^ w) 0))) ||
          noSpan c t w L (2 * (R ||| 1)) (D ||| R ||| 2 ^ w)))

/-- The marks from `lo` on fit into an interval of length `w`, after a translation. -/
private theorem card_from_le_h {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {lo w : ℕ}
    (hb : ∀ x ∈ S, x < lo + w) : (S.filter (lo ≤ ·)).card ≤ h w := by
  have hinj : Set.InjOn (fun x : ℕ => x + 1 - lo) (↑(S.filter (lo ≤ ·)) : Set ℕ) := by
    intro x hx y hy he
    have hx' := (mem_filter.mp (mem_coe.mp hx)).2
    have hy' := (mem_filter.mp (mem_coe.mp hy)).2
    dsimp only at he
    omega
  rw [← card_image_of_injOn hinj]
  apply card_le_h
  · simp only [IsSidon, mem_coe, mem_image, mem_filter]
    rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb, hb'⟩, rfl⟩
      _ ⟨c, ⟨hc, hc'⟩, rfl⟩ _ ⟨d, ⟨hd, hd'⟩, rfl⟩ he
    rcases hS a ha b hb c hc d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxS, hxlo⟩ := mem_filter.mp hx
    have := hb x hxS
    exact mem_Icc.mpr ⟨by omega, by omega⟩

/-- Every bit of `R` is the distance from an earlier mark to `lo`. -/
private def Dists (S : Finset ℕ) (lo R : ℕ) : Prop :=
  ∀ d, R.testBit d → 0 < d ∧ ∃ a ∈ S, a + d = lo

/-- Every bit of `D` is a difference of an earlier mark and another earlier mark or `E`. -/
private def Used (S : Finset ℕ) (E lo D : ℕ) : Prop :=
  ∀ d, D.testBit d → ∃ a ∈ S, a < lo ∧ a + d ∈ S ∧ (a + d < lo ∨ a + d = E)

private theorem dists_succ {S : Finset ℕ} {lo R : ℕ}
    (hR : ∀ d, R.testBit d → ∃ a ∈ S, a + d = lo) : Dists S (lo + 1) (2 * R) := by
  intro d hd
  change (2 ^ 1 * R).testBit d = true at hd
  rw [Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨a, ha, he⟩ := hR _ hd.2
  exact ⟨hd.1, a, ha, by omega⟩

private theorem and_eq_zero {x y : ℕ} (hxy : ∀ d, x.testBit d → y.testBit d → False) :
    x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.eq_false_iff]
  intro hd
  rw [Bool.and_eq_true] at hd
  exact hxy d hd.1 hd.2

/-- A mark at `lo < E` repeats no used difference. -/
private theorem dists_and_used {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {E lo R D : ℕ}
    (hlo : lo ∈ S) (hlt : lo < E) (hR : Dists S lo R) (hD : Used S E lo D) : R &&& D = 0 := by
  refine and_eq_zero fun d hr hd => ?_
  obtain ⟨hpos, a, ha, he⟩ := hR d hr
  obtain ⟨b, hb, hbl, hbd, hor⟩ := hD d hd
  rcases hS lo hlo a ha b hb (b + d) hbd (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- For a mark at `lo < E`, the difference `E - lo` is new. -/
private theorem used_and_last {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {lo w R D : ℕ}
    (hlo : lo ∈ S) (hw : 0 < w) (hE : lo + w ∈ S) (hR : Dists S lo R)
    (hD : Used S (lo + w) lo D) : (D ||| R) &&& 2 ^ w = 0 := by
  refine and_eq_zero fun d hd hp => ?_
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hp
  subst hp
  rw [Nat.testBit_or, Bool.or_eq_true] at hd
  rcases hd with hd | hr
  · obtain ⟨b, hb, hbl, hbd, _⟩ := hD w hd
    rcases hS lo hlo b hb (b + w) hbd (lo + w) hE (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  · obtain ⟨_, a, ha, he⟩ := hR w hr
    rcases hS lo hlo a ha lo hlo (lo + w) hE (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- **Soundness of the search.** Let `S` be a Sidon set with largest element `E` and at most `t`
elements in the last `c` positions up to `E`. If the search from `lo` succeeds, then `S` has fewer
than `L.length` elements from `lo` on. -/
private theorem noSpan_sound {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) {c t E : ℕ} (hE : E ∈ S)
    (hmax : ∀ x ∈ S, x ≤ E) (hct : (S.filter (E < · + c)).card ≤ t) {w lo R D : ℕ} {L : List ℕ}
    (hw : lo + w = E + 1) (hg : WidthLimits L) (hs : noSpan c t w L R D = true)
    (hR : Dists S lo R) (hD : Used S E lo D) : (S.filter (lo ≤ ·)).card < L.length := by
  have hb {lo w : ℕ} (hw : lo + w = E + 1) : ∀ x ∈ S, x < lo + w := fun x hx => by
    have := hmax x hx
    omega
  induction w generalizing L lo R D with
  | zero =>
    cases L with
    | nil => simp [noSpan] at hs
    | cons m L =>
      have := card_from_le_h hS (hb hw)
      rw [h_zero] at this
      exact this.trans_lt (Nat.succ_pos _)
  | succ w ih =>
    cases L with
    | nil => simp [noSpan] at hs
    | cons m L =>
      rw [noSpan, Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true, Bool.and_eq_true,
        Nat.ble_eq, Nat.ble_eq] at hs
      rcases hs with (hshort | ⟨hc, ht⟩) | ⟨hskip, htake⟩
      · exact Nat.lt_succ_of_le ((card_from_le_h hS (hb hw)).trans (hg.1 _ hshort))
      · refine Nat.lt_succ_of_le ((card_le_card fun x hx => ?_).trans (hct.trans ht))
        obtain ⟨hxS, hxl⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxS, by omega⟩
      have hD' : Used S E (lo + 1) D := by
        intro d hd
        obtain ⟨a, ha, hal, had, hor⟩ := hD d hd
        exact ⟨a, ha, by omega, had, by omega⟩
      by_cases hlo : lo ∈ S
      · have htake : noSpan c t w L (2 * (R ||| 1)) (D ||| R ||| 2 ^ w) = true := by
          rcases Nat.eq_zero_or_pos w with rfl | hpos
          · simpa using htake
          · obtain rfl : E = lo + w := by omega
            rw [dists_and_used hS hlo (by omega) hR hD, used_and_last hS hlo hpos hE hR hD] at htake
            simpa using htake
        have hR' : Dists S (lo + 1) (2 * (R ||| 1)) := by
          apply dists_succ
          intro d hd
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero] at hd
          rcases hd with hd | rfl
          · exact (hR d hd).2
          · exact ⟨lo, hlo, rfl⟩
        have hD'' : Used S E (lo + 1) (D ||| R ||| 2 ^ w) := by
          intro d hd
          rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
            Nat.testBit_two_pow, decide_eq_true_eq] at hd
          rcases hd with (hd | hr) | rfl
          · exact hD' d hd
          · obtain ⟨hpos, a, ha, he⟩ := hR d hr
            exact ⟨a, ha, by omega, he.symm ▸ hlo, by omega⟩
          · obtain rfl : E = lo + w := by omega
            exact ⟨lo, hlo, by omega, hE, .inr rfl⟩
        have heq : S.filter (lo ≤ ·) = insert lo (S.filter (lo + 1 ≤ ·)) := by
          ext x
          simp only [mem_filter, mem_insert]
          grind
        rw [heq, card_insert_of_notMem (by simp)]
        exact Nat.succ_lt_succ (ih (by omega) hg.2 htake hR' hD'')
      · have heq : S.filter (lo ≤ ·) = S.filter (lo + 1 ≤ ·) := by
          ext x
          simp only [mem_filter]
          grind
        rw [heq]
        exact ih (by omega) hg hskip (dists_succ fun d hd => (hR d hd).2) hD'

/-- **A successful search bounds `h M`.** Let `h (M - 1) ≤ n = L.length`. If the search over the
sets that contain `M` and have at most `t` elements in the last `c` positions succeeds, where
`2 * c ≤ M` and `n ≤ 2 * t`, then `h M ≤ n`. -/
theorem h_le_of_noSpan {M c t : ℕ} {L : List ℕ} (hprev : h (M - 1) ≤ L.length)
    (hg : WidthLimits L) (hc : 2 * c ≤ M) (ht : L.length ≤ 2 * t)
    (hs : noSpan c t M (M :: L) 0 0 = true) : h M ≤ L.length := by
  by_contra! hlt
  obtain ⟨F, hF, hFS, hFc⟩ := exists_eq_h M
  obtain ⟨S, hSF, hcard⟩ := exists_subset_card_eq (show L.length + 1 ≤ F.card by omega)
  have hS : IsSidon (S : Set ℕ) := Set.IsSidon.subset hFS (coe_subset.mpr hSF)
  have hI := hSF.trans hF
  -- the search excludes every set with few elements at the end
  have key : ∀ S : Finset ℕ, IsSidon (S : Set ℕ) → S ⊆ Icc 1 M → S.card = L.length + 1 →
      t < (S.filter (M < · + c)).card := by
    intro S hS hI hcard
    by_contra! hct
    have hM : M ∈ S := by
      by_contra hM
      have hsub : S ⊆ Icc 1 (M - 1) := fun x hx => by
        have h1 := mem_Icc.mp (hI hx)
        have h2 : x ≠ M := fun he => hM (he ▸ hx)
        exact mem_Icc.mpr ⟨h1.1, by omega⟩
      have := card_le_h hS hsub
      omega
    have hg' : WidthLimits (M :: L) :=
      ⟨fun _ hw => (h_mono (by omega)).trans hprev, hg⟩
    have := noSpan_sound hS hM (fun x hx => (mem_Icc.mp (hI hx)).2) hct (lo := 1)
      (Nat.add_comm 1 M) hg' hs (by simp [Dists]) (by simp [Used])
    rw [filter_true_of_mem fun x hx => (mem_Icc.mp (hI hx)).1, hcard] at this
    simp at this
  -- the reflection of `S`
  have hinj : Set.InjOn (fun x => M + 1 - x) (S : Set ℕ) := by
    intro x hx y hy he
    have h1 := mem_Icc.mp (hI (mem_coe.mp hx))
    have h2 := mem_Icc.mp (hI (mem_coe.mp hy))
    dsimp only at he
    omega
  have h1 := key S hS hI hcard
  have h2 := key (S.image fun x => M + 1 - x) (by
      simp only [IsSidon, mem_coe, mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ he
      have ha' := mem_Icc.mp (hI ha)
      have hb' := mem_Icc.mp (hI hb)
      have hc' := mem_Icc.mp (hI hc)
      have hd' := mem_Icc.mp (hI hd)
      rcases hS a ha b hb c hc d hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have := mem_Icc.mp (hI hx)
      exact mem_Icc.mpr ⟨by omega, by omega⟩)
    (by rw [card_image_of_injOn hinj, hcard])
  -- the last `c` positions of the reflection are the first `c` positions of `S`
  rw [filter_image] at h2
  have h3 := h2.trans_le card_image_le
  have h4 : Disjoint (S.filter (M < · + c)) (S.filter fun x => M < M + 1 - x + c) := by
    rw [disjoint_filter]
    intro x hx h5 h6
    have := mem_Icc.mp (hI hx)
    omega
  have h5 := card_le_card (union_subset (filter_subset (M < · + c) S)
    (filter_subset (fun x => M < M + 1 - x + c) S))
  rw [card_union_of_disjoint h4] at h5
  omega

private theorem limits_cons {L : List ℕ} {n : ℕ} (hu : h n ≤ L.length) (hg : WidthLimits L) :
    WidthLimits ((n + 1) :: L) :=
  ⟨fun _ hw => (h_mono (Nat.le_of_lt_succ hw)).trans hu, hg⟩

private theorem limits_five : WidthLimits [12, 7, 4, 2, 1] :=
  limits_cons h_eleven.le (limits_cons h_six.le (limits_cons h_three.le
    (limits_cons h_one.le (limits_cons h_zero.le trivial))))

private theorem step_five {M : ℕ} (hprev : h (M - 1) ≤ 5)
    (hs : noSpan (M / 2) 3 M [M, 12, 7, 4, 2, 1] 0 0 = true) : h M ≤ 5 :=
  h_le_of_noSpan hprev limits_five (Nat.mul_div_le M 2) (by decide) hs

set_option maxRecDepth 100000 in
private theorem limits_six : WidthLimits [18, 12, 7, 4, 2, 1] := by
  have h15 : h 15 ≤ 5 := (h_eq_five (by decide) le_rfl).le
  have h16 := step_five (M := 16) h15 (by decide +kernel)
  have h17 := step_five (M := 17) h16 (by decide +kernel)
  exact limits_cons h17 limits_five

private theorem limits_seven : WidthLimits [26, 18, 12, 7, 4, 2, 1] :=
  limits_cons (h_eq_six_of_le_twentyFive (by decide) le_rfl).le limits_six

private theorem step_seven {M : ℕ} (hprev : h (M - 1) ≤ 7)
    (hs : noSpan (M / 2) 4 M [M, 26, 18, 12, 7, 4, 2, 1] 0 0 = true) : h M ≤ 7 :=
  h_le_of_noSpan hprev limits_seven (Nat.mul_div_le M 2) (by decide) hs

set_option maxRecDepth 100000 in
private theorem limits_eight : WidthLimits [35, 26, 18, 12, 7, 4, 2, 1] := by
  have h28 : h 28 ≤ 7 := (h_eq_seven (by decide) le_rfl).le
  have h29 := step_seven (M := 29) h28 (by decide +kernel)
  have h30 := step_seven (M := 30) h29 (by decide +kernel)
  have h31 := step_seven (M := 31) h30 (by decide +kernel)
  have h32 := step_seven (M := 32) h31 (by decide +kernel)
  have h33 := step_seven (M := 33) h32 (by decide +kernel)
  have h34 := step_seven (M := 34) h33 (by decide +kernel)
  exact limits_cons h34 limits_seven

private theorem step_eight {M : ℕ} (hprev : h (M - 1) ≤ 8)
    (hs : noSpan (M / 2) 4 M [M, 35, 26, 18, 12, 7, 4, 2, 1] 0 0 = true) : h M ≤ 8 :=
  h_le_of_noSpan hprev limits_eight (Nat.mul_div_le M 2) (by decide) hs

set_option maxRecDepth 100000 in
private theorem h_fortyFour_le : h 44 ≤ 8 := by
  have h36 : h 36 ≤ 8 := (h_eq_eight (by decide) le_rfl).le
  have h37 := step_eight (M := 37) h36 (by decide +kernel)
  have h38 := step_eight (M := 38) h37 (by decide +kernel)
  have h39 := step_eight (M := 39) h38 (by decide +kernel)
  have h40 := step_eight (M := 40) h39 (by decide +kernel)
  have h41 := step_eight (M := 41) h40 (by decide +kernel)
  have h42 := step_eight (M := 42) h41 (by decide +kernel)
  have h43 := step_eight (M := 43) h42 (by decide +kernel)
  exact step_eight (M := 44) h43 (by decide +kernel)

/-- Eight marks fit at 35, and the search excludes nine through 44. -/
theorem h_eq_eight_of_le_fortyFour {N : ℕ} (h1 : 35 ≤ N) (h2 : N ≤ 44) : h N = 8 :=
  le_antisymm ((h_mono h2).trans h_fortyFour_le) (eight_le_h_thirtyFive.trans (h_mono h1))

end ErdosSwarm.Erdos30
