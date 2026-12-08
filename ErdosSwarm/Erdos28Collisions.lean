import ErdosSwarm.Erdos28
import ErdosSwarm.Erdos530Gap.Interval

/-!
# Repeated differences in a finite prefix for Erdős problem 28

Two different pairs at the same positive distance determine two representations of their
common cross sum. Each pair of distinct off-diagonal representations occurs twice this
way. A representation paired with a diagonal occurs once.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open Erdos530Gap (differenceStarts additiveQuadruples mem_additiveQuadruples)

private def strictSumStarts (S : Finset ℕ) (s : ℕ) : Finset ℕ :=
  S.filter fun a => 2 * a < s ∧ s - a ∈ S

/-- The number of representations `a + b = s` by elements of `S` with `a < b`. -/
def strictSumCount (S : Finset ℕ) (s : ℕ) : ℕ := (strictSumStarts S s).card

/-- The smaller summand specifies the whole strictly increasing pair. -/
theorem strictSumCount_eq_card_pairs (S : Finset ℕ) (s : ℕ) :
    strictSumCount S s = ((S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = s).card := by
  refine card_bij' (fun a _ => (a, s - a)) (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha, hlt, hb⟩ := mem_filter.mp ha
    simp only [mem_filter, mem_product]
    exact ⟨⟨ha, hb⟩, by omega, by omega⟩
  · rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb⟩, hab, hs⟩ := hp
    change a ∈ strictSumStarts S s
    exact mem_filter.mpr ⟨ha, by omega, by rwa [show s - a = b by omega]⟩
  · intros; rfl
  · rintro ⟨a, b⟩ hp
    have hs : a + b = s := (mem_filter.mp hp).2.2
    simp only [Prod.mk.injEq, true_and]
    omega

private theorem card_trichotomy {α : Type*} (T : Finset α) (f g : α → ℕ) :
    T.card = (T.filter (fun x => f x < g x)).card + (T.filter (fun x => g x < f x)).card +
      (T.filter (fun x => f x = g x)).card := by
  rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib,
    card_eq_sum_ones T]
  refine sum_congr rfl fun x _ => ?_
  rcases lt_trichotomy (f x) (g x) with h | h | h
  · simp [h, h.not_gt, h.ne]
  · simp [h]
  · simp [h, h.not_gt, h.ne']

/-- Every off-diagonal representation has two orientations and a diagonal has one. -/
theorem sumRep_eq_twice_strictSumCount (S : Finset ℕ) (s : ℕ) :
    sumRep (S : Set ℕ) s = 2 * strictSumCount S s + if ∃ a ∈ S, 2 * a = s then 1 else 0 := by
  let R := (antidiagonal s).filter fun p : ℕ × ℕ => p.1 ∈ S ∧ p.2 ∈ S
  have hR {a b : ℕ} : (a, b) ∈ R ↔ a + b = s ∧ a ∈ S ∧ b ∈ S := by simp [R]
  let up := R.filter fun p => p.1 < p.2
  let down := R.filter fun p => p.2 < p.1
  let diag := R.filter fun p => p.1 = p.2
  have hup : up.card = strictSumCount S s := by
    rw [strictSumCount_eq_card_pairs]
    congr 1
    ext ⟨a, b⟩
    simp only [up, mem_filter, hR, mem_product]
    tauto
  have hdown : down.card = up.card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp [down, up, R, and_comm, Nat.add_comm]
  have hdiag : diag.card = if ∃ a ∈ S, 2 * a = s then 1 else 0 := by
    split_ifs with h
    · obtain ⟨a, ha, hs⟩ := h
      have he : diag = {(a, a)} := by
        ext ⟨b, c⟩
        simp only [diag, mem_filter, hR, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hbc, _, _⟩, heq⟩
          exact ⟨by omega, by omega⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨by omega, ha, ha⟩, rfl⟩
      simp [he]
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a, b⟩ hp
      obtain ⟨hr, he⟩ := mem_filter.mp hp
      obtain ⟨hs, ha, _⟩ := hR.mp hr
      change a = b at he
      exact h ⟨a, ha, by omega⟩
  have hsplit : R.card = up.card + down.card + diag.card := card_trichotomy R Prod.fst Prod.snd
  have hrep : sumRep (S : Set ℕ) s = R.card := by
    rw [sumRep_def]
    congr 1
    ext p
    simp [R]
  omega

private def risingPairs (T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun p => p.1 < p.2

private theorem card_risingPairs (T : Finset ℕ) : (risingPairs T).card = T.card.choose 2 :=
  card_product_filter_lt

private theorem mem_risingPairs {T : Finset ℕ} {x y : ℕ} :
    (x, y) ∈ risingPairs T ↔ x ∈ T ∧ y ∈ T ∧ x < y := by
  simp [risingPairs, and_assoc]

/-- Each strictly increasing pair in the prefix has a unique positive difference below `N`. -/
theorem sum_card_differenceStarts_eq_choose {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    ∑ h ∈ Ico 1 N, (differenceStarts S h).card = S.card.choose 2 := by
  rw [← card_sigma, ← card_risingPairs]
  refine card_bij' (fun p _ => (p.2, p.2 + p.1)) (fun p _ => ⟨p.2 - p.1, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨h, x⟩ hp
    simp only [mem_sigma, mem_Ico, differenceStarts, mem_filter] at hp
    change (x, x + h) ∈ risingPairs S
    have hpos : 0 < h := hp.1.1
    exact mem_risingPairs.mpr ⟨hp.2.1, hp.2.2, by omega⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hlt⟩ := mem_risingPairs.mp hp
    have hyN := mem_range.mp (hS hy)
    simp only [mem_sigma, mem_Ico, differenceStarts, mem_filter]
    exact ⟨⟨by omega, by omega⟩, hx, by rwa [show x + (y - x) = y by omega]⟩
  · rintro ⟨h, x⟩ _
    simp
  · rintro ⟨x, y⟩ hp
    have hlt : x < y := (mem_filter.mp hp).2
    simp only [Prod.mk.injEq, true_and]
    omega

/-- Two distinct representations `(a,b)` and `(c,d)` of a positive difference, with `a < c`. -/
private def collisions (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (S ×ˢ (S ×ˢ (S ×ˢ S))).filter fun ⟨a, b, c, d⟩ => a < b ∧ a < c ∧ a + d = b + c

private theorem mem_collisions {S : Finset ℕ} {a b c d : ℕ} :
    (a, b, c, d) ∈ collisions S ↔
      a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ a < c ∧ a + d = b + c := by
  simp [collisions, and_assoc]

private theorem sum_choose_eq_card_collisions {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    ∑ h ∈ Ico 1 N, (differenceStarts S h).card.choose 2 = (collisions S).card := by
  simp_rw [← card_risingPairs]
  rw [← card_sigma]
  have hmem {h x y : ℕ} :
      (⟨h, x, y⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ (Ico 1 N).sigma (fun d => risingPairs (differenceStarts S d)) ↔
        (1 ≤ h ∧ h < N) ∧ (x ∈ S ∧ x + h ∈ S) ∧ (y ∈ S ∧ y + h ∈ S) ∧ x < y := by
    simp only [mem_sigma, mem_Ico, mem_risingPairs, differenceStarts, mem_filter]
  refine card_bij' (fun ⟨h, x, y⟩ _ => (x, x + h, y, y + h))
    (fun ⟨a, b, c, _⟩ _ => ⟨b - a, a, c⟩) ?_ ?_ ?_ ?_
  · rintro ⟨h, x, y⟩ hp
    obtain ⟨⟨hpos, _⟩, ⟨hx, hxh⟩, ⟨hy, hyh⟩, hxy⟩ := hmem.mp hp
    exact mem_collisions.mpr ⟨hx, hxh, hy, hyh, by omega, hxy, by omega⟩
  · rintro ⟨a, b, c, d⟩ hp
    obtain ⟨ha, hb, hc, hd, hab, hac, he⟩ := mem_collisions.mp hp
    have hbN := mem_range.mp (hS hb)
    refine hmem.mpr ⟨⟨by omega, by omega⟩, ⟨ha, ?_⟩, ⟨hc, ?_⟩, hac⟩
    · rwa [show a + (b - a) = b by omega]
    · rwa [show c + (b - a) = d by omega]
  · rintro ⟨h, x, y⟩ _
    simp
  · rintro ⟨a, b, c, d⟩ hp
    obtain ⟨_, _, _, _, hab, _, he⟩ := mem_collisions.mp hp
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by omega, by omega⟩

/-- Swapping the two inner elements accounts for the factor of two. Equal inner
elements give the progressions with midpoint in `S`. -/
private theorem card_collisions (S : Finset ℕ) :
    (collisions S).card = 2 * (additiveQuadruples S).card + ∑ a ∈ S, strictSumCount S (2 * a) := by
  let left := fun p : ℕ × ℕ × ℕ × ℕ => p.2.1
  let right := fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1
  have hlt : (collisions S).filter (fun p => left p < right p) = additiveQuadruples S := by
    ext ⟨a, b, c, d⟩
    simp only [mem_filter, mem_collisions, mem_additiveQuadruples, left, right]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, hab, _, he⟩, hbc⟩
      exact ⟨ha, hb, hc, hd, hab, hbc, by omega, he⟩
    · rintro ⟨ha, hb, hc, hd, hab, hbc, _, he⟩
      exact ⟨⟨ha, hb, hc, hd, hab, by omega, he⟩, hbc⟩
  have hgt : ((collisions S).filter (fun p => right p < left p)).card = (additiveQuadruples S).card := by
    let swap := fun (p : ℕ × ℕ × ℕ × ℕ) => (p.1, p.2.2.1, p.2.1, p.2.2.2)
    rw [← hlt]
    refine card_bij' (fun p _ => swap p) (fun p _ => swap p) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hp
      simpa [swap, left, right, mem_collisions, Nat.add_comm, and_left_comm, and_comm, and_assoc]
        using hp
    · rintro ⟨a, b, c, d⟩ hp
      simpa [swap, left, right, mem_collisions, Nat.add_comm, and_left_comm, and_comm, and_assoc]
        using hp
    · intros; rfl
    · intros; rfl
  have heq : ((collisions S).filter (fun p => left p = right p)).card =
      ∑ a ∈ S, strictSumCount S (2 * a) := by
    unfold strictSumCount
    rw [← card_sigma]
    refine card_bij' (fun ⟨a, b, _, _⟩ _ => ⟨b, a⟩)
      (fun ⟨b, a⟩ _ => (a, b, b, 2 * b - a)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b, c, d⟩ hp
      obtain ⟨hq, hbc⟩ := mem_filter.mp hp
      obtain ⟨ha, hb, _, hd, hab, _, he⟩ := mem_collisions.mp hq
      change b = c at hbc
      simp only [mem_sigma, strictSumStarts, mem_filter]
      exact ⟨hb, ha, by omega, by rwa [show 2 * b - a = d by omega]⟩
    · rintro ⟨b, a⟩ hp
      simp only [mem_sigma, strictSumStarts, mem_filter] at hp
      obtain ⟨hb, ha, hlt, hd⟩ := hp
      exact mem_filter.mpr ⟨mem_collisions.mpr ⟨ha, hb, hb, hd, by omega, by omega, by omega⟩, rfl⟩
    · rintro ⟨a, b, c, d⟩ hp
      obtain ⟨hq, hbc⟩ := mem_filter.mp hp
      obtain ⟨_, _, _, _, hab, _, he⟩ := mem_collisions.mp hq
      change b = c at hbc
      simp only [Prod.mk.injEq, true_and]
      exact ⟨hbc, by omega⟩
    · intros; rfl
  rw [card_trichotomy (collisions S) left right, hlt, hgt, heq, two_mul]

/-- Grouping the four strictly ordered entries by their common sum counts a pair of
different off-diagonal representations once. -/
theorem card_additiveQuadruples_eq_sum_choose {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    (additiveQuadruples S).card = ∑ s ∈ range (2 * N), (strictSumCount S s).choose 2 := by
  unfold strictSumCount
  simp_rw [← card_risingPairs]
  rw [← card_sigma]
  have hmem {s a b : ℕ} : (⟨s, a, b⟩ : Σ _ : ℕ, ℕ × ℕ) ∈
      (range (2 * N)).sigma (fun t => risingPairs (strictSumStarts S t)) ↔
      s < 2 * N ∧ (a ∈ S ∧ 2 * a < s ∧ s - a ∈ S) ∧ (b ∈ S ∧ 2 * b < s ∧ s - b ∈ S) ∧ a < b := by
    simp only [mem_sigma, mem_range, mem_risingPairs, strictSumStarts, mem_filter]
  refine card_bij' (fun ⟨a, b, _, d⟩ _ => ⟨a + d, a, b⟩)
    (fun ⟨s, a, b⟩ _ => (a, b, s - b, s - a)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hp
    obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, he⟩ := mem_additiveQuadruples.mp hp
    have haN := mem_range.mp (hS ha)
    have hdN := mem_range.mp (hS hd)
    refine hmem.mpr ⟨by omega, ⟨ha, by omega, ?_⟩, ⟨hb, by omega, ?_⟩, hab⟩
    · simpa using hd
    · rwa [show a + d - b = c by omega]
  · rintro ⟨s, a, b⟩ hp
    obtain ⟨_, ⟨ha, h2a, hd⟩, ⟨hb, h2b, hc⟩, hab⟩ := hmem.mp hp
    exact mem_additiveQuadruples.mpr ⟨ha, hb, hc, hd, hab, by omega, by omega, by omega⟩
  · rintro ⟨a, b, c, d⟩ hp
    obtain ⟨_, _, _, _, _, _, _, he⟩ := mem_additiveQuadruples.mp hp
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by omega, by omega⟩
  · rintro ⟨s, a, b⟩ hp
    obtain ⟨_, ⟨_, h2a, _⟩, _⟩ := hmem.mp hp
    have : a + (s - a) = s := by omega
    simp [this]

/-- Exact count of comparisons of pairs with the same positive difference in a prefix. -/
theorem sum_choose_two_differenceStarts_eq {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    ∑ h ∈ Ico 1 N, (differenceStarts S h).card.choose 2 =
      2 * (∑ s ∈ range (2 * N), (strictSumCount S s).choose 2) + ∑ a ∈ S, strictSumCount S (2 * a) := by
  rw [sum_choose_eq_card_collisions hS, card_collisions, card_additiveQuadruples_eq_sum_choose hS]

/-- There are at most `N - 1` positive differences. Each representation beyond the first
is counted by a comparison with another pair at that distance. -/
theorem choose_card_le_sum_collisions {S : Finset ℕ} {N : ℕ} (hS : S ⊆ range N) :
    S.card.choose 2 ≤ N - 1 + 2 * (∑ s ∈ range (2 * N), (strictSumCount S s).choose 2) +
      ∑ a ∈ S, strictSumCount S (2 * a) := by
  have hcount (n : ℕ) : n ≤ 1 + n.choose 2 := by
    cases n with
    | zero => decide
    | succ n => simp [Nat.choose_succ_succ, Nat.add_left_comm]
  calc
    S.card.choose 2 = ∑ h ∈ Ico 1 N, (differenceStarts S h).card :=
      (sum_card_differenceStarts_eq_choose hS).symm
    _ ≤ ∑ h ∈ Ico 1 N, (1 + (differenceStarts S h).card.choose 2) := sum_le_sum fun _ _ => hcount _
    _ = _ := by simp [sum_add_distrib, sum_choose_two_differenceStarts_eq hS, Nat.add_assoc]

end ErdosSwarm.Erdos28
