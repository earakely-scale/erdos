import ErdosSwarm.Erdos28DigitWindows
import Mathlib.Data.Nat.Digits.Defs

/-!
# Exact carry counts for digit blocks in Erdős problem 28

The product of ordinary digit counts gives the number of choices with no carries.
Each low-digit pair sends either zero or one carry to the upper digits. Splitting
the ordered representations by that carry gives an exact recurrence. Evaluating
a word keeps the counts for both possible incoming carries, including at a zero
target or with leading zero digits.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Ordered summand pairs whose sum, including an incoming carry `c`, is `n`. -/
private def carryPairs (S : Finset ℕ) (n c : ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter fun p => p.1 + p.2 + c = n

private theorem mem_carryPairs {S : Finset ℕ} {n c : ℕ} {p : ℕ × ℕ} :
    p ∈ carryPairs S n c ↔ p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 + p.2 + c = n := by
  simp [carryPairs, and_assoc]

private theorem card_carryPairs_zero (S : Finset ℕ) (n : ℕ) :
    (carryPairs S n 0).card = sumRep (S : Set ℕ) n := by
  classical
  rw [sumRep_def]
  congr 1
  ext p
  simp [mem_carryPairs, and_left_comm, and_comm]

private theorem card_carryPairs_one (S : Finset ℕ) (n : ℕ) :
    (carryPairs S n 1).card = if n = 0 then 0 else sumRep (S : Set ℕ) (n - 1) := by
  cases n with
  | zero => simp [carryPairs]
  | succ n =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_one_sub_one, ← card_carryPairs_zero]
    congr 1
    ext p
    simp [mem_carryPairs]

private theorem place_eq_iff {q x d y e : ℕ} (hq : 0 < q) (hd : d < q) (he : e < q) :
    q * x + d = q * y + e ↔ x = y ∧ d = e := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.mul_add_div hq, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he] using
                congrArg (· / q) h,
           by simpa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] using congrArg (· % q) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem split_sum_iff {q h s t r : ℕ} (hq : 0 < q) (hr : r < q) (hs : s < q + q) :
    q * h + s = q * t + r ↔ (s = r ∧ h = t) ∨ (s = q + r ∧ h + 1 = t) := by
  by_cases hsq : s < q
  · rw [place_eq_iff hq hsq hr]
    omega
  · have hlow : s - q < q := by omega
    rw [show q * h + s = q * (h + 1) + (s - q) by rw [Nat.mul_succ]; omega,
      place_eq_iff hq hlow hr]
    omega

/-- Low digits and upper summands recover the representation in each carry class. -/
private theorem card_carryPairs_step {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hD : D ⊆ range q) (H : Finset ℕ) (t r c : ℕ) (hr : r < q) (hc : c ≤ 1) :
    (carryPairs (image₂ (fun a d => q * a + d) H D) (q * t + r) c).card =
      (carryPairs D r c).card * (carryPairs H t 0).card +
      (carryPairs D (q + r) c).card * (carryPairs H t 1).card := by
  let straight := carryPairs D r c ×ˢ carryPairs H t 0
  let carried := carryPairs D (q + r) c ×ˢ carryPairs H t 1
  have sources (d e x y : ℕ) :
      ((d, e), (x, y)) ∈ straight ∪ carried ↔
        d ∈ D ∧ e ∈ D ∧ x ∈ H ∧ y ∈ H ∧ (q * x + d) + (q * y + e) + c = q * t + r := by
    simp only [straight, carried, mem_union, mem_product, mem_carryPairs, Nat.add_zero]
    rw [show (q * x + d) + (q * y + e) + c = q * (x + y) + (d + e + c) by ring]
    by_cases hd : d ∈ D <;> by_cases he : e ∈ D
    · have hlt := mem_range.mp (hD hd)
      have hlt' := mem_range.mp (hD he)
      rw [split_sum_iff hq hr (by omega)]
      tauto
    all_goals simp_all
  have count : (straight ∪ carried).card =
      (carryPairs (image₂ (fun a d => q * a + d) H D) (q * t + r) c).card := by
    apply card_bij (fun p _ => (q * p.2.1 + p.1.1, q * p.2.2 + p.1.2))
    · rintro ⟨⟨d, e⟩, x, y⟩ hp
      obtain ⟨hd, he, hx, hy, hn⟩ := (sources d e x y).mp hp
      exact mem_carryPairs.mpr ⟨mem_image₂_of_mem hx hd, mem_image₂_of_mem hy he, hn⟩
    · rintro ⟨⟨d, e⟩, x, y⟩ hp ⟨⟨d', e'⟩, x', y'⟩ hp' h
      obtain ⟨hd, he, _⟩ := (sources d e x y).mp hp
      obtain ⟨hd', he', _⟩ := (sources d' e' x' y').mp hp'
      obtain ⟨hx, hy⟩ := Prod.mk.inj h
      have h₁ := (place_eq_iff hq (mem_range.mp (hD hd)) (mem_range.mp (hD hd'))).mp hx
      have h₂ := (place_eq_iff hq (mem_range.mp (hD he)) (mem_range.mp (hD he'))).mp hy
      exact Prod.ext (Prod.ext h₁.2 h₂.2) (Prod.ext h₁.1 h₂.1)
    · rintro ⟨a, b⟩ hp
      obtain ⟨ha, hb, hn⟩ := mem_carryPairs.mp hp
      obtain ⟨x, hx, d, hd, rfl⟩ := mem_image₂.mp ha
      obtain ⟨y, hy, e, he, rfl⟩ := mem_image₂.mp hb
      exact ⟨((d, e), (x, y)), (sources d e x y).mpr ⟨hd, he, hx, hy, hn⟩, rfl⟩
  have disj : Disjoint straight carried := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have h := (mem_carryPairs.mp (mem_product.mp hp).1).2.2
    have h' := (mem_carryPairs.mp (mem_product.mp hp').1).2.2
    omega
  rw [← count, card_union_of_disjoint disj]
  simp only [straight, carried, card_product]

/-- Split representations by their low-digit carry for an arbitrary finite set of upper parts. -/
theorem sumRep_place_eq {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (H : Finset ℕ) (t r : ℕ) (hr : r < q) :
    sumRep (image₂ (fun a d => q * a + d) H D : Set ℕ) (q * t + r) =
      sumRep (D : Set ℕ) r * sumRep (H : Set ℕ) t +
      (if t = 0 then 0 else sumRep (D : Set ℕ) (q + r) * sumRep (H : Set ℕ) (t - 1)) := by
  have h := card_carryPairs_step hq hD H t r 0 hr (by decide)
  simp only [card_carryPairs_zero, card_carryPairs_one] at h
  by_cases ht : t = 0 <;> simpa only [ht, if_true, if_false, mul_zero] using h

/-- A low digit pair adding to `r` leaves the upper target at `t`. A pair adding
to `q + r` consumes one unit of the upper target. -/
theorem sumRep_digitBlock_succ_eq {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (k t r : ℕ) (hr : r < q) :
    sumRep (digitBlock q D (k + 1) : Set ℕ) (q * t + r) =
      sumRep (D : Set ℕ) r * sumRep (digitBlock q D k : Set ℕ) t +
      (if t = 0 then 0 else sumRep (D : Set ℕ) (q + r) *
        sumRep (digitBlock q D k : Set ℕ) (t - 1)) := by
  exact sumRep_place_eq hq hD (digitBlock q D k) t r hr

/-- Compute the two representation counts for a least-significant-first word.
The second count allows one incoming carry. Each step counts pairs over the single
digit alphabet with `cnt`. The empty word accepts only carry zero. -/
def digitCarryCounts (q : ℕ) (D : Finset ℕ) : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | r :: w =>
    let upper := digitCarryCounts q D w
    let predCount (s : ℕ) := if s = 0 then 0 else cnt D (s - 1)
    (cnt D r * upper.1 + cnt D (q + r) * upper.2,
     predCount r * upper.1 + predCount (q + r) * upper.2)

private theorem digitCarryCounts_pairs {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (w : List ℕ) (hw : ∀ r ∈ w, r < q) :
    digitCarryCounts q D w =
      ((carryPairs (digitBlock q D w.length) (Nat.ofDigits q w) 0).card,
       (carryPairs (digitBlock q D w.length) (Nat.ofDigits q w) 1).card) := by
  induction w with
  | nil => simp [digitCarryCounts, digitBlock, carryPairs, filter_singleton]
  | cons r w ih =>
    have hr := hw r (by simp)
    have htail := ih (fun s hs => hw s (by simp [hs]))
    have step (c : ℕ) (hc : c ≤ 1) :=
      card_carryPairs_step hq hD (digitBlock q D w.length) (Nat.ofDigits q w) r c hr hc
    simp only [digitCarryCounts, htail, List.length_cons, Nat.ofDigits_cons, add_comm r,
      digitBlock, step 0 (by decide), step 1 (by decide), card_carryPairs_zero, card_carryPairs_one,
      cnt_eq_sumRep]

/-- The two states count ordered representations at the word's value and its
predecessor, with zero in the predecessor state when the word represents zero. -/
theorem digitCarryCounts_eq {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (hD : D ⊆ range q)
    (w : List ℕ) (hw : ∀ r ∈ w, r < q) :
    digitCarryCounts q D w =
      (sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w),
       if Nat.ofDigits q w = 0 then 0 else
         sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w - 1)) := by
  rw [digitCarryCounts_pairs hq hD w hw, card_carryPairs_zero, card_carryPairs_one]

end ErdosSwarm.Erdos28Windows
