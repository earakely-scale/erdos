import ErdosSwarm

/-! Root-import checks for aliquot cycles with bounded decreases. -/

namespace CheckBoundedDecreases

open ErdosSwarm.Erdos955 Finset
open _root_.Erdos955 (s)
open scoped Classical

private abbrev bounded (B : ℕ) : Set ℕ := {n | n ≤ B * s n}
private abbrev smallPrime (B : ℕ) : Set ℕ := {n | ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ n}
private abbrev cycles (S : Set ℕ) : Set ℕ :=
  {n | (∃ j > 0, s^[j] n = n) ∧ ∀ k : ℕ, s^[k] n ∈ S}

private noncomputable def countBelow (A : Set ℕ) (X : ℕ) : ℕ :=
  ((range X).filter (· ∈ A)).card

example {B : ℕ} (hB : 1 ≤ B) {A : Set ℕ} (hA : A ⊆ bounded B) (X : ℕ) :
    countBelow (s '' A) X ≤ countBelow A (B * X) := card_image_s_le_of_bounded_decrease hB hA X

example (B : ℕ) (A : Set ℕ) : countBelow (s '' A) 0 = 0 ∧ countBelow A (B * 0) = 0 := by
  simp [countBelow]

-- At s(2) = 1 both strict cutoffs exclude equality and both counts increase at X = 2.
example : countBelow (s '' {2}) 1 = 0 ∧ countBelow {2} (2 * 1) = 0 ∧
    countBelow (s '' {2}) 2 = 1 ∧ countBelow {2} (2 * 2) = 1 := by
  norm_num [countBelow, _root_.Erdos955.s_two, Finset.filter_eq]

example {A : Set ℕ} {B : ℕ} (hB : 1 ≤ B) (hA : A ⊆ bounded B) (hz : A.HasDensity 0) :
    (s '' A).HasDensity 0 := hasDensity_zero_image_s_of_bounded_decrease hB hA hz

example {P : Set ℕ} (hP : Set.BijOn s P P) {B : ℕ} (hB : 1 ≤ B)
    (hdec : ∀ n ∈ P, n ≤ B * s n) : P.HasDensity 0 :=
  hasDensity_zero_of_aliquot_bijOn_bounded_decrease hP hB hdec

example (S : Set ℕ) : Set.BijOn s (cycles S) (cycles S) := bijOn_periodicAliquotWithin S
example {B : ℕ} (hB : 1 ≤ B) : (cycles (bounded B)).HasDensity 0 :=
  hasDensity_zero_periodic_aliquot_of_bounded_decrease hB
example {B : ℕ} (hB : 1 ≤ B) : (cycles (smallPrime B)).HasDensity 0 :=
  hasDensity_zero_periodic_aliquot_of_small_prime_divisor hB

private theorem cycles_two_iff {a b : ℕ} (ha : s a = b) (hb : s b = a) (S : Set ℕ) :
    a ∈ cycles S ↔ a ∈ S ∧ b ∈ S := by
  have hret : Function.IsPeriodicPt s 2 a := by
    change s (s a) = a
    rw [ha, hb]
  constructor
  · intro h
    exact ⟨h.2 0, ha ▸ (show s a ∈ S from h.2 1)⟩
  · rintro ⟨haS, hbS⟩
    refine ⟨⟨2, by decide, hret⟩, fun k => ?_⟩
    rw [← hret.iterate_mod_apply k]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simpa [hk] using haS
    · simpa [hk, ha] using hbS

private theorem amicable : s 220 = 284 ∧ s 284 = 220 := by decide +kernel

-- The first step from 220 satisfies B = 1, but the return step from 284 fails it.
example : 220 ∈ bounded 1 ∧ 220 ∉ cycles (bounded 1) ∧ 284 ∉ cycles (bounded 1) ∧
    220 ∈ cycles (bounded 2) ∧ 284 ∈ cycles (bounded 2) := by
  norm_num [cycles_two_iff amicable.1 amicable.2, cycles_two_iff amicable.2 amicable.1,
    bounded, amicable.1, amicable.2]

-- The prime 3 divides both members of this odd amicable pair.
example : Odd 12285 ∧ Odd 14595 ∧ 12285 ∈ cycles (smallPrime 3) ∧
    14595 ∈ cycles (smallPrime 3) := by
  obtain ⟨ha, hb⟩ : s 12285 = 14595 ∧ s 14595 = 12285 := by decide +kernel
  have h₁ : 12285 ∈ smallPrime 3 := ⟨3, by decide, le_rfl, by decide⟩
  have h₂ : 14595 ∈ smallPrime 3 := ⟨3, by decide, le_rfl, by decide⟩
  exact ⟨by decide, by decide, (cycles_two_iff ha hb _).2 ⟨h₁, h₂⟩,
    (cycles_two_iff hb ha _).2 ⟨h₂, h₁⟩⟩

-- Zero is fixed. Its decrease is bounded for every B, and 2 is its least prime divisor.
example (B : ℕ) : 0 ∈ cycles (bounded B) ∧ 0 ∉ cycles (smallPrime 1) ∧
    0 ∈ cycles (smallPrime 2) := by
  have h0 : s 0 = 0 := by decide
  have h₂ : 0 ∈ smallPrime 2 := ⟨2, Nat.prime_two, le_rfl, dvd_zero _⟩
  refine ⟨(cycles_two_iff h0 h0 _).2 (by simp [bounded]), fun h => ?_,
    (cycles_two_iff h0 h0 _).2 ⟨h₂, h₂⟩⟩
  obtain ⟨p, hp, hp₁, _⟩ := h.2 0
  exact hp.one_lt.not_ge hp₁

#print axioms card_image_s_le_of_bounded_decrease
#print axioms hasDensity_zero_image_s_of_bounded_decrease
#print axioms hasDensity_zero_of_aliquot_bijOn_bounded_decrease
#print axioms periodicAliquotWithin
#print axioms bijOn_periodicAliquotWithin
#print axioms hasDensity_zero_periodic_aliquot_of_bounded_decrease
#print axioms hasDensity_zero_periodic_aliquot_of_small_prime_divisor

end CheckBoundedDecreases
