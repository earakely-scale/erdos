import ErdosSwarm.Erdos530Gap428.Data

/-!
# The two coin outcomes for a pair of points in Erdős #530

Section 1 of `experiments/erdos530/upper-smaller-k/NOTES.md` lets one side of a cut
use every seed witness. The coin chooses which side. Across both choices, a fixed
ordered pair of distinct points contributes at most two common signed shifts to the
exceptional-set count. The original exceptional-set argument is in Lemma 4.3 of
[Phal and Gemini](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap428

open Finset

private lemma shift_witness {S : Finset ℕ} {left : ℕ → Bool} {free : Bool} {x : ℕ} {d : ℤ}
    (hd : d ∈ shifts S left free x) :
    ∃ a ∈ S, (left x = free ∨ left a = left x) ∧
      (if left x then (a : ℤ) - x else (x : ℤ) - a) = d := by
  obtain ⟨a, ha, had⟩ := mem_image.mp hd
  exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2, had⟩

/-- On the same side, the nonzero difference of the two points determines
the ordered pair of seed witnesses for each coin outcome. -/
private lemma same_side_card_le_one {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {left : ℕ → Bool} {x y : ℕ} (hxy : x ≠ y) (hside : left x = left y) (free : Bool) :
    (shifts S left free x ∩ shifts S left free y).card ≤ 1 := by
  apply card_le_one.mpr
  intro d hd e he
  obtain ⟨a, ha, _, had⟩ := shift_witness (mem_inter.mp hd).1
  obtain ⟨b, hb, _, hbd⟩ := shift_witness (mem_inter.mp hd).2
  obtain ⟨c, hc, _, hce⟩ := shift_witness (mem_inter.mp he).1
  obtain ⟨k, hk, _, hke⟩ := shift_witness (mem_inter.mp he).2
  cases hx : left x <;>
    simp [← hside, hx] at had hbd hce hke <;>
    rcases hsid a ha c hc k hk b hb (by omega) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- The distinct seed points occurring in representations of `n` as a seed sum. -/
private def summands (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter fun a => ∃ b ∈ S, a + b = n

private lemma summands_card_le_two {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (n : ℕ) :
    (summands S n).card ≤ 2 := by
  rcases (summands S n).eq_empty_or_nonempty with hempty | ⟨a, ha⟩
  · simp [hempty]
  obtain ⟨ha, b, hb, hab⟩ := mem_filter.mp ha
  refine (card_le_card (t := {a, b}) ?_).trans card_le_two
  intro c hc
  obtain ⟨hc, k, hk, hck⟩ := mem_filter.mp hc
  rcases hsid c hc a ha k hk b hb (hck.trans hab.symm) with h | h
  · simp [h.1]
  · simp [h.1]

/-- When the side of `y` is free, a common shift is determined by a summand
of `x + y` on the restricted side of `x`. -/
private lemma restricted_card_le (S : Finset ℕ) (left : ℕ → Bool) {x y : ℕ}
    (hside : left x ≠ left y) :
    (shifts S left (left y) x ∩ shifts S left (left y) y).card ≤
      ((summands S (x + y)).filter fun a => left a = left x).card := by
  let offset (a : ℕ) : ℤ := if left x then (a : ℤ) - x else (x : ℤ) - a
  refine (card_le_card (t := ((summands S (x + y)).filter
    fun a => left a = left x).image offset) ?_).trans card_image_le
  intro d hd
  obtain ⟨a, ha, hallowed, had⟩ := shift_witness (mem_inter.mp hd).1
  obtain ⟨b, hb, _, hbd⟩ := shift_witness (mem_inter.mp hd).2
  have hsum : a + b = x + y := by
    cases hx : left x <;> cases hy : left y <;> simp [hx, hy] at hside had hbd <;> omega
  exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_filter.mpr ⟨ha, b, hb, hsum⟩,
    hallowed.resolve_left hside⟩, had⟩

/-- For any fixed cut, the sum of the two coin outcomes for a pair is at most two.
On opposite sides, the outcomes charge disjoint subsets of the same unordered
seed pair. A repeated summand belongs to just one of these subsets. -/
theorem fair_coin_pair (S : Finset ℕ) (hsid : IsSidon (S : Set ℕ))
    (left : ℕ → Bool) {x y : ℕ} (hxy : x ≠ y) :
    (shifts S left true x ∩ shifts S left true y).card +
      (shifts S left false x ∩ shifts S left false y).card ≤ 2 := by
  by_cases hside : left x = left y
  · exact Nat.add_le_add (same_side_card_le_one hsid hxy hside true)
      (same_side_card_le_one hsid hxy hside false)
  have hxBound := restricted_card_le S left hside
  have hyBound := restricted_card_le S left (Ne.symm hside)
  rw [inter_comm, Nat.add_comm y x] at hyBound
  have hpartition := card_filter_add_card_filter_not (s := summands S (x + y))
    (fun a => left a = true)
  simp only [Bool.eq_false_eq_not_eq_true] at hpartition
  have htotal := summands_card_le_two hsid (x + y)
  cases hx : left x <;> cases hy : left y <;>
    simp [hx, hy] at hside hxBound hyBound <;> omega

end ErdosSwarm.Erdos530Gap428
