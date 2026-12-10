import ErdosSwarm.Erdos28DigitCarries

/-!
# Small positive representation counts in radix digit blocks

Let `E_k(B)` count the targets with between one and `B` ordered representations
as a sum of two length-`k` numbers with digits in `D`. This count includes sums
with a carry beyond the highest digit.

In the carry recurrence, each represented target has a positive term. If the low
digit sum has just one representation, it is the double of a digit in `D`.
Otherwise its multiplicity is at least two and the upper target has at most
`B / 2` representations. Thus `E_(k+1)(B) ≤ |D| E_k(B) + 2q E_k(B / 2)`.
Iteration bounds `2^k E_k(B)` by `B^p (2|D| + 1)^k` whenever `4q ≤ 2^p`.
For a proper digit alphabet the resulting fraction of all targets below `q^k`
decays geometrically for each fixed cap. The statements also apply to alphabets
with missing sums and without the digit zero.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Targets with positive ordered count at most `B` in the entire sumset of the block. -/
def digitSmallTargets (q : ℕ) (D : Finset ℕ) (k B : ℕ) : Finset ℕ :=
  (range (2 * q ^ k)).filter fun n =>
    0 < cnt (digitBlock q D k) n ∧ cnt (digitBlock q D k) n ≤ B

theorem mem_digitSmallTargets {q k B n : ℕ} {D : Finset ℕ} :
    n ∈ digitSmallTargets q D k B ↔ n < 2 * q ^ k ∧
      0 < sumRep (digitBlock q D k : Set ℕ) n ∧ sumRep (digitBlock q D k : Set ℕ) n ≤ B := by
  simp [digitSmallTargets, cnt_eq_sumRep]

@[simp] theorem digitSmallTargets_cap_zero (q : ℕ) (D : Finset ℕ) (k : ℕ) :
    digitSmallTargets q D k 0 = ∅ := by
  ext n
  simp only [mem_digitSmallTargets, notMem_empty, iff_false]
  omega

/-- A positive term in the carry recurrence expresses the target as `q*t+s`.
Its low digit sum `s` and upper target `t` both have positive multiplicity. -/
private theorem exists_digit_term_of_mem {q k B n : ℕ} {D : Finset ℕ}
    (hq : 0 < q) (hD : D ⊆ range q) (hn : n ∈ digitSmallTargets q D (k + 1) B) :
    ∃ s t, s < 2 * q ∧ t < 2 * q ^ k ∧ q * t + s = n ∧
      0 < sumRep (D : Set ℕ) s ∧ 0 < sumRep (digitBlock q D k : Set ℕ) t ∧
      sumRep (D : Set ℕ) s * sumRep (digitBlock q D k : Set ℕ) t ≤ B := by
  let d := sumRep (D : Set ℕ)
  let R := sumRep (digitBlock q D k : Set ℕ)
  let t := n / q
  let r := n % q
  obtain ⟨hlt, hpos, hcap⟩ := mem_digitSmallTargets.mp hn
  have ht : t < 2 * q ^ k := Nat.div_lt_of_lt_mul
    (by simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hlt)
  have hr : r < q := Nat.mod_lt _ hq
  have hplace : q * t + r = n := Nat.div_add_mod _ _
  have hrec := sumRep_digitBlock_succ_eq hq hD k t r hr
  rw [hplace] at hrec
  change _ = d r * R t + (if t = 0 then 0 else d (q + r) * R (t - 1)) at hrec
  rcases Nat.eq_zero_or_pos (d r * R t) with hz | hp
  · rw [hz, zero_add] at hrec
    by_cases ht0 : t = 0
    · rw [if_pos ht0] at hrec
      omega
    · rw [if_neg ht0] at hrec
      have hp : 0 < d (q + r) * R (t - 1) := hrec ▸ hpos
      have hplace' : q * (t - 1) + (q + r) = n := calc
        q * (t - 1) + (q + r) = q * ((t - 1) + 1) + r := by ring
        _ = n := by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ht0)]
      exact ⟨q + r, t - 1, by omega, (Nat.sub_le t 1).trans_lt ht, hplace',
        Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp, hrec ▸ hcap⟩
  · exact ⟨r, t, by omega, ht, hplace, Nat.pos_of_mul_pos_right hp,
      Nat.pos_of_mul_pos_left hp, by change d r * R t ≤ B; omega⟩

/-- Conditioning on a low digit sum of multiplicity one or at least two bounds the
number of targets with positive count at most `B` in the next digit block. -/
theorem card_digitSmallTargets_succ_le {q : ℕ} {D : Finset ℕ}
    (hq : 0 < q) (hD : D ⊆ range q) (k B : ℕ) :
    (digitSmallTargets q D (k + 1) B).card ≤
      D.card * (digitSmallTargets q D k B).card +
        (2 * q) * (digitSmallTargets q D k (B / 2)).card := by
  let singles := image₂ (fun a t => q * t + 2 * a) D (digitSmallTargets q D k B)
  let multiples := image₂ (fun s t => q * t + s) (range (2 * q)) (digitSmallTargets q D k (B / 2))
  have hsub : digitSmallTargets q D (k + 1) B ⊆ singles ∪ multiples := by
    intro n hn
    obtain ⟨s, t, hs, ht, hplace, hd, hR, hprod⟩ := exists_digit_term_of_mem hq hD hn
    by_cases hone : sumRep (D : Set ℕ) s = 1
    · obtain ⟨heven, ha⟩ := (Erdos28.sumRep_odd_iff (D : Set ℕ) s).mp (hone ▸ odd_one)
      have heq : 2 * (s / 2) = s := by obtain ⟨u, hu⟩ := heven; omega
      rw [hone, one_mul] at hprod
      exact mem_union_left _ (mem_image₂.mpr ⟨s / 2, ha, t,
        mem_digitSmallTargets.mpr ⟨ht, hR, hprod⟩, by rwa [heq]⟩)
    · have htwo : 2 ≤ sumRep (D : Set ℕ) s := by omega
      have hhalf := (Nat.mul_le_mul_right (sumRep (digitBlock q D k : Set ℕ) t) htwo).trans hprod
      exact mem_union_right _ (mem_image₂.mpr ⟨s, mem_range.mpr hs, t,
        mem_digitSmallTargets.mpr ⟨ht, hR, by omega⟩, hplace⟩)
  calc
    _ ≤ (singles ∪ multiples).card := card_le_card hsub
    _ ≤ singles.card + multiples.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add (card_image₂_le _ _ _)
      (by simpa only [card_range] using
        card_image₂_le (fun s t => q * t + s) (range (2 * q)) (digitSmallTargets q D k (B / 2)))

/-- The finite bound is polynomial in the cap and geometric in the block length. -/
theorem two_pow_mul_card_digitSmallTargets_le {q : ℕ} {D : Finset ℕ}
    (hq : 0 < q) (hD : D ⊆ range q) {p : ℕ} (hp : 4 * q ≤ 2 ^ p) (k B : ℕ) :
    2 ^ k * (digitSmallTargets q D k B).card ≤ B ^ p * (2 * D.card + 1) ^ k := by
  induction k generalizing B with
  | zero =>
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    · have hsub : digitSmallTargets q D 0 B ⊆ {0} := by
        intro n hn
        by_contra h
        have hne : n ≠ 0 := by simpa using h
        have hpos := (mem_filter.mp hn).2.1
        simp [digitBlock, cnt, filter_singleton, hne] at hpos
      have hcard : (digitSmallTargets q D 0 B).card ≤ 1 := (card_le_card hsub).trans_eq (card_singleton _)
      simpa only [pow_zero, one_mul, mul_one] using hcard.trans (Nat.pow_pos hB (n := p))
  | succ k ih =>
    let E := fun b => (digitSmallTargets q D k b).card
    let H := 2 * D.card + 1
    have hhalf : (4 * q) * (B / 2) ^ p ≤ B ^ p := calc
      _ ≤ 2 ^ p * (B / 2) ^ p := Nat.mul_le_mul_right _ hp
      _ = (2 * (B / 2)) ^ p := (mul_pow ..).symm
      _ ≤ B ^ p := Nat.pow_le_pow_left (by omega) _
    calc
      _ ≤ 2 ^ (k + 1) * (D.card * E B + (2 * q) * E (B / 2)) :=
        Nat.mul_le_mul_left _ (card_digitSmallTargets_succ_le hq hD k B)
      _ = (2 * D.card) * (2 ^ k * E B) + (4 * q) * (2 ^ k * E (B / 2)) := by
        rw [pow_succ]
        ring
      _ ≤ (2 * D.card) * (B ^ p * H ^ k) + (4 * q) * ((B / 2) ^ p * H ^ k) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (ih B)) (Nat.mul_le_mul_left _ (ih (B / 2)))
      _ = ((2 * D.card) * B ^ p + (4 * q) * (B / 2) ^ p) * H ^ k := by ring
      _ ≤ ((2 * D.card) * B ^ p + B ^ p) * H ^ k :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left hhalf _)
      _ = B ^ p * (2 * D.card + 1) ^ (k + 1) := by rw [pow_succ]; dsimp [H]; ring

end ErdosSwarm.Erdos28Windows
