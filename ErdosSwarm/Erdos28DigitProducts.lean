import ErdosSwarm.Erdos28ExplicitDigitWindows
import Mathlib.Data.Nat.Digits.Defs

/-!
# Products of ordinary digit representation counts for Erdős Problem 28

For each target digit, choose an ordered pair of digits with that ordinary sum.
Concatenating the first and second components gives a block representation of the
whole word. The low digits and the upper parts of the summands recover every choice.

At digit `4` in radix `19` and digit `8` in radix `71`, the ordinary count already
attains the cyclic cap. Words repeating that digit attain the corresponding block cap
inside the window at every length.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Each ordinary representation of the low digit can extend each representation of
the upper part of the target. -/
theorem mul_sumRep_le_sumRep_digitBlock_succ {q : ℕ} {D : Finset ℕ}
    (hD : D ⊆ range q) (k n r : ℕ) :
    sumRep (D : Set ℕ) r * sumRep (digitBlock q D k : Set ℕ) n ≤
      sumRep (digitBlock q D (k + 1) : Set ℕ) (r + q * n) := by
  simp only [← cnt_eq_sumRep, cnt, ← card_product]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => q * p.2 + p.1)
  · rintro ⟨d, a⟩ hp
    obtain ⟨hd, ha⟩ := mem_product.mp hp
    obtain ⟨hd, hdr, he⟩ := mem_filter.mp hd
    obtain ⟨ha, han, hb⟩ := mem_filter.mp ha
    have hsum : q * a + d + (q * (n - a) + (r - d)) = r + q * n := by
      calc
        _ = q * (a + (n - a)) + (d + (r - d)) := by ring
        _ = _ := by rw [show a + (n - a) = n by omega, show d + (r - d) = r by omega, add_comm]
    refine mem_filter.mpr ⟨mem_image₂_of_mem ha hd, ?_, ?_⟩
    · change q * a + d ≤ r + q * n
      omega
    · change r + q * n - (q * a + d) ∈ digitBlock q D (k + 1)
      rw [show r + q * n - (q * a + d) = q * (n - a) + (r - d) by omega]
      exact mem_image₂_of_mem hb he
  · rintro ⟨d, a⟩ hp ⟨e, b⟩ hp' h
    change q * a + d = q * b + e at h
    have hd := mem_range.mp (hD (mem_filter.mp (mem_product.mp hp).1).1)
    have he := mem_range.mp (hD (mem_filter.mp (mem_product.mp hp').1).1)
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hd
    exact Prod.ext
      (by simpa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt he] using congrArg (· % q) h)
      (by simpa [Nat.mul_add_div hq, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt he]
        using congrArg (· / q) h)

/-- Independent ordinary digit choices give a product lower bound for the ordered
representation count. The first entry of `w` is the least significant. -/
theorem prod_sumRep_le_sumRep_digitBlock {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (w : List ℕ) :
    (w.map (sumRep (D : Set ℕ))).prod ≤
      sumRep (digitBlock q D w.length : Set ℕ) (Nat.ofDigits q w) := by
  induction w with
  | nil => simp [digitBlock, filter_singleton]
  | cons r w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.ofDigits_cons]
    exact (Nat.mul_le_mul_left _ ih).trans (mul_sumRep_le_sumRep_digitBlock_succ hD _ _ _)

/-- If one ordinary digit count attains the cyclic cap, repeating that digit
attains the block cap at a target below the radix power. -/
theorem digitBlock_replicate_peak {q C r : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hr : r < q) (hcap : ∀ s < q, (digitResiduePairs q D s).card ≤ C)
    (hcount : sumRep (D : Set ℕ) r = C) (k : ℕ) :
    Nat.ofDigits q (List.replicate k r) < q ^ k ∧
      sumRep (digitBlock q D k : Set ℕ) (Nat.ofDigits q (List.replicate k r)) = C ^ k := by
  constructor
  · have hw (s : ℕ) (hs : s ∈ List.replicate k r) : s < q := List.eq_of_mem_replicate hs ▸ hr
    simpa using Nat.ofDigits_lt_base_pow_length hq hw
  · apply le_antisymm (sumRep_digitBlock_le (by omega) hD hcap k _)
    simpa only [List.map_replicate, List.prod_replicate, List.length_replicate, hcount] using
      prod_sumRep_le_sumRep_digitBlock hD (List.replicate k r)

/-- The repeated digit `4` attains the cap of the radix-`19` witness. -/
theorem digits19_replicate_four_peak (k : ℕ) :
    Nat.ofDigits 19 (List.replicate k 4) < 19 ^ k ∧
      sumRep (digitBlock 19 digits19 k : Set ℕ) (Nat.ofDigits 19 (List.replicate k 4)) = 4 ^ k := by
  apply digitBlock_replicate_peak (by decide) digits19_subset (by decide) digits19_cap
  rw [← cnt_eq_sumRep]
  decide +kernel

/-- The repeated digit `8` attains the cap of the radix-`71` witness. -/
theorem digits71_replicate_eight_peak (k : ℕ) :
    Nat.ofDigits 71 (List.replicate k 8) < 71 ^ k ∧
      sumRep (digitBlock 71 digits71 k : Set ℕ) (Nat.ofDigits 71 (List.replicate k 8)) = 6 ^ k := by
  apply digitBlock_replicate_peak (by decide) digits71_subset (by decide) digits71_cap
  rw [← cnt_eq_sumRep]
  decide +kernel

end ErdosSwarm.Erdos28Windows
