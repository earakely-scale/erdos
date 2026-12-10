import ErdosSwarm.Erdos28DigitWindows

/-!
# Enumerating digit bases for Erdős Problem 28

`digitBases q C` lists the subsets of `{0, …, q - 1}` that cover every digit by an
ordinary sum and have at most `C` ordered pairs in each residue class. These are the
hypotheses used by `feasible_digitBlock` to construct finite representation windows.
The enumeration formalizes the finite search in `experiments/erdos28/cap_four_moduli/`.

At step `k`, both summands of an ordinary representation of `k` have already been
decided. The search tests both extensions with `ok 0 C k`, then checks the
cyclic cap on completed sets. For a fixed residue and first digit the second digit
is unique, so each residue test needs just one pass through the set.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- Ordinary coverage and the cyclic ordered-pair cap for digits of radix `q`. -/
def GoodDigits (q C : ℕ) (D : Finset ℕ) : Prop :=
  D ⊆ range q ∧ (∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) ∧
    ∀ r < q, (digitResiduePairs q D r).card ≤ C

private def ordinaryPrefixes (C : ℕ) : ℕ → List (Finset ℕ)
  | 0 => [∅]
  | n + 1 => (ordinaryPrefixes C n).flatMap fun S =>
      [S, insert n S].filter (ok 0 C n)

private theorem ok_insert_iff {C r n : ℕ} (hr : r < n) (D : Finset ℕ) :
    ok 0 C r (insert n D) = true ↔ ok 0 C r D = true := by
  have heq : sumRep (↑(insert n D) : Set ℕ) r = sumRep (D : Set ℕ) r := by
    simpa only [union_singleton] using sumRep_union_of_lt D {n} (n := r) (by simpa using hr)
  rw [ok_iff, ok_iff, heq]

private theorem mem_ordinaryPrefixes (C n : ℕ) (D : Finset ℕ) :
    D ∈ ordinaryPrefixes C n ↔ D ⊆ range n ∧ ∀ r < n, ok 0 C r D = true := by
  induction n generalizing D with
  | zero => simp [ordinaryPrefixes]
  | succ n ih =>
    simp only [ordinaryPrefixes, List.mem_flatMap, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨S, hS, hchoice, hlast⟩
      obtain ⟨hsub, hprev⟩ := (ih S).mp hS
      have hext : D ⊆ insert n S ∧ ∀ r < n, ok 0 C r D = true := by
        rcases hchoice with rfl | rfl
        · exact ⟨subset_insert .., hprev⟩
        · exact ⟨Subset.rfl, fun r hr => (ok_insert_iff hr S).mpr (hprev r hr)⟩
      refine ⟨hext.1.trans (range_add_one ▸ insert_subset_insert n hsub), fun r hr => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl | hlt
      · exact hlast
      · exact hext.2 r hlt
    · rintro ⟨hsub, hvalid⟩
      have hsmall : D.erase n ⊆ range n := by
        intro d hd
        obtain ⟨hne, hd⟩ := mem_erase.mp hd
        have := mem_range.mp (hsub hd)
        exact mem_range.mpr (by omega)
      have hchoice : D = D.erase n ∨ D = insert n (D.erase n) := by
        by_cases hn : n ∈ D
        · exact Or.inr (insert_erase hn).symm
        · exact Or.inl (erase_eq_of_notMem hn).symm
      refine ⟨D.erase n, (ih _).mpr ⟨hsmall, fun r hr => ?_⟩, hchoice, hvalid n (by omega)⟩
      have h := hvalid r (by omega)
      rcases hchoice with he | he
      · rwa [← he]
      · exact (ok_insert_iff hr _).mp (he ▸ h)

private def complementDigit (q r a : ℕ) : ℕ :=
  if a ≤ r then r - a else q + r - a

private theorem add_mod_eq_iff {q r a b : ℕ} (hr : r < q) (ha : a < q) (hb : b < q) :
    (a + b) % q = r ↔ b = complementDigit q r a := by
  by_cases h : a + b < q
  · rw [Nat.mod_eq_of_lt h]
    unfold complementDigit
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : q ≤ a + b), Nat.mod_eq_of_lt (by omega : a + b - q < q)]
    unfold complementDigit
    split_ifs <;> omega

private theorem card_digitResiduePairs {q r : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) (hr : r < q) :
    (digitResiduePairs q D r).card = (D.filter fun a => complementDigit q r a ∈ D).card := by
  have parts {p : ℕ × ℕ} (hp : p ∈ digitResiduePairs q D r) :
      p.1 ∈ D ∧ p.2 ∈ D ∧ p.2 = complementDigit q r p.1 := by
    obtain ⟨hp, hmod⟩ := mem_filter.mp hp
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨ha, hb, (add_mod_eq_iff hr (mem_range.mp (hD ha)) (mem_range.mp (hD hb))).mp hmod⟩
  apply card_nbij' Prod.fst (fun a => (a, complementDigit q r a))
  · intro p hp
    obtain ⟨ha, hb, he⟩ := parts hp
    exact mem_filter.mpr ⟨ha, he ▸ hb⟩
  · intro a ha
    obtain ⟨ha, hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩,
      (add_mod_eq_iff hr (mem_range.mp (hD ha)) (mem_range.mp (hD hb))).mpr rfl⟩
  · intro p hp
    exact Prod.ext rfl (parts hp).2.2.symm
  · intro a _
    rfl

/-- List every digit basis of radix `q` with cyclic cap `C`. -/
def digitBases (q C : ℕ) : List (Finset ℕ) :=
  (ordinaryPrefixes C q).filter fun D =>
    decide (∀ r < q, (D.filter fun a => complementDigit q r a ∈ D).card ≤ C)

/-- The search returns exactly the sets satisfying the digit-block hypotheses. -/
theorem mem_digitBases_iff {q C : ℕ} {D : Finset ℕ} :
    D ∈ digitBases q C ↔ GoodDigits q C D := by
  simp only [digitBases, List.mem_filter, decide_eq_true_eq, mem_ordinaryPrefixes, GoodDigits]
  constructor
  · rintro ⟨⟨hD, hprev⟩, hcap⟩
    refine ⟨hD, fun r hr => ?_, fun r hr => (card_digitResiduePairs hD hr).le.trans (hcap r hr)⟩
    have hpos := ((ok_iff ..).mp (hprev r hr) (Nat.zero_le r)).1
    rw [← cnt_eq_sumRep] at hpos
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    obtain ⟨ha, hle, hb⟩ := mem_filter.mp ha
    exact ⟨a, ha, r - a, hb, by omega⟩
  · rintro ⟨hD, hcover, hcap⟩
    refine ⟨⟨hD, fun r hr => (ok_iff ..).mpr fun _ => ?_⟩,
      fun r hr => (card_digitResiduePairs hD hr).ge.trans (hcap r hr)⟩
    have hq : 0 < q := by omega
    have hlo := one_le_sumRep_digitBlock (k := 1) hq hcover (n := r) (by simpa using hr)
    have hhi := sumRep_digitBlock_le hq hD hcap 1 r
    simpa [digitBlock, image₂_singleton_left] using And.intro hlo hhi

end ErdosSwarm.Erdos28Windows
