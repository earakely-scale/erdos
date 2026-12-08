import ErdosSwarm.Erdos28Mesh
import ErdosSwarm.Erdos28Tail

/-!
# Pair sums in prefixes of a Sidon set

Every sum below `N` uses two summands below `N`, and any two such summands
have sum below `2N`. For a Sidon set, distinct unordered pairs give distinct
sums. The two cutoffs therefore bracket the number of unordered pairs,
including pairs on the diagonal.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Pointwise

private def unorderedSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩

private theorem image_unorderedSum (S : Finset ℕ) : S.sym2.image unorderedSum = S + S := by
  rw [sym2_eq_image, image_image]
  exact image_add_product

/-- A finite Sidon set has one sum for each unordered pair, including each double. -/
theorem card_add_self_eq_choose_of_isSidon {S : Finset ℕ} (hS : IsSidon (S : Set ℕ)) :
    (S + S).card = (S.card + 1).choose 2 := by
  rw [← image_unorderedSum, ← card_sym2]
  apply card_image_of_injOn
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hab
  obtain ⟨hc, hd⟩ := mk_mem_sym2_iff.mp hcd
  exact Sym2.eq_iff.mpr (hS a ha c hc b hb d hd heq)

/-- A finite set is Sidon exactly when its sumset has one element per unordered pair. -/
theorem isSidon_iff_card_add_self_eq_choose (S : Finset ℕ) :
    IsSidon (S : Set ℕ) ↔ (S + S).card = (S.card + 1).choose 2 := by
  refine ⟨card_add_self_eq_choose_of_isSidon, ?_⟩
  intro hcard a ha c hc b hb d hd hsum
  rw [← image_unorderedSum, ← card_sym2] at hcard
  exact Sym2.eq_iff.mp ((card_image_iff.mp hcard)
    (mk_mem_sym2_iff.mpr ⟨ha, hb⟩) (mk_mem_sym2_iff.mpr ⟨hc, hd⟩) hsum)

/-- Every sum below `N` comes from an unordered pair in the same prefix. -/
theorem prefixCount_add_self_le_choose (A : Set ℕ) (N : ℕ) :
    prefixCount (A + A) N ≤ (prefixCount A N + 1).choose 2 := by
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  let S := hfin.toFinset
  have hcover : (A + A) ∩ Set.Iio N ⊆ ↑(S + S) := by
    rintro _ ⟨⟨a, ha, b, hb, rfl⟩, hn⟩
    exact add_mem_add (hfin.mem_toFinset.mpr ⟨ha, (Nat.le_add_right a b).trans_lt hn⟩)
      (hfin.mem_toFinset.mpr ⟨hb, (Nat.le_add_left b a).trans_lt hn⟩)
  calc
    prefixCount (A + A) N ≤ (S + S).card := by
      simpa only [prefixCount, Set.ncard_coe_finset] using
        Set.ncard_le_ncard hcover (S + S).finite_toSet
    _ ≤ S.sym2.card := by
      rw [← image_unorderedSum]
      exact card_image_le
    _ = (prefixCount A N + 1).choose 2 := by
      rw [card_sym2, prefixCount, Set.ncard_eq_toFinset_card _ hfin]

/-- All unordered pairs from a Sidon prefix give different sums below twice its cutoff. -/
theorem choose_le_prefixCount_add_self {A : Set ℕ} (hA : IsSidon A) (N : ℕ) :
    (prefixCount A N + 1).choose 2 ≤ prefixCount (A + A) (2 * N) := by
  have hfin : (A ∩ Set.Iio N).Finite := (Set.finite_Iio N).subset Set.inter_subset_right
  let S := hfin.toFinset
  have hS : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hA fun _ hx => (hfin.mem_toFinset.mp hx).1
  have hsubset : ↑(S + S) ⊆ (A + A) ∩ Set.Iio (2 * N) := by
    intro s hs
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨haA, haN⟩ := hfin.mem_toFinset.mp ha
    obtain ⟨hbA, hbN⟩ := hfin.mem_toFinset.mp hb
    exact ⟨Set.add_mem_add haA hbA, by
      simpa only [Set.mem_Iio, two_mul] using Nat.add_lt_add haN hbN⟩
  calc
    (prefixCount A N + 1).choose 2 = (S + S).card := by
      rw [card_add_self_eq_choose_of_isSidon hS, prefixCount, Set.ncard_eq_toFinset_card _ hfin]
    _ ≤ prefixCount (A + A) (2 * N) := by
      simpa only [prefixCount, Set.ncard_coe_finset] using
        Set.ncard_le_ncard hsubset ((Set.finite_Iio _).subset Set.inter_subset_right)

/-- The Sidon condition on natural numbers is equivalent to a global cap of two
on the ordered representation function. -/
theorem isSidon_iff_sumRep_le_two (A : Set ℕ) : IsSidon A ↔ ∀ n, sumRep A n ≤ 2 := by
  classical
  refine ⟨fun hA n => ?_, fun h => ?_⟩
  · rw [sumRep_def]
    let R := (antidiagonal n).filter fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A
    change R.card ≤ 2
    obtain hempty | ⟨⟨a, b⟩, hab⟩ := R.eq_empty_or_nonempty
    · simp [hempty]
    have mem_rep {x y : ℕ} : (x, y) ∈ R ↔ x + y = n ∧ x ∈ A ∧ y ∈ A := by simp [R]
    obtain ⟨hsum, ha, hb⟩ := mem_rep.mp hab
    apply le_trans (b := ({(a, b), (b, a)} : Finset (ℕ × ℕ)).card) _ card_le_two
    apply card_le_card
    rintro ⟨c, d⟩ hcd
    obtain ⟨hsum', hc, hd⟩ := mem_rep.mp hcd
    simpa only [mem_insert, mem_singleton, Prod.mk.injEq] using
      hA c hc a ha d hd b hb (hsum'.trans hsum.symm)
  · simpa using isSidon_tail_of_sumRep_le_two (M := 0) (fun n _ => h n)

end ErdosSwarm.Erdos28
