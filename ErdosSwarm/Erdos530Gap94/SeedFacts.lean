import ErdosSwarm.Erdos530Gap94.Data
import ErdosSwarm.Erdos530Gap103.IncidenceDiscard

/-!
# The seed difference graph for Erdős #530

In the first reduction of `experiments/erdos530/upper-slope/NOTES.md` §1,
an ordered edge on the remaining vertices corresponds to one off-diagonal
collision of sums with a Sidon seed. Counting these collisions gives the
energy used in the first covering step.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap96 (diffCount)
open ErdosSwarm.Erdos530Gap103 (adjacentPairs)
open ErdosSwarm.Erdos530Gap103.Discard (sidon_diff sidon_sum)
open scoped Pointwise

private def seedPairs (T : Finset ℕ) (x y : ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ T).filter fun p => p.1 + x = p.2 + y

private lemma mem_seedPairs {T : Finset ℕ} {a b x y : ℕ} :
    (a, b) ∈ seedPairs T x y ↔ a ∈ T ∧ b ∈ T ∧ a + x = b + y := by
  simp [seedPairs, and_assoc]

private lemma diffCount_dist_eq_card (T : Finset ℕ) (x y : ℕ) :
    diffCount T (Nat.dist x y) = (seedPairs T x y).card := by
  unfold diffCount seedPairs
  rcases le_total x y with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    congr 1
    apply filter_congr
    rintro ⟨a, b⟩ _
    change (a = b + (y - x)) ↔ a + x = b + y
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨a, b⟩
    simp only [mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk]
    constructor <;> rintro ⟨⟨ha, hb⟩, he⟩ <;> exact ⟨⟨hb, ha⟩, by omega⟩

private lemma adj_iff_seedPairs {T : Finset ℕ} {x y : ℕ} (hxy : x ≠ y) :
    (seedGraph T).Adj x y ↔ (seedPairs T x y).Nonempty := by
  change (x ≠ y ∧ 0 < diffCount T (Nat.dist x y)) ↔ _
  rw [and_iff_right hxy, diffCount_dist_eq_card, card_pos]

open scoped Classical in
private lemma card_seedPairs {T : Finset ℕ} (hs : IsSidon (T : Set ℕ)) (x y : ℕ) :
    (seedPairs T x y).card = (if x = y then T.card else 0) +
      (if (seedGraph T).Adj x y then 1 else 0) := by
  by_cases hxy : x = y
  · subst y
    simp [seedPairs, ← diag_eq_filter]
  · have hone : (seedPairs T x y).card ≤ 1 := by
      apply card_le_one.mpr
      rintro ⟨a, b⟩ hp ⟨c, d⟩ hq
      obtain ⟨ha, hb, hab⟩ := mem_seedPairs.mp hp
      obtain ⟨hc, hd, hcd⟩ := mem_seedPairs.mp hq
      obtain ⟨hac, hbd⟩ := sidon_diff hs ha hb hc hd (by omega) (by omega)
      exact Prod.ext hac hbd
    have hpos := (adj_iff_seedPairs (T := T) hxy).trans card_pos.symm
    by_cases hadj : (seedGraph T).Adj x y
    · simpa only [if_neg hxy, if_pos hadj, zero_add] using le_antisymm hone (hpos.mp hadj)
    · simpa only [if_neg hxy, if_neg hadj, add_zero] using Nat.eq_zero_of_not_pos (hpos.not.mp hadj)

/-- The diagonal contributes one collision per pair in `T × U`. Every ordered
edge in `U` contributes one further collision by uniqueness of Sidon differences. -/
theorem addEnergy_eq_card_add_adjacentPairs {T : Finset ℕ} (hs : IsSidon (T : Set ℕ))
    (U : Finset ℕ) :
    T.addEnergy U = T.card * U.card + (adjacentPairs (seedGraph T) U).card := by
  classical
  calc
    T.addEnergy U = ∑ xy ∈ U ×ˢ U, (seedPairs T xy.1 xy.2).card := by
      rw [addEnergy, card_filter, sum_product, sum_comm]
      simp only [seedPairs, card_filter]
    _ = _ := by
      simp_rw [card_seedPairs hs]
      rw [sum_add_distrib, ← sum_filter, ← diag_eq_filter, sum_const, diag_card, smul_eq_mul,
        Nat.mul_comm U.card T.card, adjacentPairs, card_filter]

/-- The seed difference graph leaves the rest of a Sidon target independent,
and its ordered edges control the number of collisions on any remainder. -/
theorem seed_facts : SeedFacts where
  independent hT hI := by
    intro x hx y hy hxy hadj
    obtain ⟨⟨a, b⟩, hp⟩ := (adj_iff_seedPairs hxy).mp hadj
    obtain ⟨ha, hb, he⟩ := mem_seedPairs.mp hp
    obtain ⟨hxI, _⟩ := mem_sdiff.mp hx
    obtain ⟨hyI, hyT⟩ := mem_sdiff.mp hy
    rcases sidon_sum hI (hT ha) hxI (hT hb) hyI he with ⟨_, h⟩ | ⟨h, _⟩
    · exact hxy h
    · exact hyT (h ▸ ha)
  collisions {M} {T U} hT hs hU := by
    have hsum : T + U ⊆ host (2 * M) := by
      intro n hn
      obtain ⟨a, ha, x, hx, rfl⟩ := mem_add.mp hn
      obtain ⟨ha₁, haM⟩ := mem_Icc.mp (hT ha)
      obtain ⟨_, hxM⟩ := mem_Icc.mp (mem_sdiff.mp (hU hx)).1
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hsize : (T + U).card ≤ 2 * M := (card_le_card hsum).trans_eq (by simp [host])
    have h := (le_card_add_mul_addEnergy T U).trans (Nat.mul_le_mul_right (T.addEnergy U) hsize)
    rw [addEnergy_eq_card_add_adjacentPairs hs U] at h
    exact_mod_cast h

end ErdosSwarm.Erdos530Gap94
