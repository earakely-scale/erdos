import FormalConjecturesForMathlib.Combinatorics.Basic

/-! # Repeated differences in weak Sidon sets -/

namespace ErdosSwarm

open Finset

/-- Weak Sidon: sums of unordered pairs of distinct elements are distinct. -/
def IsWeakSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a ≠ b → c ≠ d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem IsWeakSidon.of_isSidon {α : Type*} [AddCommMonoid α] {A : Set α} (hA : IsSidon A) :
    IsWeakSidon A := by
  intro a ha b hb c hc d hd _ _ hsum
  exact hA a ha c hc b hb d hd hsum

theorem IsWeakSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α} (hB : IsWeakSidon B)
    (hAB : A ⊆ B) : IsWeakSidon A := by
  intro a ha b hb c hc d hd
  exact hB a (hAB ha) b (hAB hb) c (hAB hc) d (hAB hd)

theorem isWeakSidon_not_isSidon :
    IsWeakSidon ({0, 1, 2} : Set ℤ) ∧ ¬ IsSidon ({0, 1, 2} : Set ℤ) := by
  constructor
  · intro a ha b hb c hc d hd hab hcd hsum
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
    omega
  · intro h
    have := h 0 (by simp) 1 (by simp) 2 (by simp) 1 (by simp) (by norm_num)
    norm_num at this

/-- Two distinct representations of the same nonzero difference share an endpoint. -/
private theorem diff_pairs_overlap {S : Finset ℤ} (hS : IsWeakSidon (S : Set ℤ))
    {d u v : ℤ} (hd : d ≠ 0) (hu : u ∈ S.filter fun x => x - d ∈ S)
    (hv : v ∈ S.filter fun x => x - d ∈ S) (huv : u ≠ v) :
    u = v - d ∨ v = u - d := by
  obtain ⟨huS, hud⟩ := mem_filter.mp hu
  obtain ⟨hvS, hvd⟩ := mem_filter.mp hv
  by_contra! h
  have := hS u huS (v - d) hvd v hvS (u - d) hud h.1 h.2 (by omega)
  omega

theorem IsWeakSidon.card_filter_sub_mem_le_two {S : Finset ℤ} (hS : IsWeakSidon (S : Set ℤ))
    {d : ℤ} (hd : d ≠ 0) : (S.filter fun u => u - d ∈ S).card ≤ 2 := by
  by_contra! hcard
  obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ := two_lt_card.mp hcard
  have := diff_pairs_overlap hS hd hu hv huv
  have := diff_pairs_overlap hS hd hu hw huw
  have := diff_pairs_overlap hS hd hv hw hvw
  omega

theorem IsWeakSidon.card_repeated_diff_le {S : Finset ℤ} (hS : IsWeakSidon (S : Set ℤ)) :
    (((S ×ˢ S).image fun p => p.1 - p.2).filter fun d =>
      0 < d ∧ (S.filter fun u => u - d ∈ S).card = 2).card ≤ S.card := by
  classical
  let repeated := ((S ×ˢ S).image fun p => p.1 - p.2).filter fun d =>
    0 < d ∧ (S.filter fun u => u - d ∈ S).card = 2
  change repeated.card ≤ S.card
  -- A repeated difference gives a three-term progression centered in S.
  have midpoint (d : ℤ) (hd : d ∈ repeated) : ∃ m ∈ S, m - d ∈ S ∧ m + d ∈ S := by
    obtain ⟨hpos, hcard⟩ := (mem_filter.mp hd).2
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (Nat.one_lt_two.trans_eq hcard.symm)
    obtain ⟨huS, hud⟩ := mem_filter.mp hu
    obtain ⟨hvS, hvd⟩ := mem_filter.mp hv
    rcases diff_pairs_overlap hS hpos.ne' hu hv huv with h | h
    · exact ⟨u, huS, hud, by rwa [eq_sub_iff_add_eq.mp h]⟩
    · exact ⟨v, hvS, hvd, by rwa [eq_sub_iff_add_eq.mp h]⟩
  -- The two endpoints sum to twice the midpoint, so it determines the positive difference.
  choose! mid hmid hleft hright using midpoint
  apply card_le_card_of_injOn mid (fun d hd => hmid d hd)
  intro d hd e he hsame
  have hdpos : 0 < d := (mem_filter.mp hd).2.1
  have hepos : 0 < e := (mem_filter.mp he).2.1
  have := hS _ (hleft d hd) _ (hright d hd) _ (hleft e he) _ (hright e he)
    (by omega) (by omega) (by omega)
  omega

end ErdosSwarm
