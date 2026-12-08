import ErdosSwarm.Erdos28WeakSidonDeletion

/-!
# Weak Sidon color classes with a bound on every prefix

Fix one increasing pair for each sum in a finite set of naturals. Join the
endpoints of every other increasing pair. In increasing order, color each
vertex with a color unused by its smaller neighbors whenever one is available.
Each color class is weak Sidon. A discarded vertex at most `N` accounts for
at least `q` distinct surplus pairs with sum at most `2N`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset
open scoped Classical

private theorem exists_partial_coloring {q : ℕ} (hq : 0 < q) (R : ℕ → ℕ → Prop)
    [DecidableRel R] (S : Finset ℕ) :
    ∃ G ⊆ S, ∃ f : ℕ → Fin q,
      (∀ a ∈ G, ∀ b ∈ G, a < b → R a b → f a ≠ f b) ∧
      ∀ b ∈ S, b ∉ G → q ≤ (S.filter fun a => a < b ∧ R a b).card := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, Subset.rfl, fun _ => ⟨0, hq⟩, by simp, by simp⟩
  | insert b S hmax ih =>
    obtain ⟨G, hGS, f, hf, hdiscard⟩ := ih
    have hmono := fun x => card_le_card (filter_subset_filter (fun a => a < x ∧ R a x)
      (subset_insert b S))
    let used := (G.filter fun a => a < b ∧ R a b).image f
    by_cases hall : (univ : Finset (Fin q)) ⊆ used
    · refine ⟨G, hGS.trans (subset_insert b S), f, hf, ?_⟩
      intro y hy hyG
      rcases mem_insert.mp hy with rfl | hy
      · have hcard : q ≤ used.card := by simpa using card_le_card hall
        exact hcard.trans (card_image_le.trans
          (card_le_card (filter_subset_filter _ (hGS.trans (subset_insert y S)))))
      · exact (hdiscard y hy hyG).trans (hmono y)
    · obtain ⟨c, _, hc⟩ := not_subset.mp hall
      have hlt (x : ℕ) (hx : x ∈ G) := hmax x (hGS hx)
      refine ⟨insert b G, insert_subset_insert _ hGS, fun x => if x = b then c else f x, ?_, ?_⟩
      · intro x hx' y hy' hxy hR
        change (if x = b then c else f x) ≠ (if y = b then c else f y)
        rcases mem_insert.mp hx' with rfl | hx
        · rcases mem_insert.mp hy' with rfl | hy
          · exact (lt_irrefl _ hxy).elim
          · exact ((hlt _ hy).not_gt hxy).elim
        · rw [if_neg (hlt _ hx).ne]
          rcases mem_insert.mp hy' with rfl | hy
          · rw [if_pos rfl]
            exact fun h => hc (mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy, hR⟩, h⟩)
          · rw [if_neg (hlt _ hy).ne]
            exact hf x hx y hy hxy hR
      · intro y hy hyG
        have hyS := (mem_insert.mp hy).resolve_left fun h => hyG (mem_insert.mpr (.inl h))
        exact (hdiscard y hyS (fun h => hyG (mem_insert_of_mem h))).trans (hmono y)

/-- A single family of `q` disjoint weak Sidon subsets controls the number
of uncolored points in every positive prefix of `S`. -/
theorem exists_weakSidon_coloring_prefix (S : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∃ C : Fin q → Finset ℕ, (∀ i, C i ⊆ S) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧ (∀ i, IsWeakSidon (C i : Set ℕ)) ∧
      ∀ N : ℕ, 2 * q * ((S ∩ Icc 1 N).card - ∑ i, (C i ∩ Icc 1 N).card) ≤
        ∑ s ∈ range (2 * N + 1), (sumRep (S : Set ℕ) s - 2) := by
  let pairs (s : ℕ) := (S ×ˢ S).filter fun p => p.1 < p.2 ∧ p.1 + p.2 = s
  let keep (s : ℕ) : ℕ × ℕ := if h : (pairs s).Nonempty then h.choose else (0, 0)
  let R (a b : ℕ) := (a, b) ≠ keep (a + b)
  let pred (b : ℕ) := S.filter fun a => a < b ∧ R a b
  obtain ⟨good, hgood, f, hf, hdiscard⟩ := exists_partial_coloring hq R S
  let C (i : Fin q) := good.filter fun b => f b = i
  have kept {i : Fin q} {a b : ℕ} (ha : a ∈ C i) (hb : b ∈ C i) (hab : a < b) :
      (a, b) = keep (a + b) := by
    obtain ⟨ha', hai⟩ := mem_filter.mp ha
    obtain ⟨hb', hbi⟩ := mem_filter.mp hb
    exact by_contra fun h => hf a ha' b hb' hab h (hai.trans hbi.symm)
  refine ⟨C, fun i => (filter_subset _ good).trans hgood, ?_, ?_, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr fun a ha hb => hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  · intro i a ha b hb c hc d hd hab hcd hsum
    have sorted {x y : ℕ} (hx : x ∈ C i) (hy : y ∈ C i) (hxy : x ≠ y) :
        (min x y, max x y) = keep (x + y) := by
      rcases lt_or_gt_of_ne hxy with h | h
      · simpa only [min_eq_left h.le, max_eq_right h.le] using kept hx hy h
      · simpa only [min_eq_right h.le, max_eq_left h.le, Nat.add_comm y x] using kept hy hx h
    obtain ⟨hmin, hmax⟩ := Prod.mk.inj ((sorted ha hb hab).trans
      ((congrArg keep hsum).trans (sorted hc hd hcd).symm))
    omega
  · intro N
    let P := S ∩ Icc 1 N
    let G := good ∩ Icc 1 N
    have hGP : G ⊆ P := inter_subset_inter_right hgood
    have hcolors : ∑ i, (C i ∩ Icc 1 N).card = G.card := by
      have hfiber (i : Fin q) : C i ∩ Icc 1 N = G.filter fun b => f b = i := by
        ext b
        simp [C, G, and_right_comm]
      simp_rw [hfiber]
      simp [sum_card_fiberwise_eq_card_filter]
    have hcharge : q * (P.card - G.card) ≤ ∑ b ∈ P, (pred b).card := calc
      _ = ∑ _b ∈ P \ G, q := by simp [card_sdiff_of_subset hGP, Nat.mul_comm]
      _ ≤ ∑ b ∈ P \ G, (pred b).card := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hbP, hbG⟩ := mem_sdiff.mp hb
        obtain ⟨hbS, hbN⟩ := mem_inter.mp hbP
        exact hdiscard b hbS (fun h => hbG (mem_inter.mpr ⟨h, hbN⟩))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    -- Index each charged edge by its sum, keeping both endpoints for injectivity.
    let surplus (s : ℕ) := (pairs s).erase (keep s)
    have hedges : (P.sigma pred).card ≤ ((range (2 * N + 1)).sigma surplus).card := by
      apply card_le_card_of_injOn (fun p : Σ _ : ℕ, ℕ =>
        (⟨p.2 + p.1, (p.2, p.1)⟩ : Σ _ : ℕ, ℕ × ℕ))
      · rintro ⟨b, a⟩ hp
        obtain ⟨hb, ha⟩ := mem_sigma.mp hp
        obtain ⟨hbS, hbN⟩ := mem_inter.mp hb
        obtain ⟨haS, hab, hpair⟩ := mem_filter.mp ha
        have hbnd := (mem_Icc.mp hbN).2
        change a < b at hab
        change b ≤ N at hbnd
        exact mem_sigma.mpr ⟨mem_range.mpr (by dsimp; omega), mem_erase.mpr
          ⟨hpair, mem_filter.mpr ⟨mem_product.mpr ⟨haS, hbS⟩, hab, rfl⟩⟩⟩
      · rintro ⟨b, a⟩ _ ⟨d, c⟩ _ h
        have he := congrArg (fun p : Σ _ : ℕ, ℕ × ℕ => p.2) h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rfl
    have hcost (s : ℕ) : 2 * (surplus s).card ≤ sumRep (S : Set ℕ) s - 2 := by
      have hcount : (surplus s).card = strictSumCount S s - 1 := by
        rw [strictSumCount_eq_card_pairs]
        change ((pairs s).erase (keep s)).card = (pairs s).card - 1
        by_cases h : (pairs s).Nonempty
        · exact card_erase_of_mem (by simpa [keep, h] using h.choose_spec)
        · simp [not_nonempty_iff_eq_empty.mp h]
      rw [hcount, sumRep_eq_twice_strictSumCount]
      omega
    rw [hcolors, Nat.mul_assoc]
    simp only [card_sigma] at hedges
    exact (Nat.mul_le_mul_left 2 (hcharge.trans hedges)).trans (by
      rw [mul_sum]
      exact sum_le_sum fun s _ => hcost s)

end ErdosSwarm.Erdos28
