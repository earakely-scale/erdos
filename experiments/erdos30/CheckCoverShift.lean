import ErdosSwarm

/-! The shift criterion, with both boundary counts in the Fano plane. -/

open Finset ErdosSwarm.Erdos30

example {m : ℕ} [NeZero m] {S : Finset (ZMod m)} (hS : IsSidon (S : Set (ZMod m)))
    (hk : 2 ≤ S.card) {B : ℕ}
    (hc : ∀ (U : Finset (ZMod m)) (z : ZMod m),
      (∀ x, (∀ t ∈ U, x + t ∉ S) ↔ x = z) → B ≤ U.card)
    (T : Finset (ZMod m)) (hb : (T ∪ T.image (· + 1)).card ≤ B + 1)
    (hm : (T ∪ T.image (· + 1)).card < m) :
    (coverHoles S T).Nonempty ∧ B + 1 ≤ T.card + (coverHoles S T).card :=
  coverHoles_of_shift_union hS hk hc T isUnit_one hb hm

-- The one-hole bound for the accepted Singer construction yields this concrete threshold.
example (q : ℕ) (hq : IsPrimePow q) :
    let m := q ^ 2 + q + 1
    ∃ S : Finset (ZMod m), S.card = q + 1 ∧ IsSidon (S : Set (ZMod m)) ∧
      ∀ T : Finset (ZMod m), ∀ d : ZMod m, IsUnit d →
        (T ∪ T.image (· + d)).card ≤ 2 * q →
        (coverHoles S T).Nonempty ∧ 2 * q ≤ T.card + (coverHoles S T).card := by
  dsimp only
  obtain ⟨S, hs, hS, hc⟩ := exists_singer_sidon_cover q hq
  refine ⟨S, hs, hS, ?_⟩
  intro T d hd hb
  have hq' := hq.one_lt
  have hm : 2 * q < q ^ 2 + q + 1 := by nlinarith
  have eq : 2 * q - 1 + 1 = 2 * q := by omega
  rw [← eq]
  exact coverHoles_of_shift_union hS (by omega) (fun V z h => by
    have := hc V z h
    omega) T hd (by omega) (hb.trans_lt hm)

private def F : Finset (ZMod 7) := {0, 1, 3}

private theorem sidon_F : IsSidon (F : Set (ZMod 7)) := by
  simp only [F, IsSidon, mem_coe, mem_insert, mem_singleton]
  grind

private theorem one_hole_F (U : Finset (ZMod 7)) (z : ZMod 7)
    (h : ∀ x, (∀ t ∈ U, x + t ∉ F) ↔ x = z) : 3 ≤ U.card := by
  by_contra! hu
  have ht : ∀ T ∈ (univ : Finset (ZMod 7)).powersetCard 2, 2 ≤ (coverHoles F T).card := by
    decide +kernel
  obtain ⟨T, hsub, hu', hc⟩ := exists_subsuperset_card_eq (subset_univ U)
    (show U.card ≤ 2 by omega) (by decide)
  have hl : coverHoles F T ⊆ {z} := fun x hx =>
    mem_singleton.mpr ((h x).mp fun t h' => mem_coverHoles.mp hx t (hsub h'))
  have := (ht T (mem_powersetCard.mpr ⟨hu', hc⟩)).trans (card_le_card hl)
  simp at this

-- With B = 3 the conclusion is tight on three consecutive shifts.
example : let T : Finset (ZMod 7) := {0, 1, 2}
          (T ∪ T.image (· + 1)).card = 4 ∧ (coverHoles F T).Nonempty ∧
            T.card + (coverHoles F T).card = 4 ∧ (coverHoles F T).card = 1 := by
  dsimp only
  obtain ⟨hn, hl⟩ := coverHoles_of_shift_union sidon_F (by decide) one_hole_F {0, 1, 2}
    isUnit_one (by decide) (by decide)
  exact ⟨by decide, hn, Nat.le_antisymm (by decide) hl, by decide⟩

-- A union of size 5 already permits a full cover.
example : (F ∪ F.image (· + 1)).card = 5 ∧ (coverHoles F F).card = 0 := by
  decide

#print axioms card_union_of_minimal_cover
#print axioms coverHoles_of_shift_union
