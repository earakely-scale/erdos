import ErdosSwarm.Erdos530Extract
import ErdosSwarm.Erdos530Grid

/-!
# A finite Sidon subset bound for Erdős Problem 530

The affine grid gives an explicit rounding error in the phased-map argument from
`experiments/erdos530/NOTES.md`.
-/

namespace ErdosSwarm.Erdos530

open Finset

private theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [DecidableRel p] :
    (∑ x ∈ s, ((t.filter (p x)).card : ℝ)) =
      ∑ y ∈ t, ((s.filter fun x => p x y).card : ℝ) := by
  simp_rw [Finset.natCast_card_filter]
  exact sum_comm

private theorem twice_card_increasingPairs (A : Finset ℤ) :
    2 * ((A ×ˢ A).filter fun p => p.1 < p.2).card = A.card * (A.card - 1) := by
  let L := (A ×ˢ A).filter fun p => p.1 < p.2
  let R := L.map (Equiv.prodComm ℤ ℤ).toEmbedding
  have hdisjoint : Disjoint L R := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, hyL, hxy⟩ := mem_map.mp (show x ∈ L.map _ from hy)
    change y.swap = x at hxy
    subst x
    have hlt : y.1 < y.2 := (mem_filter.mp hyL).2
    have hgt : y.2 < y.1 := (mem_filter.mp hx).2
    exact hlt.not_gt hgt
  have h : L ∪ R = A.offDiag := by
    ext ⟨a, b⟩
    simp only [mem_union, L, R, mem_map, mem_filter, mem_product, mem_offDiag,
      Equiv.toEmbedding_apply, Equiv.prodComm_apply]
    constructor
    · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, hlt⟩, heq⟩)
      · exact ⟨ha, hb, hab.ne⟩
      · cases heq
        exact ⟨hy, hx, hlt.ne'⟩
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨(b, a), ⟨⟨hb, ha⟩, hgt⟩, rfl⟩
  have hc := congrArg Finset.card h
  rw [card_union_of_disjoint hdisjoint, show R.card = L.card from card_map _,
    offDiag_card] at hc
  simpa [L, two_mul, Nat.mul_sub_left_distrib] using hc

/-- The finite-grid Sidon subset bound. For fixed `A` and `m`, the error tends to
zero as the prime grid size `P` increases. The grid consists of all affine maps over
`ZMod P`, and the hypothesis ensures that distinct members of `A` stay distinct there. -/
theorem exists_sidon_subset_grid {m P : ℕ} [NeZero m] [Fact P.Prime]
    (A : Finset ℤ) (S : Finset (ZMod m)) (hS : IsSidon (S : Set (ZMod m)))
    (hA : Set.InjOn (fun a : ℤ => (a : ZMod P)) (A : Set ℤ)) :
    ∃ T ⊆ A, IsSidon (T : Set ℤ) ∧
      (S.card : ℝ) / m * ((A.card : ℝ) / 2 - (A.card : ℝ) * (A.card - 1) / (8 * m)) -
        (S.card : ℝ) / m * ((A.card : ℝ) * m / P +
          (A.card : ℝ) * (A.card - 1) / 2 * (1 / (P : ℝ) + m / (P : ℝ)^2)) ≤ T.card := by
  classical
  let G := ZMod P × ZMod P
  let f (q : G) (a : ℤ) := q.1 * (a : ZMod P) + q.2
  let B (q : G) := A.filter fun a => gridRetained m (f q a)
  let label (q : G) (a : ℤ) := gridLabel m (f q a)
  let L := (A ×ˢ A).filter fun p => p.1 < p.2
  let D (q : G) := labelCollisions (B q) (label q)
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hP : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : P.Prime).pos
  have hL : (L.card : ℝ) = (A.card : ℝ) * (A.card - 1) / 2 := by
    by_cases h : A.card = 0
    · have he := card_eq_zero.mp h
      simp [he, L]
    · have hOne : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr h
      have hc := congrArg (fun n : ℕ => (n : ℝ)) (twice_card_increasingPairs A)
      push_cast [Nat.cast_sub hOne] at hc
      linarith [show (2 : ℝ) * L.card = _ from hc]
  have hB : (A.card : ℝ) * ((P : ℝ)^2 * (1 / 2 - (m : ℝ) / P)) ≤
      ∑ q : G, ((B q).card : ℝ) := by
    rw [show (∑ q : G, ((B q).card : ℝ)) =
      ∑ a ∈ A, ((gridRetaining m (a : ZMod P)).card : ℝ) by
        unfold B
        rw [sum_card_filter_swap]
        simp only [gridRetaining, f]
        rfl]
    simpa [nsmul_eq_mul] using
      (sum_le_sum fun a (_ : a ∈ A) => gridRetaining_card_lower hm (a : ZMod P))
  have hD : (∑ q : G, ((D q).card : ℝ)) ≤
      (L.card : ℝ) * ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by
    have hfilter (q : G) : D q = L.filter (fun p : ℤ × ℤ =>
        q ∈ gridColliding m (p.1 : ZMod P) (p.2 : ZMod P)) := by
      ext p
      have hq' := @mem_gridColliding P _ m (p.1 : ZMod P) (p.2 : ZMod P) q
      simp only [D, labelCollisions, L, B, label, f, mem_filter, mem_product, hq']
      tauto
    let colliding (p : ℤ × ℤ) := gridColliding m (p.1 : ZMod P) (p.2 : ZMod P)
    calc
      _ = ∑ q : G, ((L.filter fun p => q ∈ colliding p).card : ℝ) := by
        simp_rw [hfilter]
        rfl
      _ = ∑ p ∈ L, ((colliding p).card : ℝ) := by
        rw [sum_card_filter_swap]
        simp only [filter_mem_eq_inter, univ_inter]
      _ ≤ ∑ _p ∈ L, ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by
        apply sum_le_sum
        intro p hp
        have hp' : (p.1 ∈ A ∧ p.2 ∈ A) ∧ p.1 < p.2 := by
          simpa only [L, mem_filter, mem_product] using hp
        exact gridColliding_card_upper hm (fun he => hp'.2.ne (hA hp'.1.1 hp'.1.2 he))
      _ = _ := by simp [nsmul_eq_mul]
  let score (q : G) : ℝ := (B q).card - (D q).card
  obtain ⟨q, _, hq⟩ := exists_max_image univ score univ_nonempty
  have hmax : (∑ q : G, score q) ≤ (P : ℝ)^2 * score q := by
    simpa [G, ZMod.card, nsmul_eq_mul, pow_two] using sum_le_card_nsmul univ score (score q) hq
  have hscore : (A.card : ℝ) * (1 / 2 - (m : ℝ) / P) -
      (L.card : ℝ) * (m * (1 / (2 * m) + 1 / P)^2) ≤ score q := by
    apply le_of_mul_le_mul_left _ (pow_pos hP 2)
    calc
      _ = (A.card : ℝ) * ((P : ℝ)^2 * (1 / 2 - (m : ℝ) / P)) -
          (L.card : ℝ) * ((P : ℝ)^2 * m * (1 / (2 * m) + 1 / P)^2) := by ring
      _ ≤ (∑ q : G, ((B q).card : ℝ)) - (∑ q : G, ((D q).card : ℝ)) := sub_le_sub hB hD
      _ = ∑ q : G, score q := (sum_sub_distrib ..).symm
      _ ≤ _ := hmax
  obtain ⟨T, hTB, hTS, hT⟩ := exists_sidon_subset_of_freiman (B q) S (label q) hS
    (fun a ha b hb c hc d hd => gridLabel_freiman q.1 q.2 (mem_filter.mp ha).2
      (mem_filter.mp hb).2 (mem_filter.mp hc).2 (mem_filter.mp hd).2)
  refine ⟨T, hTB.trans (filter_subset _ _), hTS, ?_⟩
  have hsq : (m : ℝ) * (1 / (2 * m) + 1 / (P : ℝ))^2 =
      1 / (4 * m) + (1 / (P : ℝ) + m / (P : ℝ)^2) := by
    field_simp
    ring
  rw [hL, hsq] at hscore
  calc
    _ = (S.card : ℝ) / m * ((A.card : ℝ) * (1 / 2 - (m : ℝ) / P) -
          ((A.card : ℝ) * (A.card - 1) / 2) *
            (1 / (4 * m) + (1 / (P : ℝ) + m / (P : ℝ)^2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscore (by positivity)).trans hT

end ErdosSwarm.Erdos530
