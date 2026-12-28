import ErdosSwarm.Erdos530LabelLoads
import ErdosSwarm.Erdos530StoppedLeaves
import Mathlib.Algebra.Order.Chebyshev

/-!
# Erdős #530 in Lean P9eu: a large final leaf has a heavy edge label

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/LARGE_LEAF.md`, Lemma 2(c) for sums and
Theorem 4. A label of a pair `x < y` is its sum `x + y` or its difference `y - x`.

**Lean-checked here**, for `U ⊆ [1, M]` with `n` elements:
* `four_set_count_sum`: `(n(n-1))² ≤ 16 M N + 4 M n(n-1)`, where `N` is the number of additive
  four-sets of `U`. So `N` has order `n⁴ / M` once `n > (2 + ε) √M`.
* `exists_heavy_label_of_isStopped`: a stopped graph on such a `U` has a label shared by more than
  `θ` edges, unless `n` satisfies an explicit upper bound.
* `exists_heavy_label_of_mem_leavesT`: the same for the live set of the refiner's own final leaves.
  If `8 M L (θ + 2147 L²) + 4 M (n-1) < n(n-1)²`, some label is shared by more than `θ` edges.

**Proof.** At most `2M` sums occur, so by Cauchy-Schwarz many pairs of pairs have the same sum. Two
different pairs with one sum form a four-set, which arises from exactly two ordered pairs of pairs.
Then use the bounds of `Erdos530LabelLoads` and `Erdos530StoppedLeaves`.

**Not Lean-checked here:** that the edges with heavy labels form cliques after few deletions, which
is open. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap93 (leavesT Thresholds)

variable {G : SimpleGraph ℤ} {U : Finset ℤ} {R : Finset (Finset ℤ)} {M Δ t₃ t₄ Q θ : ℕ}

/-- The pairs `x < y` in `U`. -/
private def pairs (U : Finset ℤ) : Finset (ℤ × ℤ) := {p ∈ U ×ˢ U | p.1 < p.2}

private lemma mem_pairs {p : ℤ × ℤ} : p ∈ pairs U ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 := by
  simp [pairs]

private lemma two_mul_card_pairs (U : Finset ℤ) : 2 * #(pairs U) = #U * (#U - 1) := by
  have h1 : #{p ∈ U.offDiag | p.1 < p.2} + #{p ∈ U.offDiag | ¬ p.1 < p.2} = #U.offDiag :=
    card_filter_add_card_filter_not _
  have h2 : #{p ∈ U.offDiag | p.1 < p.2} = #(pairs U) := by
    congr 1
    ext p
    simp only [mem_filter, mem_offDiag, mem_pairs]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.ne⟩, h.2⟩⟩
  have h3 : #{p ∈ U.offDiag | ¬ p.1 < p.2} = #(pairs U) := by
    refine card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p hp
      rw [mem_coe, mem_filter, mem_offDiag] at hp
      rw [mem_coe, mem_pairs]
      exact ⟨⟨hp.1.2.1, hp.1.1⟩, lt_of_le_of_ne (not_lt.1 hp.2) (Ne.symm hp.1.2.2)⟩
    · intro p hp
      rw [mem_coe, mem_pairs] at hp
      rw [mem_coe, mem_filter, mem_offDiag]
      exact ⟨⟨hp.1.2, hp.1.1, hp.2.ne'⟩, not_lt.2 hp.2.le⟩
  rw [offDiag_card] at h1
  rw [Nat.mul_sub_one]
  omega

/-- Pairs of pairs with the same sum. -/
private def coll (U : Finset ℤ) : Finset ((ℤ × ℤ) × ℤ × ℤ) :=
  {k ∈ pairs U ×ˢ pairs U | k.1.1 + k.1.2 = k.2.1 + k.2.2}

private lemma mem_coll {k : (ℤ × ℤ) × ℤ × ℤ} : k ∈ coll U ↔
    (k.1 ∈ pairs U ∧ k.2 ∈ pairs U) ∧ k.1.1 + k.1.2 = k.2.1 + k.2.2 := by
  simp [coll]

private lemma sq_card_pairs_le (hU : U ⊆ Icc 1 (M : ℤ)) :
    #(pairs U) ^ 2 ≤ 2 * M * #(coll U) := by
  have hm : ∀ p ∈ pairs U, p.1 + p.2 ∈ Icc 1 ((2 * M : ℕ) : ℤ) := by
    intro p hp
    rw [mem_pairs] at hp
    have h1 := mem_Icc.1 (hU hp.1.1)
    have h2 := mem_Icc.1 (hU hp.1.2)
    rw [mem_Icc]
    omega
  have e1 := card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 + p.2)
    (s := pairs U) (t := Icc 1 ((2 * M : ℕ) : ℤ)) hm
  have e2 := card_eq_sum_card_fiberwise (f := fun k : (ℤ × ℤ) × ℤ × ℤ => k.1.1 + k.1.2)
    (s := coll U) (t := Icc 1 ((2 * M : ℕ) : ℤ)) fun k hk => hm _ (mem_coll.1 hk).1.1
  have e3 : ∀ c ∈ Icc 1 ((2 * M : ℕ) : ℤ), #{k ∈ coll U | k.1.1 + k.1.2 = c} =
      #{p ∈ pairs U | p.1 + p.2 = c} ^ 2 := by
    intro c _
    rw [sq, ← card_product]
    congr 1
    ext k
    simp only [mem_filter, mem_product, mem_coll]
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, e⟩; exact ⟨⟨a, e⟩, b, c ▸ e⟩
    · rintro ⟨⟨a, e⟩, b, c⟩; exact ⟨⟨⟨a, b⟩, e.trans c.symm⟩, e⟩
  have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 ((2 * M : ℕ) : ℤ))
    (f := fun c => #{p ∈ pairs U | p.1 + p.2 = c})
  rw [← e1, ← sum_congr rfl e3, ← e2, Int.card_Icc] at h
  rwa [add_sub_cancel_right, Int.toNat_natCast] at h

private lemma finite_fourSets (U : Finset ℤ) : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.Finite :=
  U.powerset.finite_toSet.subset fun _ hA => mem_powerset.2 hA.2

/-- Two nested pairs are determined by their four points and by which pair is outside. -/
private lemma nested_eq {a b c d a' b' c' d' : ℤ} (h1 : a < c) (h2 : c < d) (h3 : d < b)
    (i1 : a' < c') (i2 : c' < d') (i3 : d' < b')
    (e : ({a, b, c, d} : Finset ℤ) = {a', b', c', d'}) : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have ha := e.subset (show a ∈ _ by simp)
  have hb := e.subset (show b ∈ _ by simp)
  have hc := e.subset (show c ∈ _ by simp)
  have hd := e.subset (show d ∈ _ by simp)
  have ka := e.symm.subset (show a' ∈ _ by simp)
  have kb := e.symm.subset (show b' ∈ _ by simp)
  simp only [mem_insert, mem_singleton] at ha hb hc hd ka kb
  have r1 : a = a' := by omega
  have r2 : b = b' := by omega
  have r3 : c = c' := by omega
  exact ⟨r1, r2, r3, by omega⟩

private lemma card_coll_le (U : Finset ℤ) : #(coll U) ≤
    2 * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard + #(pairs U) := by
  classical
  let N := (finite_fourSets U).toFinset
  let D := {k ∈ coll U | k.1 = k.2}
  let F := {k ∈ coll U | ¬ k.1 = k.2}
  have hDF : #D + #F = #(coll U) := card_filter_add_card_filter_not _
  have hD : #D ≤ #(pairs U) := by
    refine card_le_card_of_injOn Prod.fst (fun k hk => ?_) fun k hk l hl h => ?_
    · exact (mem_coll.1 (mem_filter.1 hk).1).1.1
    · exact Prod.ext h ((mem_filter.1 hk).2.symm.trans (h.trans (mem_filter.1 hl).2))
  have hF : #F ≤ #(N ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun k => (({k.1.1, k.1.2, k.2.1, k.2.2} : Finset ℤ),
      decide (k.1.1 < k.2.1))) (fun k hk => ?_) fun k hk l hl h => ?_
    · obtain ⟨⟨a, b⟩, c, d⟩ := k
      obtain ⟨hk, h1⟩ := mem_filter.1 hk
      obtain ⟨⟨h4, h5⟩, h6⟩ := mem_coll.1 hk
      rw [mem_pairs] at h4 h5
      dsimp only at h4 h5 h6
      have h7 : a ≠ c := fun e => h1 (Prod.ext e (by dsimp only; omega))
      refine mem_coe.2 (mem_product.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨⟨a, b, c, d, rfl, ?_, h6⟩, ?_⟩, mem_univ _⟩)
      · have n1 : a ≠ b := by omega
        have n2 : a ≠ d := by omega
        have n3 : b ≠ c := by omega
        have n4 : b ≠ d := by omega
        have n5 : c ≠ d := by omega
        simp [card_insert_of_notMem, n1, n2, n3, n4, n5, h7]
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        exacts [h4.1.1, h4.1.2, h5.1.1, h5.1.2]
    · obtain ⟨⟨a, b⟩, c, d⟩ := k
      obtain ⟨⟨a', b'⟩, c', d'⟩ := l
      obtain ⟨hk, h1⟩ := mem_filter.1 hk
      obtain ⟨⟨h4, h5⟩, h6⟩ := mem_coll.1 hk
      obtain ⟨hl, i1⟩ := mem_filter.1 hl
      obtain ⟨⟨i4, i5⟩, i6⟩ := mem_coll.1 hl
      have h4 := (mem_pairs.1 h4).2
      have h5 := (mem_pairs.1 h5).2
      have i4 := (mem_pairs.1 i4).2
      have i5 := (mem_pairs.1 i5).2
      dsimp only at h4 h5 h6 i4 i5 i6
      have h7 : a ≠ c := fun e => h1 (Prod.ext e (by dsimp only; omega))
      have i7 : a' ≠ c' := fun e => i1 (Prod.ext e (by dsimp only; omega))
      simp only [Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨e, h8⟩ := h
      rcases lt_or_gt_of_ne h7 with p | p
      · have q := h8.1 p
        obtain ⟨rfl, rfl, rfl, rfl⟩ :=
          nested_eq p h5 (by omega) q i5 (by omega) e
        rfl
      · have q : c' < a' := by
          rcases lt_or_gt_of_ne i7 with q | q
          · exact absurd (h8.2 q) (by omega)
          · exact q
        have swap : ∀ x y z w : ℤ, ({x, y, z, w} : Finset ℤ) = {z, w, x, y} := fun x y z w => by
          ext t; simp only [mem_insert, mem_singleton]; tauto
        rw [swap a, swap a'] at e
        obtain ⟨rfl, rfl, rfl, rfl⟩ :=
          nested_eq p h4 (by omega) q i4 (by omega) e
        rfl
  have hN : #N = {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard :=
    (Set.ncard_eq_toFinset_card _ _).symm
  rw [card_product, hN, card_univ, Fintype.card_bool] at hF
  omega

/-- A set `U ⊆ [1, M]` with `n` elements has at least `(n(n-1))² / (16 M) - n(n-1) / 4` additive
four-sets. -/
theorem four_set_count_sum (hU : U ⊆ Finset.Icc 1 (M : ℤ)) :
    (#U * (#U - 1)) ^ 2 ≤ 16 * M * {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U}.ncard
      + 4 * M * (#U * (#U - 1)) := by
  have h1 := sq_card_pairs_le hU
  have h2 := Nat.mul_le_mul_left (2 * M) (card_coll_le U)
  rw [← two_mul_card_pairs]
  nlinarith

/-- A stopped graph on a large set has a sum or a difference shared by more than `θ` edges. -/
theorem exists_heavy_label_of_isStopped (h : IsStopped G U R Δ t₃ t₄)
    (hU : U ⊆ Finset.Icc 1 (M : ℤ))
    (hQ : {A : Finset ℤ | IsAdditiveFour A ∧ A ⊆ U ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b}.ncard ≤ Q)
    (hn : 8 * M * (2 * Q + (θ + 3 * (1 + t₄ + 2 * Δ + 2 * t₃)) * (#U * Δ))
      + 4 * M * (#U * (#U - 1)) < (#U * (#U - 1)) ^ 2) :
    (∃ c, θ < {p ∈ edgePairs G U | p.1 + p.2 = c}.ncard) ∨
      ∃ c, θ < {p ∈ edgePairs G U | p.2 - p.1 = c}.ncard := by
  by_contra hno
  push Not at hno
  have h1 := Nat.mul_le_mul_left (8 * M) (two_mul_four_sets_le_of_light h hQ hno.1 hno.2)
  have h2 := four_set_count_sum hU
  rw [← mul_assoc, show 8 * M * 2 = 16 * M by ring] at h1
  omega

/-- **A large final leaf has a heavy label.** Let `n` be the number of live sites of a final leaf of
the refiner with parameter `L ≥ 1024`, all in `[1, M]`. If
`8 M L (θ + 2147 L²) + 4 M (n-1) < n(n-1)²`, more than `θ` edges share a sum or a difference. -/
theorem exists_heavy_label_of_mem_leavesT {C : Finset ℕ} {L : ℕ} (hL : 1024 ≤ L) {P : Leaf}
    (hP : P ∈ leavesT C (Thresholds.final L)) (hM : P.live ⊆ Finset.Icc 1 M)
    (hn : 8 * M * L * (θ + 2147 * L ^ 2) + 4 * M * (#P.live - 1)
      < #P.live * (#P.live - 1) ^ 2) :
    (∃ c, θ < {p ∈ edgePairs (leafGraph P) (leafLive P) | p.1 + p.2 = c}.ncard) ∨
      ∃ c, θ < {p ∈ edgePairs (leafGraph P) (leafLive P) | p.2 - p.1 = c}.ncard := by
  obtain ⟨R, hR⟩ := exists_isStopped_of_mem_leavesT (by omega) hP
  have hU : leafLive P ⊆ Finset.Icc 1 (M : ℤ) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    have := mem_Icc.1 (hM ha)
    rw [Nat.castEmbedding_apply, mem_Icc]
    omega
  refine exists_heavy_label_of_isStopped hR hU (ncard_edgeFree_four_le hL hP) ?_
  have hc : #(leafLive P) = #P.live := card_map _
  rw [hc]
  have h0 : 0 < #P.live := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  generalize #P.live = n at *
  generalize n - 1 = k at *
  have h1 : 3 * (1 + 16 * L ^ 2 + 2 * L + 2 * (8 * L ^ 2)) ≤ 99 * L ^ 2 := by nlinarith
  calc 8 * M * (2 * (1024 * n * L ^ 3)
        + (θ + 3 * (1 + 16 * L ^ 2 + 2 * L + 2 * (8 * L ^ 2))) * (n * L)) + 4 * M * (n * k)
      ≤ 8 * M * (2 * (1024 * n * L ^ 3) + (θ + 99 * L ^ 2) * (n * L)) + 4 * M * (n * k) := by
        gcongr
    _ = n * (8 * M * L * (θ + 2147 * L ^ 2) + 4 * M * k) := by ring
    _ < n * (n * k ^ 2) := Nat.mul_lt_mul_of_pos_left hn h0
    _ = (n * k) ^ 2 := by ring

end ErdosSwarm.Erdos530HPerfect
