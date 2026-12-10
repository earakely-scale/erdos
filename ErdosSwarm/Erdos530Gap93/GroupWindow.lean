import ErdosSwarm.Erdos530Gap93.Data
import ErdosSwarm.Erdos530Gap103.IncidenceList
import Mathlib.Algebra.Order.Chebyshev

/-!
# The group window for the 93/100 row of Erdős #530

Brief G2 of `PLAN.md` (slope2 Lemma 2), with the statement `GroupWindow` of `Data.lean`.

*Distance count.* Seed distances and the distances of the retained incidences `A` are
disjoint positive integers below `M`. The seed has at least `C(|S|,2) - V` distinct
distances. A distance carries at most two retained incidences, and an incidence `(u, a)`
sharing its distance has its partner's outsider `iso (g u) a` in the group of
`isoInv (g u)`: an isometry of `ℤ` is determined by two points. So at most `|B| H`
incidences are paired, and `|A| - |B| H / 2` distances are distinct.

*Weighted window.* For one group `B_t` with image `A_t = iso t B_t ⊆ S`, give the points of
`A_t ∪ B_t` weight `1/√2` and the rest of `S` weight one. Internal pairs of `B_t` at a
distance map to distinct pairs of `A_t`, so seed and group pairs weigh at most `r_S(d)`.
A retained cross distance is not a seed distance and carries weight at most one (a double
inside `B_t × S` has both seed points in `A_t`). Discarded incidences weigh at most one each.
Cauchy–Schwarz over the `M + D - 1` windows of length `D = ⌈θ M⌉` then gives the first bound.
Source: `experiments/erdos530/upper-slope2/NOTES.md` §1, Lemma 2.
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (iso isoInv iso_isoInv)
open ErdosSwarm.Erdos530Gap96 (diffCount)
open ErdosSwarm.Erdos530Gap94 (Matched)

open scoped Classical

noncomputable section

namespace GroupWindowProof

theorem natAbs_sub_eq_dist (a b : ℕ) : ((a : ℤ) - b).natAbs = Nat.dist a b := by
  unfold Nat.dist
  omega

/-- Two isometries of `ℤ` that agree at two distinct points are equal. -/
theorem iso_eq_of_two {g g' : Bool × ℤ} {z₁ z₂ : ℤ} (hz : z₁ ≠ z₂)
    (h₁ : iso g z₁ = iso g' z₁) (h₂ : iso g z₂ = iso g' z₂) : g = g' := by
  rcases g with ⟨s, c⟩
  rcases g' with ⟨s', c'⟩
  cases s <;> cases s' <;> simp only [iso, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
    true_and, Bool.true_eq_false, false_and] at h₁ h₂ ⊢ <;> omega

theorem iso_inj (g : Bool × ℤ) {x y : ℤ} (h : iso g x = iso g y) : x = y := by
  rw [← iso_isoInv g x, ← iso_isoInv g y, h]

/-- Ordered pairs of `S` at a positive distance `d`: twice `r_S(d)`. -/
theorem card_dist_eq (S : Finset ℕ) {d : ℕ} (hd : 0 < d) :
    ((S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d).card = 2 * diffCount S d := by
  have hsplit : ((S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d) =
      ((S ×ˢ S).filter fun p => p.1 = p.2 + d) ∪ ((S ×ˢ S).filter fun p => p.2 = p.1 + d) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_union, mem_product]
    rw [← and_or_left]
    refine and_congr_right fun _ => ?_
    unfold Nat.dist
    omega
  have hswap : ((S ×ˢ S).filter fun p => p.2 = p.1 + d).card =
      ((S ×ˢ S).filter fun p => p.1 = p.2 + d).card := by
    apply card_equiv (Equiv.prodComm ℕ ℕ)
    rintro ⟨x, y⟩
    simp [and_comm]
  rw [hsplit, card_union_of_disjoint, hswap]
  · unfold diffCount
    ring
  · rw [disjoint_filter]
    rintro ⟨x, y⟩ _ h1 h2
    simp only at h1 h2
    omega

/-- The ordered off-diagonal pairs of `S ⊆ [1, M]`, by distance. -/
theorem card_offDiag_eq (M : ℕ) {S : Finset ℕ} (hS : S ⊆ host M) :
    S.card * S.card - S.card = ∑ d ∈ Icc 1 M, 2 * diffCount S d := by
  rw [← offDiag_card, card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => Nat.dist p.1 p.2)
    (t := Icc 1 M)]
  · refine sum_congr rfl fun d hd => ?_
    rw [← card_dist_eq S (mem_Icc.mp hd).1]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    constructor
    · rintro ⟨⟨hx, hy, -⟩, h⟩
      exact ⟨⟨hx, hy⟩, h⟩
    · rintro ⟨⟨hx, hy⟩, h⟩
      refine ⟨⟨hx, hy, fun hxy => ?_⟩, h⟩
      subst hxy
      simp at h
      have := (mem_Icc.mp hd).1
      omega
  · rintro ⟨x, y⟩ hp
    rw [mem_coe, mem_offDiag] at hp
    have hx := mem_Icc.mp (hS hp.1)
    have hy := mem_Icc.mp (hS hp.2.1)
    have : x ≠ y := hp.2.2
    rw [mem_coe, mem_Icc]
    show 1 ≤ Nat.dist x y ∧ Nat.dist x y ≤ M
    unfold Nat.dist
    omega

/-- The distinct positive distances of `S`. -/
def seedDists (M : ℕ) (S : Finset ℕ) : Finset ℕ := (Icc 1 M).filter fun d => 0 < diffCount S d

theorem sum_diffCount_le (M : ℕ) (S : Finset ℕ) :
    ∑ d ∈ Icc 1 M, diffCount S d ≤
      (seedDists M S).card + ∑ d ∈ Icc 1 M, (diffCount S d - 1) := by
  rw [seedDists, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  split_ifs <;> omega

variable {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}

theorem dist_ne (hm : Matched S B A g) {p : ℕ × ℕ} (hp : p ∈ A) {a b : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) : Nat.dist a b ≠ Nat.dist p.1 p.2 := by
  have := hm.2.1 p hp a ha b hb
  rwa [natAbs_sub_eq_dist, natAbs_sub_eq_dist] at this

theorem partner (hm : Matched S B A g) {p r : ℕ × ℕ} (hp : p ∈ A) (hr : r ∈ A) (hne : p ≠ r)
    (hd : Nat.dist p.1 p.2 = Nat.dist r.1 r.2) :
    (r.1 : ℤ) = iso (g p.1) p.2 ∧ (r.2 : ℤ) = iso (g p.1) p.1 :=
  hm.2.2 p hp r hr hne (by rw [natAbs_sub_eq_dist, natAbs_sub_eq_dist, hd])

/-- Incidences sharing their distance with another retained incidence. -/
def paired (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  A.filter fun p => ∃ r ∈ A, r ≠ p ∧ Nat.dist r.1 r.2 = Nat.dist p.1 p.2

/-- The partner's outsider `iso (g u) a` of a paired incidence `(u, a)` lies in the group of
`isoInv (g u)`. -/
theorem partner_mem_group (hdisj : Disjoint B S) (hm : Matched S B A g) {q : ℕ × ℕ}
    (hq : q ∈ paired A) :
    ∃ v ∈ group S B g (isoInv (g q.1)), iso (g q.1) q.2 = (v : ℤ) := by
  obtain ⟨hqA, r, hrA, hrq, hd⟩ := mem_filter.mp hq
  obtain ⟨h1, h2⟩ := partner hm hqA hrA hrq.symm hd.symm
  obtain ⟨h3, h4⟩ := partner hm hrA hqA hrq hd
  have hr := mem_product.mp (hm.1 hrA)
  have hqm := mem_product.mp (hm.1 hqA)
  refine ⟨r.1, ?_, h1.symm⟩
  have hne : (r.2 : ℤ) ≠ r.1 := by
    intro h
    have : r.2 = r.1 := by exact_mod_cast h
    exact disjoint_left.mp hdisj hr.1 (this ▸ hr.2)
  have hg : g r.1 = isoInv (g q.1) := by
    refine iso_eq_of_two hne ?_ ?_
    · rw [← h3, h2, iso_isoInv]
    · rw [← h4, h1, iso_isoInv]
  refine mem_filter.mpr ⟨hr.1, hg, q.2, hqm.2, ?_⟩
  rw [← hg, ← h4]

theorem card_paired_le (hdisj : Disjoint B S) (hm : Matched S B A g) :
    (paired A).card ≤ ∑ u ∈ B, (group S B g (isoInv (g u))).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := B)]
  · refine sum_le_sum fun u _ => ?_
    refine card_le_card_of_injOn (fun q => (iso (g q.1) q.2).toNat) ?_ ?_
    · intro q hq
      obtain ⟨hqp, hqu⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨v, hv, he⟩ := partner_mem_group hdisj hm hqp
      rw [mem_coe, ← hqu]
      simp only [he, Int.toNat_natCast]
      exact hv
    · intro q hq q' hq' he
      obtain ⟨hqp, hqu⟩ := mem_filter.mp (mem_coe.mp hq)
      obtain ⟨hqp', hu'⟩ := mem_filter.mp (mem_coe.mp hq')
      have hu : q.1 = q'.1 := hqu.trans hu'.symm
      obtain ⟨v, -, hv⟩ := partner_mem_group hdisj hm hqp
      obtain ⟨v', -, hv'⟩ := partner_mem_group hdisj hm hqp'
      have he : (iso (g q.1) q.2).toNat = (iso (g q'.1) q'.2).toNat := he
      rw [hv, hv', Int.toNat_natCast, Int.toNat_natCast] at he
      rw [he, ← hv', ← hu] at hv
      have : (q.2 : ℤ) = q'.2 := iso_inj _ hv
      exact Prod.ext hu (by exact_mod_cast this)
  · intro q hq
    exact (mem_product.mp (hm.1 (mem_filter.mp hq).1)).1

/-- A distance carries at most two retained incidences. -/
theorem fiber_card_le_two (hm : Matched S B A g) (d : ℕ) :
    (A.filter fun p => Nat.dist p.1 p.2 = d).card ≤ 2 := by
  set F := A.filter fun p => Nat.dist p.1 p.2 = d
  by_contra h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (two_lt_card (s := F)).mp (by omega)
  obtain ⟨ha, hda⟩ := mem_filter.mp ha
  obtain ⟨hb, hdb⟩ := mem_filter.mp hb
  obtain ⟨hc, hdc⟩ := mem_filter.mp hc
  obtain ⟨hb1, hb2⟩ := partner hm ha hb hab (hda.trans hdb.symm)
  obtain ⟨hc1, hc2⟩ := partner hm ha hc hac (hda.trans hdc.symm)
  exact hbc (Prod.ext (by exact_mod_cast hb1.trans hc1.symm)
    (by exact_mod_cast hb2.trans hc2.symm))

/-- Two retained incidences at a distance are both paired. -/
theorem two_mul_fiber_le (hm : Matched S B A g) (d : ℕ) :
    2 * (A.filter fun p => Nat.dist p.1 p.2 = d).card ≤
      2 + ((paired A).filter fun p => Nat.dist p.1 p.2 = d).card := by
  set F := A.filter fun p => Nat.dist p.1 p.2 = d
  have hle : F.card ≤ 2 := fiber_card_le_two hm d
  by_cases h1 : F.card ≤ 1
  · omega
  · have hsub : F ⊆ (paired A).filter fun p => Nat.dist p.1 p.2 = d := by
      intro q hq
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < F.card)
      obtain ⟨hqA, hqd⟩ := mem_filter.mp hq
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hqA, ?_⟩, hqd⟩
      by_cases hqa : q = a
      · subst hqa
        exact ⟨b, (mem_filter.mp hb).1, hab.symm, (mem_filter.mp hb).2.trans hqd.symm⟩
      · exact ⟨a, (mem_filter.mp ha).1, Ne.symm hqa, (mem_filter.mp ha).2.trans hqd.symm⟩
    have := card_le_card hsub
    omega

theorem two_mul_card_le (hm : Matched S B A g) :
    2 * A.card ≤ 2 * (A.image fun p => Nat.dist p.1 p.2).card + (paired A).card := by
  rw [card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => Nat.dist p.1 p.2)
      (t := A.image fun p => Nat.dist p.1 p.2) (fun p hp => mem_image_of_mem _ hp),
    card_eq_sum_card_fiberwise (s := paired A) (f := fun p : ℕ × ℕ => Nat.dist p.1 p.2)
      (t := A.image fun p => Nat.dist p.1 p.2)
      (fun p hp => mem_image_of_mem _ (mem_filter.mp hp).1),
    mul_sum, card_eq_sum_ones (A.image _), mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun d _ => by simpa using two_mul_fiber_le hm d

/-- The second assertion of G2: the distance count. -/
theorem distance_count (hM : 0 < M) (hS : S ⊆ host M) (hB : B ⊆ host M) (hdisj : Disjoint B S)
    (hm : Matched S B A g) {H : ℝ} (hH : ∀ t : Bool × ℤ, ((group S B g t).card : ℝ) ≤ H) :
    (S.card : ℝ) ^ 2 + B.card * (2 * S.card - H) ≤
      2 * M + (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) := by
  set ΔA := A.image fun p => Nat.dist p.1 p.2
  -- seed distances
  have hseed := card_offDiag_eq M hS
  have hsum := sum_diffCount_le M S
  rw [← mul_sum] at hseed
  have hSS : S.card ≤ S.card * S.card := Nat.le_mul_self _
  -- the two distance sets
  have hdisjD : Disjoint (seedDists M S) ΔA := by
    rw [disjoint_left]
    intro d hd hdA
    obtain ⟨-, hpos⟩ := mem_filter.mp hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hdA
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
    obtain ⟨hxy, he⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    apply dist_ne hm hp hx hy
    simp only at he
    rw [he]
    unfold Nat.dist
    omega
  have hunion : seedDists M S ∪ ΔA ⊆ Icc 1 (M - 1) := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · obtain ⟨hd, hpos⟩ := mem_filter.mp hd
      obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
      obtain ⟨hxy, he⟩ := mem_filter.mp hxy
      have hx := mem_Icc.mp (hS (mem_product.mp hxy).1)
      have hy := mem_Icc.mp (hS (mem_product.mp hxy).2)
      have := mem_Icc.mp hd
      simp only at he
      rw [mem_Icc]
      omega
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
      obtain ⟨hp1, hp2⟩ := mem_product.mp (hm.1 hp)
      have hx := mem_Icc.mp (hB hp1)
      have hy := mem_Icc.mp (hS hp2)
      have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hdisj hp1 (h ▸ hp2)
      rw [mem_Icc]
      unfold Nat.dist
      omega
  have hcardD := card_le_card hunion
  rw [card_union_of_disjoint hdisjD, Nat.card_Icc] at hcardD
  -- retained incidences
  have hA := two_mul_card_le hm
  have hP := card_paired_le hdisj hm
  have hD : ((B ×ˢ S) \ A).card + A.card = B.card * S.card := by
    rw [card_sdiff_of_subset hm.1, card_product]
    have := card_le_card hm.1
    rw [card_product] at this
    omega
  have hPH : ((paired A).card : ℝ) ≤ B.card * H := by
    calc ((paired A).card : ℝ) ≤ ∑ u ∈ B, ((group S B g (isoInv (g u))).card : ℝ) := by
          exact_mod_cast hP
      _ ≤ ∑ _u ∈ B, H := sum_le_sum fun u _ => hH _
      _ = B.card * H := by rw [sum_const, nsmul_eq_mul]
  -- to the reals
  have e1 : ((S.card : ℝ) * S.card - S.card) = 2 * ∑ d ∈ Icc 1 M, (diffCount S d : ℝ) := by
    have : ((S.card * S.card - S.card : ℕ) : ℝ) = ((2 * ∑ d ∈ Icc 1 M, diffCount S d : ℕ) : ℝ) :=
      congrArg _ hseed
    push_cast [Nat.cast_sub hSS] at this
    exact this
  have e2 : (∑ d ∈ Icc 1 M, (diffCount S d : ℝ)) ≤ (seedDists M S).card + excess M S := by
    have : ((∑ d ∈ Icc 1 M, diffCount S d : ℕ) : ℝ) ≤
        (((seedDists M S).card + ∑ d ∈ Icc 1 M, (diffCount S d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hsum
    push_cast at this
    rw [excess]
    exact this
  have e3 : ((seedDists M S).card : ℝ) + ΔA.card ≤ M - 1 := by
    have : (((seedDists M S).card + ΔA.card : ℕ) : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardD
    push_cast [Nat.cast_sub (by omega : 1 ≤ M)] at this
    simpa using this
  have e4 : 2 * (A.card : ℝ) ≤ 2 * ΔA.card + (paired A).card := by exact_mod_cast hA
  have e5 : (((B ×ˢ S) \ A).card : ℝ) + A.card = B.card * S.card := by exact_mod_cast hD
  nlinarith


/- ### The weighted window inequality -/

/-- Cauchy–Schwarz over the `M + D - 1` windows `[j + 2 - D, j + 1]` of length `D`. -/
theorem window_ineq {M D : ℕ} (hD : 0 < D) {X : Finset ℕ} (hX : X ⊆ host M) (w : ℕ → ℝ) :
    ((D : ℝ) * ∑ x ∈ X, w x) ^ 2 ≤
      ((M + D - 1 : ℕ) : ℝ) * ∑ x ∈ X, ∑ y ∈ X, w x * w y * ((D - Nat.dist x y : ℕ) : ℝ) := by
  set J := range (M + D - 1)
  let f : ℕ → ℝ := fun j => ∑ x ∈ X, if x ≤ j + 1 ∧ j + 2 ≤ x + D then w x else 0
  have hcount2 : ∀ x ∈ X, ∀ y ∈ X, (J.filter fun j => (x ≤ j + 1 ∧ j + 2 ≤ x + D) ∧
      (y ≤ j + 1 ∧ j + 2 ≤ y + D)).card = D - Nat.dist x y := by
    intro x hx y hy
    have hx := mem_Icc.mp (hX hx)
    have hy := mem_Icc.mp (hX hy)
    rcases le_total x y with hxy | hxy
    · have : (J.filter fun j => (x ≤ j + 1 ∧ j + 2 ≤ x + D) ∧ (y ≤ j + 1 ∧ j + 2 ≤ y + D)) =
          Ico (y - 1) (x + D - 1) := by
        ext j
        simp only [mem_filter, mem_range, mem_Ico, J]
        omega
      rw [this, Nat.card_Ico]
      unfold Nat.dist
      omega
    · have : (J.filter fun j => (x ≤ j + 1 ∧ j + 2 ≤ x + D) ∧ (y ≤ j + 1 ∧ j + 2 ≤ y + D)) =
          Ico (x - 1) (y + D - 1) := by
        ext j
        simp only [mem_filter, mem_range, mem_Ico, J]
        omega
      rw [this, Nat.card_Ico]
      unfold Nat.dist
      omega
  have h1 : ∑ j ∈ J, f j = D * ∑ x ∈ X, w x := by
    simp only [f]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have := hcount2 x hx x hx
    simp only [and_self, Nat.dist_self, Nat.sub_zero] at this
    rw [this]
  have h2 : ∑ j ∈ J, f j ^ 2 =
      ∑ x ∈ X, ∑ y ∈ X, w x * w y * ((D - Nat.dist x y : ℕ) : ℝ) := by
    simp only [f, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y hy => ?_
    rw [← hcount2 x hx y hy, card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  calc ((D : ℝ) * ∑ x ∈ X, w x) ^ 2 = (∑ j ∈ J, f j) ^ 2 := by rw [h1]
    _ ≤ J.card * ∑ j ∈ J, f j ^ 2 := sq_sum_le_card_mul_sum_sq
    _ = _ := by rw [h2, card_range]

/-- `2 ∑_{d=1}^{M} (D - d)₊ ≤ D (D - 1)`. -/
theorem two_mul_sum_tri_le (M D : ℕ) : 2 * ∑ d ∈ Icc 1 M, (D - d) ≤ D * (D - 1) := by
  have h1 : ∑ d ∈ Icc 1 M, (D - d) = ∑ k ∈ range M, (D - 1 - k) := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun k _ => ?_
    omega
  have h2 : ∑ k ∈ range M, (D - 1 - k) ≤ ∑ k ∈ range D, (D - 1 - k) := by
    refine sum_le_sum_of_ne_zero fun k _ hk => ?_
    rw [mem_range]
    omega
  have h3 : ∑ k ∈ range D, (D - 1 - k) = ∑ k ∈ range D, k := sum_range_reflect (fun k => k) D
  have h4 := sum_range_id_mul_two D
  omega

/-- Split the quadratic form into the diagonal and the positive distances. -/
theorem quad_split {M D : ℕ} {X : Finset ℕ} (hX : X ⊆ host M) (w : ℕ → ℝ) :
    ∑ x ∈ X, ∑ y ∈ X, w x * w y * ((D - Nat.dist x y : ℕ) : ℝ) =
      D * ∑ x ∈ X, w x ^ 2 + ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) *
        ∑ p ∈ (X ×ˢ X).filter (fun p => Nat.dist p.1 p.2 = d), w p.1 * w p.2 := by
  rw [← sum_product' (f := fun x y => w x * w y * ((D - Nat.dist x y : ℕ) : ℝ)),
    ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => Nat.dist p.1 p.2) (t := range (M + 1))]
  · rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc]
    congr 1
    · rw [mul_sum]
      refine sum_nbij' (fun p => p.1) (fun x => (x, x)) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro x hx
        simp [mem_filter, mem_product, hx]
      · intro p hp
        obtain ⟨-, h⟩ := mem_filter.mp hp
        have : p.1 = p.2 := Nat.eq_of_dist_eq_zero h
        exact Prod.ext rfl this
      · intro x _
        rfl
      · intro p hp
        obtain ⟨-, h⟩ := mem_filter.mp hp
        have h' := Nat.eq_of_dist_eq_zero h
        rw [h, h', Nat.sub_zero]
        ring
    · refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
      ring
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have := mem_Icc.mp (hX h1)
    have := mem_Icc.mp (hX h2)
    rw [mem_range]
    unfold Nat.dist
    omega


/- ### Weights for one group -/

/-- The image `A_t = iso t (B_t) ⊆ S` of a group. -/
def groupImage (S B : Finset ℕ) (g : ℕ → Bool × ℤ) (t : Bool × ℤ) : Finset ℕ :=
  (group S B g t).image fun u : ℕ => (iso t (u : ℤ)).toNat

theorem mem_group' {t : Bool × ℤ} {u : ℕ} :
    u ∈ group S B g t ↔ u ∈ B ∧ g u = t ∧ ∃ a ∈ S, iso t u = a := by
  unfold group
  rw [mem_filter]

theorem iso_toNat_of_mem_group {t : Bool × ℤ} {u : ℕ} (hu : u ∈ group S B g t) :
    (iso t u).toNat ∈ S ∧ (((iso t u).toNat : ℕ) : ℤ) = iso t u := by
  obtain ⟨-, -, a, ha, he⟩ := mem_group'.mp hu
  rw [he]
  simp [ha]

theorem groupImage_subset (t : Bool × ℤ) : groupImage S B g t ⊆ S := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  exact (iso_toNat_of_mem_group hu).1

theorem iso_toNat_inj {t : Bool × ℤ} {u v : ℕ} (hu : u ∈ group S B g t)
    (hv : v ∈ group S B g t) (h : (iso t u).toNat = (iso t v).toNat) : u = v := by
  have h' : iso t u = iso t v := by
    rw [← (iso_toNat_of_mem_group hu).2, ← (iso_toNat_of_mem_group hv).2, h]
  exact_mod_cast iso_inj t h'

theorem card_groupImage (t : Bool × ℤ) :
    (groupImage S B g t).card = (group S B g t).card :=
  card_image_of_injOn fun _ hu _ hv h => iso_toNat_inj (mem_coe.mp hu) (mem_coe.mp hv) h

theorem dist_iso_toNat {t : Bool × ℤ} {u v : ℕ} (hu : u ∈ group S B g t)
    (hv : v ∈ group S B g t) :
    Nat.dist (iso t u).toNat (iso t v).toNat = Nat.dist u v := by
  rw [← natAbs_sub_eq_dist, ← natAbs_sub_eq_dist, (iso_toNat_of_mem_group hu).2,
    (iso_toNat_of_mem_group hv).2]
  rcases t with ⟨s, c⟩
  cases s
  · simp [iso]
  · simp only [iso, ↓reduceIte]
    rw [show -(u : ℤ) + c - (-(v : ℤ) + c) = -((u : ℤ) - v) by ring, Int.natAbs_neg]

/-- The weight: `1/√2` on `A_t ∪ B_t`, one on the rest of `S`. -/
def wt (S B : Finset ℕ) (g : ℕ → Bool × ℤ) (t : Bool × ℤ) (x : ℕ) : ℝ :=
  if x ∈ group S B g t ∨ x ∈ groupImage S B g t then (Real.sqrt 2)⁻¹ else if x ∈ S then 1 else 0

theorem c_mul_c : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem c_le_one : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ Real.one_lt_sqrt_two.le

theorem two_mul_c : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc 2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [h]
    _ = Real.sqrt 2 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

theorem wt_nonneg (t : Bool × ℤ) (x : ℕ) : 0 ≤ wt S B g t x := by
  unfold wt
  split_ifs <;> positivity

theorem wt_le_one (t : Bool × ℤ) (x : ℕ) : wt S B g t x ≤ 1 := by
  unfold wt
  split_ifs
  · exact c_le_one
  · norm_num
  · norm_num

theorem wt_of_group {t : Bool × ℤ} {x : ℕ} (hx : x ∈ group S B g t) :
    wt S B g t x = (Real.sqrt 2)⁻¹ := by
  unfold wt
  rw [if_pos (Or.inl hx)]

theorem wt_of_image {t : Bool × ℤ} {x : ℕ} (hx : x ∈ groupImage S B g t) :
    wt S B g t x = (Real.sqrt 2)⁻¹ := by
  unfold wt
  rw [if_pos (Or.inr hx)]

theorem group_subset (t : Bool × ℤ) : group S B g t ⊆ B := filter_subset _ _

/-- Sums of a function of the weight over `S ∪ B_t`. -/
theorem sum_wt (hdisj : Disjoint B S) (t : Bool × ℤ) (φ : ℝ → ℝ) :
    ∑ x ∈ S ∪ group S B g t, φ (wt S B g t x) =
      (group S B g t).card * φ (Real.sqrt 2)⁻¹ + (group S B g t).card * φ (Real.sqrt 2)⁻¹ +
        ((S.card : ℝ) - (group S B g t).card) * φ 1 := by
  have hdis : Disjoint S (group S B g t) :=
    (disjoint_of_subset_left (group_subset t) hdisj).symm
  rw [sum_union hdis]
  have hB : ∑ x ∈ group S B g t, φ (wt S B g t x) =
      (group S B g t).card * φ (Real.sqrt 2)⁻¹ := by
    rw [sum_congr rfl fun x hx => by rw [wt_of_group hx], sum_const, nsmul_eq_mul]
  have hS : ∑ x ∈ S, φ (wt S B g t x) =
      ∑ x ∈ S, if x ∈ groupImage S B g t then φ (Real.sqrt 2)⁻¹ else φ 1 := by
    refine sum_congr rfl fun x hx => ?_
    have hxB : x ∉ group S B g t := fun h => disjoint_left.mp hdis hx h
    unfold wt
    by_cases hxA : x ∈ groupImage S B g t
    · simp [hxA]
    · simp [hxA, hxB, hx]
  rw [hB, hS, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h1 : S.filter (· ∈ groupImage S B g t) = groupImage S B g t := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr (groupImage_subset t)]
  have h2 := card_filter_add_card_filter_not (s := S) (· ∈ groupImage S B g t)
  rw [h1, card_groupImage] at h2
  rw [h1, card_groupImage]
  have h3 : ((S.filter fun x => x ∉ groupImage S B g t).card : ℝ) =
      S.card - (group S B g t).card := by
    rw [← h2]
    push_cast
    ring
  rw [h3]
  ring

theorem sum_wt_eq (hdisj : Disjoint B S) (t : Bool × ℤ) :
    ∑ x ∈ S ∪ group S B g t, wt S B g t x =
      S.card + (Real.sqrt 2 - 1) * (group S B g t).card := by
  have := sum_wt (g := g) (φ := id) hdisj t
  simp only [id] at this
  rw [this]
  linear_combination ((group S B g t).card : ℝ) * two_mul_c

theorem sum_wt_sq (hdisj : Disjoint B S) (t : Bool × ℤ) :
    ∑ x ∈ S ∪ group S B g t, wt S B g t x ^ 2 = S.card := by
  have := sum_wt (g := g) (φ := fun z => z ^ 2) hdisj t
  simp only [sq, c_mul_c] at this ⊢
  rw [this]
  ring


/- ### The pairs at one distance -/

/-- The weighted pairs at a positive distance `d`: at most `2 (1 + (r_S(d) - 1)₊ + D_d)`. -/
theorem pair_bound (hdisj : Disjoint B S) (hm : Matched S B A g) (t : Bool × ℤ) {d : ℕ}
    (hd : 0 < d) :
    ∑ p ∈ ((S ∪ group S B g t) ×ˢ (S ∪ group S B g t)).filter
        (fun p => Nat.dist p.1 p.2 = d), wt S B g t p.1 * wt S B g t p.2 ≤
      2 * (1 + ((diffCount S d - 1 : ℕ) : ℝ) +
        ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ)) := by
  have hf0 : ∀ p : ℕ × ℕ, 0 ≤ wt S B g t p.1 * wt S B g t p.2 :=
    fun p => mul_nonneg (wt_nonneg t _) (wt_nonneg t _)
  have hf1 : ∀ p : ℕ × ℕ, wt S B g t p.1 * wt S B g t p.2 ≤ 1 :=
    fun p => mul_le_one₀ (wt_le_one t _) (wt_nonneg t _) (wt_le_one t _)
  set Bt := group S B g t with hBt
  have hdisBS : Disjoint Bt S := disjoint_of_subset_left (group_subset t) hdisj
  set T := ((S ∪ Bt) ×ˢ (S ∪ Bt)).filter (fun p => Nat.dist p.1 p.2 = d) with hT
  set TS := T.filter fun p => p.1 ∈ S ∧ p.2 ∈ S with hTS
  set TN := T.filter fun p => ¬(p.1 ∈ S ∧ p.2 ∈ S) with hTN
  set TB := TN.filter fun p => p.1 ∈ Bt ∧ p.2 ∈ Bt with hTB
  set TC := TN.filter fun p => ¬(p.1 ∈ Bt ∧ p.2 ∈ Bt) with hTC
  have hs1 : ∑ p ∈ T, wt S B g t p.1 * wt S B g t p.2 =
      ∑ p ∈ TS, wt S B g t p.1 * wt S B g t p.2 + ∑ p ∈ TN, wt S B g t p.1 * wt S B g t p.2 :=
    (sum_filter_add_sum_filter_not T _ _).symm
  have hs2 : ∑ p ∈ TN, wt S B g t p.1 * wt S B g t p.2 =
      ∑ p ∈ TB, wt S B g t p.1 * wt S B g t p.2 + ∑ p ∈ TC, wt S B g t p.1 * wt S B g t p.2 :=
    (sum_filter_add_sum_filter_not TN _ _).symm
  -- seed pairs and group pairs
  have hTS_sub : TS ⊆ (S ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d := by
    intro p hp
    obtain ⟨hpT, h1, h2⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, (mem_filter.mp hpT).2⟩
  let φ : ℕ × ℕ → ℕ × ℕ := fun q => ((iso t q.1).toNat, (iso t q.2).toNat)
  have hφ : ∀ q ∈ TB, φ q ∈ TS ∧ wt S B g t (φ q).1 * wt S B g t (φ q).2 = 1 / 2 ∧
      wt S B g t q.1 * wt S B g t q.2 = 1 / 2 := by
    intro q hq
    obtain ⟨hqN, hq1, hq2⟩ := mem_filter.mp hq
    obtain ⟨hqT, -⟩ := mem_filter.mp hqN
    obtain ⟨-, hqd⟩ := mem_filter.mp hqT
    have i1 := iso_toNat_of_mem_group hq1
    have i2 := iso_toNat_of_mem_group hq2
    have a1 : (φ q).1 ∈ groupImage S B g t := mem_image_of_mem _ hq1
    have a2 : (φ q).2 ∈ groupImage S B g t := mem_image_of_mem _ hq2
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_union_left _ i1.1,
      mem_union_left _ i2.1⟩, ?_⟩, i1.1, i2.1⟩, ?_, ?_⟩
    · show Nat.dist (iso t q.1).toNat (iso t q.2).toNat = d
      rw [dist_iso_toNat hq1 hq2, hqd]
    · rw [wt_of_image a1, wt_of_image a2, c_mul_c]
    · rw [wt_of_group hq1, wt_of_group hq2, c_mul_c]
  have hseed : ∑ p ∈ TS, wt S B g t p.1 * wt S B g t p.2 +
      ∑ p ∈ TB, wt S B g t p.1 * wt S B g t p.2 ≤ 2 * (diffCount S d : ℝ) := by
    have e1 : ∑ p ∈ TB, wt S B g t p.1 * wt S B g t p.2 =
        ∑ p ∈ TB.image φ, (1 - wt S B g t p.1 * wt S B g t p.2) := by
      rw [sum_image]
      · refine sum_congr rfl fun q hq => ?_
        rw [(hφ q hq).2.1, (hφ q hq).2.2]
        norm_num
      · intro q hq q' hq' h
        obtain ⟨-, hq1, hq2⟩ := mem_filter.mp (mem_coe.mp hq)
        obtain ⟨-, hq1', hq2'⟩ := mem_filter.mp (mem_coe.mp hq')
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        exact Prod.ext (iso_toNat_inj hq1 hq1' h1) (iso_toNat_inj hq2 hq2' h2)
    have e2 : ∑ p ∈ TB.image φ, (1 - wt S B g t p.1 * wt S B g t p.2) ≤
        ∑ p ∈ TS, (1 - wt S B g t p.1 * wt S B g t p.2) :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun q hq => (hφ q hq).1)
        (fun p _ _ => by linarith [hf1 p])
    have e3 : ∑ p ∈ TS, wt S B g t p.1 * wt S B g t p.2 +
        ∑ p ∈ TS, (1 - wt S B g t p.1 * wt S B g t p.2) = TS.card := by
      rw [← sum_add_distrib]
      simp
    have e4 : (TS.card : ℝ) ≤ 2 * diffCount S d := by
      have := card_le_card hTS_sub
      rw [card_dist_eq S hd] at this
      exact_mod_cast this
    linarith
  -- cross pairs
  set C1 := (Bt ×ˢ S).filter fun p => Nat.dist p.1 p.2 = d with hC1
  set C2 := (S ×ˢ Bt).filter fun p => Nat.dist p.1 p.2 = d with hC2
  have hC : TC ⊆ C1 ∪ C2 := by
    intro p hp
    obtain ⟨hpN, hnB⟩ := mem_filter.mp hp
    obtain ⟨hpT, hnS⟩ := mem_filter.mp hpN
    obtain ⟨hpX, hpd⟩ := mem_filter.mp hpT
    obtain ⟨h1, h2⟩ := mem_product.mp hpX
    rw [mem_union] at h1 h2 ⊢
    rcases h1 with h1 | h1
    · have h2' : p.2 ∈ Bt := by tauto
      exact Or.inr (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2'⟩, hpd⟩)
    · have h1S : p.1 ∉ S := fun h => disjoint_left.mp hdisBS h1 h
      have h2' : p.2 ∈ S := by tauto
      exact Or.inl (mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2'⟩, hpd⟩)
  have hCswap : ∑ p ∈ C2, wt S B g t p.1 * wt S B g t p.2 =
      ∑ p ∈ C1, wt S B g t p.1 * wt S B g t p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, ?_⟩
      rw [Prod.fst_swap, Prod.snd_swap, Nat.dist_comm]
      exact hpd
    · intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, ?_⟩
      rw [Prod.fst_swap, Prod.snd_swap, Nat.dist_comm]
      exact hpd
    · intro p _
      simp
    · intro p _
      simp
    · intro p _
      rw [Prod.fst_swap, Prod.snd_swap, mul_comm]
  have hcross : ∑ p ∈ TC, wt S B g t p.1 * wt S B g t p.2 ≤
      2 * ∑ p ∈ C1, wt S B g t p.1 * wt S B g t p.2 := by
    calc ∑ p ∈ TC, wt S B g t p.1 * wt S B g t p.2
        ≤ ∑ p ∈ C1 ∪ C2, wt S B g t p.1 * wt S B g t p.2 :=
          sum_le_sum_of_subset_of_nonneg hC (fun p _ _ => hf0 p)
      _ ≤ ∑ p ∈ C1, wt S B g t p.1 * wt S B g t p.2 +
          ∑ p ∈ C2, wt S B g t p.1 * wt S B g t p.2 := by
          rw [← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun p _ => hf0 p)
      _ = 2 * ∑ p ∈ C1, wt S B g t p.1 * wt S B g t p.2 := by
          rw [hCswap]
          ring
  -- retained and discarded cross pairs
  set F := C1.filter fun p => p ∈ A with hF
  have hdisc : ∑ p ∈ C1, wt S B g t p.1 * wt S B g t p.2 ≤
      ∑ p ∈ F, wt S B g t p.1 * wt S B g t p.2 +
        ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) := by
    have h1 : ∑ p ∈ C1.filter (fun p => p ∉ A), wt S B g t p.1 * wt S B g t p.2 ≤
        ((C1.filter fun p => p ∉ A).card : ℝ) := by
      rw [card_eq_sum_ones, Nat.cast_sum]
      exact sum_le_sum fun p _ => by simpa using hf1 p
    have h2 : (C1.filter fun p => p ∉ A) ⊆
        ((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d := by
      intro p hp
      obtain ⟨hp, hpA⟩ := mem_filter.mp hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_product.mpr ⟨group_subset t h1, h2⟩, hpA⟩, hpd⟩
    have h3 : ((C1.filter fun p => p ∉ A).card : ℝ) ≤
        ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) := by
      exact_mod_cast card_le_card h2
    rw [← sum_filter_add_sum_filter_not C1 (fun p => p ∈ A)]
    linarith
  have hFsub : F ⊆ A.filter fun p => Nat.dist p.1 p.2 = d := by
    intro p hp
    obtain ⟨hp, hpA⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpA, (mem_filter.mp hp).2⟩
  have hα1 : ∑ p ∈ F, wt S B g t p.1 * wt S B g t p.2 ≤ 1 := by
    have hFle : F.card ≤ 2 := le_trans (card_le_card hFsub) (fiber_card_le_two hm d)
    by_cases hF1 : F.card ≤ 1
    · calc ∑ p ∈ F, wt S B g t p.1 * wt S B g t p.2 ≤ ∑ _p ∈ F, (1 : ℝ) :=
            sum_le_sum fun p _ => hf1 p
        _ = F.card := by simp
        _ ≤ 1 := by exact_mod_cast hF1
    · have hhalf : ∀ p ∈ F, wt S B g t p.1 * wt S B g t p.2 = 1 / 2 := by
        intro p hp
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < F.card)
        obtain ⟨r, hr, hrp⟩ : ∃ r ∈ F, r ≠ p := by
          by_cases hpa : p = a
          · exact ⟨b, hb, by rw [hpa]; exact Ne.symm hab⟩
          · exact ⟨a, ha, Ne.symm hpa⟩
        obtain ⟨hpC, hpA⟩ := mem_filter.mp hp
        obtain ⟨hrC, hrA⟩ := mem_filter.mp hr
        obtain ⟨hpBS, hpd⟩ := mem_filter.mp hpC
        obtain ⟨hrBS, hrd⟩ := mem_filter.mp hrC
        obtain ⟨hp1, -⟩ := mem_product.mp hpBS
        obtain ⟨hr1, -⟩ := mem_product.mp hrBS
        obtain ⟨-, h⟩ := partner hm hrA hpA hrp (hrd.trans hpd.symm)
        have hg : g r.1 = t := (mem_group'.mp hr1).2.1
        rw [hg] at h
        have hpA' : p.2 ∈ groupImage S B g t := by
          refine mem_image.mpr ⟨r.1, hr1, ?_⟩
          rw [← h]
          simp
        rw [wt_of_group hp1, wt_of_image hpA', c_mul_c]
      rw [sum_congr rfl hhalf, sum_const, nsmul_eq_mul]
      have : (F.card : ℝ) ≤ 2 := by exact_mod_cast hFle
      linarith
  have hα0 : 0 < diffCount S d → ∑ p ∈ F, wt S B g t p.1 * wt S B g t p.2 = 0 := by
    intro hpos
    refine sum_eq_zero fun p hp => absurd hp fun hp => ?_
    obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp hpos
    obtain ⟨hxy, he⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨hpd, hpA⟩ := mem_filter.mp (hFsub hp)
    apply dist_ne hm hpd hx hy
    rw [hpA]
    simp only at he
    rw [he]
    unfold Nat.dist
    omega
  -- combine
  rw [hs1, hs2]
  have hDd : (0 : ℝ) ≤ ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) :=
    Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos (diffCount S d) with h0 | hpos
  · rw [h0] at hseed ⊢
    simp only [zero_tsub, CharP.cast_eq_zero, add_zero] at hseed ⊢
    linarith
  · have := hα0 hpos
    rw [Nat.cast_sub hpos]
    push_cast
    linarith

/- ### Assembly -/

theorem sum_filter_dist_le (X : Finset (ℕ × ℕ)) (M : ℕ) :
    ∑ d ∈ Icc 1 M, (X.filter fun p => Nat.dist p.1 p.2 = d).card ≤ X.card := by
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_le_sum fun p _ => ?_
  rw [sum_ite_eq]
  split_ifs <;> simp

theorem excess_nonneg (M : ℕ) (S : Finset ℕ) : 0 ≤ excess M S := by
  unfold excess
  positivity

/-- The first assertion of G2: the weighted window for one group. -/
theorem weighted_window (hM : 0 < M) (hS : S ⊆ host M) (hB : B ⊆ host M)
    (hdisj : Disjoint B S) (hm : Matched S B A g) (t : Bool × ℤ) {θ : ℝ} (hθ : 0 < θ) :
    ((S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g t).card) ^ 2 ≤
      (1 + θ) * M * (1 + (S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card) / (θ * M)) := by
  set E : ℝ := S.card + 2 * excess M S + 2 * ((B ×ˢ S) \ A).card with hE
  set X := S ∪ group S B g t with hXdef
  have hX : X ⊆ host M := union_subset hS ((group_subset t).trans hB)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hθM : 0 < θ * M := mul_pos hθ hMpos
  set D : ℕ := ⌈θ * M⌉₊ with hDdef
  have hD0 : 0 < D := Nat.ceil_pos.mpr hθM
  have hD1 : θ * M ≤ D := Nat.le_ceil _
  have hD2 : (D : ℝ) < θ * M + 1 := Nat.ceil_lt_add_one hθM.le
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD0
  have hwin := window_ineq hD0 hX (wt S B g t)
  rw [quad_split hX (wt S B g t), sum_wt_eq hdisj t, sum_wt_sq hdisj t] at hwin
  have hV := excess_nonneg M S
  have hDisc : (0 : ℝ) ≤ ((B ×ˢ S) \ A).card := Nat.cast_nonneg _
  have htri : 2 * ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) ≤ (D : ℝ) * ((D : ℝ) - 1) := by
    have h := two_mul_sum_tri_le M D
    have h' : ((2 * ∑ d ∈ Icc 1 M, (D - d) : ℕ) : ℝ) ≤ ((D * (D - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 1 ≤ D)] at h'
    exact h'
  have hrest : ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) * (((diffCount S d - 1 : ℕ) : ℝ) +
        ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ)) ≤
      D * (excess M S + ((B ×ˢ S) \ A).card) := by
    have hdisc : ∑ d ∈ Icc 1 M, ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ) ≤
        ((B ×ˢ S) \ A).card := by
      exact_mod_cast sum_filter_dist_le _ M
    calc _ ≤ ∑ d ∈ Icc 1 M, (D : ℝ) * (((diffCount S d - 1 : ℕ) : ℝ) +
          ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ)) :=
          sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le D d)
            (by positivity)
      _ = D * (excess M S + ∑ d ∈ Icc 1 M,
          ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ)) := by
          rw [← mul_sum, sum_add_distrib, excess]
      _ ≤ D * (excess M S + ((B ×ˢ S) \ A).card) := by gcongr
  have hpairs : ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) *
        ∑ p ∈ (X ×ˢ X).filter (fun p => Nat.dist p.1 p.2 = d),
          wt S B g t p.1 * wt S B g t p.2 ≤
      (D : ℝ) * (D - 1) + 2 * (D * (excess M S + ((B ×ˢ S) \ A).card)) := by
    calc _ ≤ ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) * (2 * (1 + ((diffCount S d - 1 : ℕ) : ℝ) +
            ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ))) :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (pair_bound hdisj hm t (mem_Icc.mp hd).1) (Nat.cast_nonneg _)
      _ = 2 * ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) + 2 * ∑ d ∈ Icc 1 M, ((D - d : ℕ) : ℝ) *
            (((diffCount S d - 1 : ℕ) : ℝ) +
              ((((B ×ˢ S) \ A).filter fun p => Nat.dist p.1 p.2 = d).card : ℝ)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun d _ => by ring
      _ ≤ _ := by linarith
  set W : ℝ := (S.card : ℝ) + (Real.sqrt 2 - 1) * (group S B g t).card with hW
  have hN : (((M + D - 1 : ℕ) : ℝ)) = M + D - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M + D)]
    push_cast
    ring
  rw [hN] at hwin
  have hN0 : (0 : ℝ) ≤ M + D - 1 := by linarith
  have hNle : (M : ℝ) + D - 1 ≤ (1 + θ) * M := by linarith
  -- `D W² ≤ N (D - 1 + E)`
  have h1 : (D : ℝ) * (D * W ^ 2) ≤ D * ((M + D - 1) * (D - 1 + E)) := by
    have : (D : ℝ) * S.card + ((D : ℝ) * (D - 1) + 2 * (D * (excess M S +
        ((B ×ˢ S) \ A).card))) = D * (D - 1 + E) := by
      rw [hE]
      ring
    calc (D : ℝ) * (D * W ^ 2) = ((D : ℝ) * W) ^ 2 := by ring
      _ ≤ _ := hwin
      _ ≤ (M + D - 1) * ((D : ℝ) * S.card + ((D : ℝ) * (D - 1) + 2 * (D * (excess M S +
          ((B ×ˢ S) \ A).card)))) := by gcongr
      _ = _ := by rw [this]; ring
  have h2 : (D : ℝ) * W ^ 2 ≤ (M + D - 1) * (D - 1 + E) :=
    le_of_mul_le_mul_left h1 (by positivity)
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  set Q : ℝ := E / (θ * M) with hQ
  have hQ0 : 0 ≤ Q := div_nonneg hE0 hθM.le
  have hEQ : E = Q * (θ * M) := by rw [hQ, div_mul_cancel₀ _ hθM.ne']
  have h3 : (M + D - 1) * (D - 1 + E) ≤ D * ((1 + θ) * M * (1 + Q)) := by
    rw [hEQ]
    have hD1' : (0 : ℝ) ≤ D - 1 := by linarith
    have a1 : (M + D - 1) * (D - 1 : ℝ) ≤ (1 + θ) * M * D :=
      calc (M + D - 1) * (D - 1 : ℝ) ≤ (1 + θ) * M * (D - 1) :=
            mul_le_mul_of_nonneg_right hNle hD1'
        _ ≤ (1 + θ) * M * D := by nlinarith
    have a2 : (M + D - 1) * (Q * (θ * M)) ≤ (1 + θ) * M * (Q * D) :=
      calc (M + D - 1) * (Q * (θ * M)) ≤ (1 + θ) * M * (Q * (θ * M)) :=
            mul_le_mul_of_nonneg_right hNle (mul_nonneg hQ0 hθM.le)
        _ ≤ (1 + θ) * M * (Q * D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 hQ0)
              (mul_nonneg (by linarith) hMpos.le)
    nlinarith
  have h4 : (D : ℝ) * W ^ 2 ≤ D * ((1 + θ) * M * (1 + Q)) := h2.trans h3
  exact le_of_mul_le_mul_left h4 (by positivity)

end GroupWindowProof

/-- G2. slope2 Lemma 2 in the plan signature. -/
theorem group_window : GroupWindow := by
  intro M S B A g hM hS hB hdisj hm
  exact ⟨fun t _θ hθ => GroupWindowProof.weighted_window hM hS hB hdisj hm t hθ,
    fun _H hH => GroupWindowProof.distance_count hM hS hB hdisj hm hH⟩

end

end ErdosSwarm.Erdos530Gap93
