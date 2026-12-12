import FormalConjectures.ErdosProblems.«652»

/-!
# `R(x₁) R(x₂) ≫ n` (Erdős #652, `variants.product`)

Formal Conjectures states `erdos_652.variants.product`: there is `c > 0` such that for every
finite set `P` of points in the plane and any two distinct points `p, q ∈ P`,
`c · |P| ≤ R(p) · R(q)`, where `R(x)` is the number of distinct distances from `x` to the
other points of `P`.

We take `c = 1/4`. Send each `x ∈ P ∖ {p, q}` to the pair `(|x − p|, |x − q|)`. This pair lies in
`D(p) × D(q)`, where `D(x)` is the set of distances counted by `R(x)`. Two circles with distinct
centres `p ≠ q` meet in at most two points
(`EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two`), so the map is at most
two-to-one. Hence `|P| − 2 ≤ 2 R(p) R(q)` (`card_le_two_mul_add_two`). Both counts are at least
one (`q` is at positive distance from `p` and vice versa), so `|P| ≤ 4 R(p) R(q)`.
-/

namespace ErdosSwarm.Erdos652

open scoped EuclideanGeometry
open Finset

/-- A finite set of points of the plane lying on a circle about `p` and a circle about `q ≠ p`
has at most two elements. -/
theorem card_le_two_of_dist_eq {p q : ℝ²} (hpq : p ≠ q) {r₁ r₂ : ℝ} (T : Finset ℝ²)
    (hT : ∀ x ∈ T, dist x p = r₁ ∧ dist x q = r₂) : T.card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  have hd : Module.finrank ℝ ℝ² = 2 := finrank_euclideanSpace_fin
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd hpq hab
      (hT a ha).1 (hT b hb).1 (hT c hc).1 (hT a ha).2 (hT b hb).2 (hT c hc).2 with h | h
  · exact hac h.symm
  · exact hbc h.symm

/-- `distinctDistancesFrom` with the default decidable equality of `ℝ²` (Formal Conjectures
unfolds it with a classical instance). -/
theorem distinctDistancesFrom_eq (points : Finset ℝ²) (p : ℝ²) :
    distinctDistancesFrom points p = ((points.erase p).image fun x => dist x p).card := by
  unfold distinctDistancesFrom
  convert rfl

/-- The sharper count: `|P| ≤ 2 R(p) R(q) + 2` for distinct `p, q ∈ P`. -/
theorem card_le_two_mul_add_two (points : Finset ℝ²) {p q : ℝ²} (hp : p ∈ points)
    (hq : q ∈ points) (hpq : p ≠ q) :
    points.card ≤
      2 * (distinctDistancesFrom points p * distinctDistancesFrom points q) + 2 := by
  rw [distinctDistancesFrom_eq, distinctDistancesFrom_eq]
  set S := (points.erase p).erase q with hS
  let f : ℝ² → ℝ × ℝ := fun x => (dist x p, dist x q)
  have hcardS : S.card + 2 = points.card := by
    have h1 : q ∈ points.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
    rw [hS, card_erase_of_mem h1, card_erase_of_mem hp]
    have h2 : 2 ≤ points.card := by
      have : ({p, q} : Finset ℝ²) ⊆ points := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hp
        · rw [mem_singleton.mp hx]; exact hq
      simpa [card_pair hpq] using card_le_card this
    omega
  have himage : S.image f ⊆
      ((points.erase p).image fun x => dist x p) ×ˢ ((points.erase q).image fun x => dist x q) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    have hxq : x ≠ q := (mem_erase.mp hx).1
    have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
    have hxP : x ∈ points := (mem_erase.mp (mem_erase.mp hx).2).2
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hxp, hxP⟩),
      mem_image_of_mem _ (mem_erase.mpr ⟨hxq, hxP⟩)⟩
  have hfib : ∀ y ∈ S.image f, (S.filter fun x => f x = y).card ≤ 2 := by
    intro y _
    refine card_le_two_of_dist_eq hpq (r₁ := y.1) (r₂ := y.2) _ fun x hx => ?_
    have := (mem_filter.mp hx).2
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hS2 : S.card ≤ 2 * (S.image f).card := card_le_mul_card_image S 2 hfib
  have himc := card_le_card himage
  rw [card_product] at himc
  nlinarith

/-- `R(p) ≥ 1` for every `p ∈ P` when `P` has another point `q`. -/
theorem one_le_distinctDistancesFrom (points : Finset ℝ²) {p q : ℝ²} (hq : q ∈ points)
    (hpq : p ≠ q) : 1 ≤ distinctDistancesFrom points p := by
  rw [distinctDistancesFrom_eq]
  exact card_pos.mpr ⟨_, mem_image_of_mem _ (mem_erase.mpr ⟨hpq.symm, hq⟩)⟩

/-- Erdős #652, `variants.product`, with `c = 1/4`: `|P| ≤ 4 R(p) R(q)`. -/
theorem product :
    ∃ c : ℝ, 0 < c ∧ ∀ points : Finset ℝ²,
      ∀ p ∈ points, ∀ q ∈ points, p ≠ q →
        c * points.card ≤
          (distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q := by
  refine ⟨1 / 4, by norm_num, fun points p hp q hq hpq => ?_⟩
  have h := card_le_two_mul_add_two points hp hq hpq
  have h1 := one_le_distinctDistancesFrom points hq hpq
  have h2 := one_le_distinctDistancesFrom points hp hpq.symm
  have h3 : 1 ≤ distinctDistancesFrom points p * distinctDistancesFrom points q :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h4 : points.card ≤ 4 * (distinctDistancesFrom points p * distinctDistancesFrom points q) := by
    omega
  have h5 : (points.card : ℝ) ≤
      4 * ((distinctDistancesFrom points p : ℝ) * distinctDistancesFrom points q) := by
    exact_mod_cast h4
  linarith

end ErdosSwarm.Erdos652
