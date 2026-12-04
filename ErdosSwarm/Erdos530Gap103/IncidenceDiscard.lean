import ErdosSwarm.Erdos530Gap103.IncidenceList
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# The discard count of the incidence lemma (§2) for the 102/103 bound in Erdős #530

Second half of the proof of the incidence lemma in §2 of
`experiments/erdos530/upper-new-cover/NOTES.md`: for a Sidon seed `S`, independent in the
graph `G`, a set `B` of outsiders and any inverse-closed list `Λ` of isometries such that
every unlisted isometry sends fewer than `H` points of `B` into `S` and every point of `B`
is sent into `S` by at most one listed isometry, all but an explicitly bounded number of
incidences `(x, a) ∈ B × S` have a length `|x − a|` outside the difference set of `S` and
of multiplicity at most two, the partner of `(x, a)` being `(g_x a, g_x x)`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap

namespace Discard

open scoped Classical

/-! ## Sidon uniqueness -/

lemma sidon_sum {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {a b c d : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (h : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  hsid a (mem_coe.mpr ha) c (mem_coe.mpr hc) b (mem_coe.mpr hb) d (mem_coe.mpr hd) h

lemma sidon_diff {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {a b c d : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (h : (a : ℤ) - b = c - d) (hne : a ≠ b) :
    a = c ∧ b = d := by
  rcases sidon_sum hsid ha hd hc hb (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2.symm⟩
  · exact absurd h1 hne

/-! ## Isometries -/

/-- The isometry of sign `s` that sends `x` to `y`. -/
def via (s : Bool) (x y : ℤ) : Bool × ℤ := (s, if s then y + x else y - x)

lemma iso_via (s : Bool) (x y : ℤ) : iso (via s x y) x = y := by
  cases s <;> simp [iso, via]

/-- The points of `S` that `g` sends into `X` correspond to the hits of the inverse map. -/
lemma card_preimage_le (S X : Finset ℕ) (g : Bool × ℤ) :
    (S.filter fun a : ℕ => ∃ y ∈ X, iso g a = (y : ℤ)).card ≤ (hits S X (isoInv g)).card := by
  refine card_le_card_of_injOn (fun a => (iso g a).toNat) ?_ ?_
  · intro a ha
    obtain ⟨haS, y, hy, hga⟩ := mem_filter.mp ha
    simp only [hga, Int.toNat_natCast]
    exact mem_coe.mpr (mem_hits.mpr ⟨hy, a, haS, by rw [← hga, iso_isoInv]⟩)
  · intro a ha b hb heq
    rw [mem_coe] at ha hb
    obtain ⟨-, y, -, hga⟩ := mem_filter.mp ha
    obtain ⟨-, y', -, hgb⟩ := mem_filter.mp hb
    simp only [hga, hgb, Int.toNat_natCast] at heq
    have h := congrArg (iso (isoInv g)) (hga.trans ((congrArg Nat.cast heq).trans hgb.symm))
    rw [iso_isoInv, iso_isoInv] at h
    exact_mod_cast h

/-! ## Double counting with Cauchy–Schwarz -/

lemma card_filter_product (T X : Finset ℕ) (R : ℕ → ℕ → Prop) [∀ t x, Decidable (R t x)] :
    ((T ×ˢ X).filter fun p : ℕ × ℕ => R p.1 p.2).card = ∑ t ∈ T, (X.filter (R t)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- If every `x` is related to at most `c` indices and two distinct `x` have at most one
common index, the relation has at most `√(|T| (|X| c + |X|²))` pairs. -/
lemma sq_card_rel_le (T X : Finset ℕ) (R : ℕ → ℕ → Prop) [∀ t x, Decidable (R t x)] (c : ℕ)
    (h1 : ∀ x ∈ X, (T.filter fun t => R t x).card ≤ c)
    (h2 : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (T.filter fun t => R t x ∧ R t x').card ≤ 1) :
    ((T ×ˢ X).filter fun p : ℕ × ℕ => R p.1 p.2).card ^ 2 ≤
      T.card * (X.card * c + X.card ^ 2) := by
  rw [card_filter_product]
  refine sq_sum_le_card_mul_sum_sq.trans (Nat.mul_le_mul_left _ ?_)
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := X ×ˢ X)
    (fun (t : ℕ) (p : ℕ × ℕ) => R t p.1 ∧ R t p.2)
  have hleft : ∀ t ∈ T, (X.filter (R t)).card ^ 2 =
      (bipartiteAbove (fun (t : ℕ) (p : ℕ × ℕ) => R t p.1 ∧ R t p.2) (X ×ˢ X) t).card := by
    intro t _
    rw [sq, ← card_product]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_product, bipartiteAbove, mem_filter]
    tauto
  rw [sum_congr rfl hleft, hdc]
  have hright : ∀ p ∈ X ×ˢ X,
      (bipartiteBelow (fun (t : ℕ) (p : ℕ × ℕ) => R t p.1 ∧ R t p.2) T p).card ≤
        if p.1 = p.2 then c else 1 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    simp only [bipartiteBelow]
    split_ifs with hxy
    · refine (card_le_card ?_).trans (h1 x hx)
      intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.1⟩
    · exact h2 x hx y hy hxy
  refine (sum_le_sum hright).trans ?_
  rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have hdiag : ((X ×ˢ X).filter fun p : ℕ × ℕ => p.1 = p.2).card = X.card := by
    rw [← diag_eq_filter, diag_card]
  have hoff : ((X ×ˢ X).filter fun p : ℕ × ℕ => ¬p.1 = p.2).card ≤ X.card ^ 2 := by
    rw [sq, ← card_product]
    exact card_filter_le _ _
  rw [hdiag]
  omega

lemma real_le_of_sq_le {N K : ℕ} (h : N ^ 2 ≤ K) : (N : ℝ) ≤ √(K : ℝ) := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact_mod_cast h

/-- Incidences `(x, a)` with `x = 2a − u`, `u ∈ S`. -/
lemma card_doubled_seed_le {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (B : Finset ℕ) :
    (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ u ∈ S, p.1 + u = 2 * p.2).card : ℝ) ≤
      S.card * √(2 * B.card) := by
  have h1 : ∀ a ∈ S, (B.filter fun x => ∃ u ∈ S, x + u = 2 * a).card ≤ S.card := by
    intro a _
    refine card_le_card_of_injOn (fun x => 2 * a - x) ?_ ?_
    · intro x hx
      obtain ⟨-, u, hu, h⟩ := mem_filter.mp hx
      have e : 2 * a - x = u := by omega
      simp only [e]
      exact mem_coe.mpr hu
    · intro x hx x' hx' heq
      rw [mem_coe] at hx hx'
      obtain ⟨-, u, hu, h⟩ := mem_filter.mp hx
      obtain ⟨-, u', hu', h'⟩ := mem_filter.mp hx'
      simp only at heq
      omega
  have h2 : ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' →
      (B.filter fun x => (∃ u ∈ S, x + u = 2 * a) ∧ ∃ u ∈ S, x + u = 2 * a').card ≤ 1 := by
    intro a _ a' _ hne
    refine card_le_one.mpr fun x hx x' hx' => ?_
    obtain ⟨-, ⟨u, hu, e1⟩, ⟨v, hv, e2⟩⟩ := mem_filter.mp hx
    obtain ⟨-, ⟨u', hu', e1'⟩, ⟨v', hv', e2'⟩⟩ := mem_filter.mp hx'
    have := sidon_diff hsid hu hv hu' hv' (by omega) (by omega)
    omega
  have h := real_le_of_sq_le
    (sq_card_rel_le B S (fun x a => ∃ u ∈ S, x + u = 2 * a) S.card h1 h2)
  refine h.trans (le_of_eq ?_)
  have e : ((B.card * (S.card * S.card + S.card ^ 2) : ℕ) : ℝ) =
      (S.card : ℝ) ^ 2 * (2 * B.card) := by
    push_cast
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Incidences `(x, a)` with `2a − x` a further point of `B`. -/
lemma card_doubled_outsider_le {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (B : Finset ℕ) :
    (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, p.1 + y = 2 * p.2).card : ℝ) ≤
      B.card * √(S.card + B.card) := by
  have h1 : ∀ x ∈ B, (B.filter fun y => ∃ a ∈ S, x + y = 2 * a).card ≤ S.card := by
    intro x _
    refine card_le_card_of_injOn (fun y => (x + y) / 2) ?_ ?_
    · intro y hy
      obtain ⟨-, a, ha, h⟩ := mem_filter.mp hy
      have e : (x + y) / 2 = a := by omega
      simp only [e]
      exact mem_coe.mpr ha
    · intro y hy y' hy' heq
      rw [mem_coe] at hy hy'
      obtain ⟨-, a, ha, h⟩ := mem_filter.mp hy
      obtain ⟨-, a', ha', h'⟩ := mem_filter.mp hy'
      simp only at heq
      omega
  have h2 : ∀ x ∈ B, ∀ x' ∈ B, x ≠ x' →
      (B.filter fun y => (∃ a ∈ S, x + y = 2 * a) ∧ ∃ a ∈ S, x' + y = 2 * a).card ≤ 1 := by
    intro x _ x' _ hne
    refine card_le_one.mpr fun y hy y' hy' => ?_
    obtain ⟨-, ⟨a, ha, e1⟩, ⟨b, hb, e2⟩⟩ := mem_filter.mp hy
    obtain ⟨-, ⟨a', ha', e1'⟩, ⟨b', hb', e2'⟩⟩ := mem_filter.mp hy'
    have := sidon_diff hsid ha hb ha' hb' (by omega) (by omega)
    omega
  have h := sq_card_rel_le B B (fun y x => ∃ a ∈ S, x + y = 2 * a) S.card h1 h2
  have hinj : ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, p.1 + y = 2 * p.2).card ≤
      ((B ×ˢ B).filter fun p : ℕ × ℕ => ∃ a ∈ S, p.2 + p.1 = 2 * a).card := by
    refine card_le_card_of_injOn (fun p => (2 * p.2 - p.1, p.1)) ?_ ?_
    · rintro ⟨x, a⟩ hp
      rw [mem_coe, mem_filter] at hp
      obtain ⟨hp, y, hy, h⟩ := hp
      obtain ⟨hx, ha⟩ := mem_product.mp hp
      simp only at h
      have e : 2 * a - x = y := by omega
      rw [mem_coe, mem_filter]
      simp only [e]
      exact ⟨mem_product.mpr ⟨hy, hx⟩, a, ha, h⟩
    · rintro ⟨x, a⟩ hp ⟨x', a'⟩ hp' heq
      rw [mem_coe, mem_filter] at hp hp'
      obtain ⟨-, y, -, h⟩ := hp
      obtain ⟨-, y', -, h'⟩ := hp'
      simp only [Prod.mk.injEq] at heq h h' ⊢
      omega
  have h' := real_le_of_sq_le ((Nat.pow_le_pow_left hinj 2).trans h)
  refine h'.trans (le_of_eq ?_)
  have e : ((B.card * (B.card * S.card + B.card ^ 2) : ℕ) : ℝ) =
      (B.card : ℝ) ^ 2 * (S.card + B.card) := by
    push_cast
    ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-! ## Counting helpers -/

lemma card_filter_diff_le_one {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {d : ℤ}
    (hd : d ≠ 0) : (S.filter fun a : ℕ => ∃ u ∈ S, (a : ℤ) - u = d).card ≤ 1 := by
  refine card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨ha, u, hu, h1⟩ := mem_filter.mp ha
  obtain ⟨hb, w, hw, h2⟩ := mem_filter.mp hb
  exact (sidon_diff hsid ha hu hb hw (by omega) (by omega)).1

lemma card_filter_sum_le_two {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (σ : ℤ) :
    (S.filter fun a : ℕ => ∃ u ∈ S, (a : ℤ) + u = σ).card ≤ 2 := by
  by_contra hcon
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hcon)
  obtain ⟨ha, u, hu, h1⟩ := mem_filter.mp ha
  obtain ⟨hb, v, hv, h2⟩ := mem_filter.mp hb
  obtain ⟨hc, w, hw, h3⟩ := mem_filter.mp hc
  rcases sidon_sum hsid ha hu hb hv (by omega) with ⟨h, -⟩ | ⟨h4, -⟩
  · exact hab h
  · rcases sidon_sum hsid ha hu hc hw (by omega) with ⟨h, -⟩ | ⟨h5, -⟩
    · exact hac h
    · omega

lemma card_filter_sum_or_diff_le {S : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) (σ : ℤ) {d : ℤ}
    (hd : d ≠ 0) :
    (S.filter fun a : ℕ => (∃ u ∈ S, (a : ℤ) + u = σ) ∨ ∃ u ∈ S, (a : ℤ) - u = d).card ≤ 3 := by
  rw [filter_or]
  exact (card_union_le _ _).trans
    (add_le_add (card_filter_sum_le_two hsid σ) (card_filter_diff_le_one hsid hd))

/-! ## Incidences charged to an edge or to a repeated seed point -/

section Classes

variable {S B : Finset ℕ} {G : SimpleGraph ℕ}

/-- Incidences `(x, a)` charged to a graph edge `x y` with `y ∈ Y`: three per edge. -/
lemma card_edge_rel_le (hsid : IsSidon (S : Set ℕ)) (Y : Finset ℕ) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ Y, G.Adj p.1 y ∧
        ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)).card ≤
      ((B ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card * 3 := by
  let F : ℕ × ℕ → Finset (ℕ × ℕ) := fun e =>
    (S.filter fun a : ℕ => (∃ w ∈ S, (a : ℤ) + w = e.1 + e.2) ∨
      ∃ w ∈ S, (a : ℤ) - w = e.1 - e.2).image fun a => (e.1, a)
  refine (card_le_card (t := ((B ×ˢ Y).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).biUnion F)
    ?_).trans (card_biUnion_le_card_mul _ _ 3 ?_)
  · rintro ⟨x, a⟩ hp
    obtain ⟨hp, y, hy, hadj, hrel⟩ := mem_filter.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hadj⟩,
      mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hrel⟩, rfl⟩⟩
  · rintro ⟨x, y⟩ he
    have hne : x ≠ y := G.ne_of_adj (mem_filter.mp he).2
    exact card_image_le.trans (card_filter_sum_or_diff_le hsid _ (by simp only; omega))

/-- Incidences `(x, a)` with a second seed point at the same distance from `x`. -/
lemma card_same_outsider_le (hsid : IsSidon (S : Set ℕ)) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, (p.2 : ℤ) + a' = 2 * p.1).card ≤
      2 * B.card := by
  refine card_le_mul_card_image_of_maps_to (f := Prod.fst) (t := B)
    (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1) 2 fun x _ => ?_
  refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans (card_filter_sum_le_two hsid (2 * x))
  · rintro ⟨x', a⟩ hp
    rw [mem_coe, mem_filter, mem_filter] at hp
    obtain ⟨⟨hp, a', ha', h⟩, hx⟩ := hp
    simp only at hx h
    subst hx
    exact mem_coe.mpr (mem_filter.mpr ⟨(mem_product.mp hp).2, a', ha', h⟩)
  · rintro ⟨x1, a1⟩ h1 ⟨x2, a2⟩ h2 heq
    rw [mem_coe, mem_filter] at h1 h2
    have e1 : x1 = x := h1.2
    have e2 : x2 = x := h2.2
    have e3 : a1 = a2 := heq
    rw [e1, e2, e3]

end Classes

/-! ## The three kinds of adjacent pairs -/

lemma card_edges_le {U S B : Finset ℕ} (G : SimpleGraph ℕ) (hSU : S ⊆ U) (hB : B ⊆ U \ S) :
    ((B ×ˢ S).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card +
        ((S ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card +
      ((B ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card ≤ (adjacentPairs G U).card := by
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hBS : ∀ x ∈ B, x ∉ S := fun x hx => (mem_sdiff.mp (hB hx)).2
  have d1 : Disjoint ((B ×ˢ S).filter fun e : ℕ × ℕ => G.Adj e.1 e.2)
      ((S ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2) := by
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_filter, mem_product] at h1 h2
    exact hBS _ h1.1.1 h2.1.1
  have d2 : Disjoint (((B ×ˢ S).filter fun e : ℕ × ℕ => G.Adj e.1 e.2) ∪
      ((S ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2))
      ((B ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2) := by
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_union, mem_filter, mem_product] at h1 h2
    rcases h1 with h1 | h1
    · exact hBS _ h2.1.2 h1.1.2
    · exact hBS _ h2.1.1 h1.1.1
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  refine card_le_card fun e he => ?_
  simp only [mem_union, mem_filter, mem_product] at he
  simp only [adjacentPairs, mem_filter, mem_product]
  rcases he with (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact ⟨⟨hBU h1, hSU h2⟩, h3⟩
  · exact ⟨⟨hSU h1, hBU h2⟩, h3⟩
  · exact ⟨⟨hBU h1, hBU h2⟩, h3⟩

/-! ## Edge-free additive quadruples -/

/-- The four entries of a quadruple. -/
def entries (t : ℕ × ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2.1, t.2.2.2}

lemma exists_quad_sorted {U : Finset ℕ} {p q r s : ℕ} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
    (hs : s ∈ U) (h : p + q = r + s) (h1 : p < r) (h2 : r < s) :
    ∃ t ∈ additiveQuadruples U, ∀ z, z ∈ entries t ↔ (z = p ∨ z = q ∨ z = r ∨ z = s) := by
  refine ⟨(p, r, s, q),
    mem_additiveQuadruples.mpr ⟨hp, hr, hs, hq, h1, h2, by omega, h⟩, fun z => ?_⟩
  simp only [entries, mem_insert, mem_singleton]
  tauto

lemma exists_quad {U : Finset ℕ} {p q r s : ℕ} (hp : p ∈ U) (hq : q ∈ U) (hr : r ∈ U)
    (hs : s ∈ U) (h : p + q = r + s) (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s) (hpq : p ≠ q) :
    ∃ t ∈ additiveQuadruples U, ∀ z, z ∈ entries t ↔ (z = p ∨ z = q ∨ z = r ∨ z = s) := by
  have key : (p < r ∧ r < s) ∨ (p < s ∧ s < r) ∨ (q < r ∧ r < s) ∨ (q < s ∧ s < r) ∨
      (r < p ∧ p < q) ∨ (r < q ∧ q < p) ∨ (s < p ∧ p < q) ∨ (s < q ∧ q < p) := by omega
  rcases key with h' | h' | h' | h' | h' | h' | h' | h'
  · exact exists_quad_sorted hp hq hr hs h h'.1 h'.2
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hp hq hs hr (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hq hp hr hs (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hq hp hs hr (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hr hs hp hq (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hr hs hq hp (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hs hr hp hq (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩
  · obtain ⟨t, ht, hz⟩ := exists_quad_sorted hs hr hq hp (by omega) h'.1 h'.2
    exact ⟨t, ht, fun z => (hz z).trans (by tauto)⟩

/-- The ordered pairs of entries of the edge-free additive quadruples. -/
noncomputable def quadPairs (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (edgeFreeQuadruples G U).biUnion fun t => entries t ×ˢ entries t

lemma card_quadPairs_le (G : SimpleGraph ℕ) (U : Finset ℕ) :
    (quadPairs G U).card ≤ (edgeFreeQuadruples G U).card * 16 := by
  refine card_biUnion_le_card_mul _ _ 16 fun t _ => ?_
  rw [card_product]
  have h : (entries t).card ≤ 4 := card_le_four
  nlinarith

lemma mem_quadPairs {G : SimpleGraph ℕ} {U : Finset ℕ} {p q r s : ℕ} (hp : p ∈ U)
    (hq : q ∈ U) (hr : r ∈ U) (hs : s ∈ U) (h : p + q = r + s) (hpr : p ≠ r) (hps : p ≠ s)
    (hrs : r ≠ s) (hpq : p ≠ q) (n1 : ¬G.Adj p q) (n2 : ¬G.Adj p r) (n3 : ¬G.Adj p s)
    (n4 : ¬G.Adj q r) (n5 : ¬G.Adj q s) (n6 : ¬G.Adj r s) {x a : ℕ}
    (hx : x = p ∨ x = q ∨ x = r ∨ x = s) (ha : a = p ∨ a = q ∨ a = r ∨ a = s) :
    (x, a) ∈ quadPairs G U := by
  obtain ⟨t, ht, hz⟩ := exists_quad hp hq hr hs h hpr hps hrs hpq
  refine mem_biUnion.mpr ⟨t, ?_, mem_product.mpr ⟨(hz x).mpr hx, (hz a).mpr ha⟩⟩
  simp only [edgeFreeQuadruples, mem_filter]
  refine ⟨ht, ?_⟩
  intro z hz1 w hw1 _ hzw
  have hz2 := (hz z).mp (mem_coe.mp hz1)
  have hw2 := (hz w).mp (mem_coe.mp hw1)
  rcases hz2 with rfl | rfl | rfl | rfl <;> rcases hw2 with rfl | rfl | rfl | rfl <;>
    first
    | exact G.ne_of_adj hzw rfl
    | exact n1 hzw | exact n1 hzw.symm | exact n2 hzw | exact n2 hzw.symm
    | exact n3 hzw | exact n3 hzw.symm | exact n4 hzw | exact n4 hzw.symm
    | exact n5 hzw | exact n5 hzw.symm | exact n6 hzw | exact n6 hzw.symm

/-! ## Comparisons through an unlisted isometry -/

section Light

variable {S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)} {n : ℕ}

/-- Edge `x a'`: the unlisted isometry takes `x` to `a'` and `a` into `B`. -/
lemma card_light_fst_le (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, (hits S B g).card ≤ n) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, G.Adj p.1 a' ∧ ∃ s : Bool,
        via s (p.1 : ℤ) (a' : ℤ) ∉ Λ ∧
          ∃ y ∈ B, iso (via s (p.1 : ℤ) (a' : ℤ)) p.2 = (y : ℤ)).card ≤
      ((B ×ˢ S).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card * (2 * n) := by
  let F : ℕ × ℕ → Bool → Finset (ℕ × ℕ) := fun e s =>
    if via s (e.1 : ℤ) (e.2 : ℤ) ∈ Λ then ∅ else
      (S.filter fun a : ℕ => ∃ y ∈ B, iso (via s (e.1 : ℤ) (e.2 : ℤ)) a = (y : ℤ)).image
        fun a => (e.1, a)
  have hF : ∀ e s, (F e s).card ≤ n := by
    intro e s
    simp only [F]
    split_ifs with h
    · simp
    · refine card_image_le.trans ((card_preimage_le S B _).trans (hlight _ fun h' => h ?_))
      have := hinv _ h'
      rwa [isoInv_isoInv] at this
  refine (card_le_card (t := ((B ×ˢ S).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).biUnion
    fun e => F e false ∪ F e true) ?_).trans (card_biUnion_le_card_mul _ _ (2 * n) fun e _ => ?_)
  · rintro ⟨x, a⟩ hp
    obtain ⟨hp, a', ha', hadj, s, hs, y, hy, hiso⟩ := mem_filter.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    refine mem_biUnion.mpr ⟨(x, a'), mem_filter.mpr ⟨mem_product.mpr ⟨hx, ha'⟩, hadj⟩, ?_⟩
    have hmem : (x, a) ∈ F (x, a') s := by
      simp only [F, if_neg hs]
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, y, hy, hiso⟩, rfl⟩
    cases s
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem
  · have h1 := hF e false
    have h2 := hF e true
    exact (card_union_le _ _).trans (by omega)

/-- Edge `a y`: the unlisted isometry takes `a` to `y` and `x` into `S`. -/
lemma card_light_snd_le (hlight : ∀ g ∉ Λ, (hits S B g).card ≤ n) :
    ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, G.Adj p.2 y ∧ ∃ s : Bool,
        via s (p.2 : ℤ) (y : ℤ) ∉ Λ ∧ p.1 ∈ hits S B (via s (p.2 : ℤ) (y : ℤ))).card ≤
      ((S ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).card * (2 * n) := by
  let F : ℕ × ℕ → Bool → Finset (ℕ × ℕ) := fun e s =>
    if via s (e.1 : ℤ) (e.2 : ℤ) ∈ Λ then ∅ else
      (hits S B (via s (e.1 : ℤ) (e.2 : ℤ))).image fun x => (x, e.1)
  have hF : ∀ e s, (F e s).card ≤ n := by
    intro e s
    simp only [F]
    split_ifs with h
    · simp
    · exact card_image_le.trans (hlight _ h)
  refine (card_le_card (t := ((S ×ˢ B).filter fun e : ℕ × ℕ => G.Adj e.1 e.2).biUnion
    fun e => F e false ∪ F e true) ?_).trans (card_biUnion_le_card_mul _ _ (2 * n) fun e _ => ?_)
  · rintro ⟨x, a⟩ hp
    obtain ⟨hp, y, hy, hadj, s, hs, hxh⟩ := mem_filter.mp hp
    obtain ⟨hx, ha⟩ := mem_product.mp hp
    refine mem_biUnion.mpr ⟨(a, y), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hy⟩, hadj⟩, ?_⟩
    have hmem : (x, a) ∈ F (a, y) s := by
      simp only [F, if_neg hs]
      exact mem_image.mpr ⟨x, hxh, rfl⟩
    cases s
    · exact mem_union_left _ hmem
    · exact mem_union_right _ hmem
  · have h1 := hF e false
    have h2 := hF e true
    exact (card_union_le _ _).trans (by omega)

end Light

lemma card_union_le_add {A R : Finset (ℕ × ℕ)} {k : ℕ} (h : R.card ≤ k) :
    (A ∪ R).card ≤ A.card + k :=
  (card_union_le _ _).trans (Nat.add_le_add_left h _)

/-! ## The kept incidences -/

/-- Incidences that are not graph edges and whose length is not a difference of `S`. -/
def Rem (G : SimpleGraph ℕ) (S : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  ¬G.Adj p.1 p.2 ∧ ∀ u ∈ S, ∀ w ∈ S, ((u : ℤ) - w).natAbs ≠ ((p.1 : ℤ) - p.2).natAbs

/-- The kept incidences: every other remaining incidence of the same length is the partner
prescribed by `gx`. -/
def Good (G : SimpleGraph ℕ) (S B : Finset ℕ) (gx : ℕ → Bool × ℤ) (p : ℕ × ℕ) : Prop :=
  Rem G S p ∧ ∀ p' ∈ B ×ˢ S, p' ≠ p → Rem G S p' →
    ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
      (p'.1 : ℤ) = iso (gx p.1) p.2 ∧ (p'.2 : ℤ) = iso (gx p.1) p.1

/-- The nine charged classes of incidences. -/
noncomputable def charged (G : SimpleGraph ℕ) (U S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) :
    Finset (ℕ × ℕ) :=
  ((B ×ˢ S).filter fun p : ℕ × ℕ => G.Adj p.1 p.2) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ u ∈ S, p.1 + u = 2 * p.2) ∪
  (quadPairs G U ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ S, G.Adj p.1 y ∧
      ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, (p.2 : ℤ) + a' = 2 * p.1) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, p.1 + y = 2 * p.2) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, G.Adj p.1 y ∧
      ((∃ w ∈ S, (p.2 : ℤ) + w = p.1 + y) ∨ ∃ w ∈ S, (p.2 : ℤ) - w = p.1 - y)) ∪
  (((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ a' ∈ S, G.Adj p.1 a' ∧ ∃ s : Bool,
      via s (p.1 : ℤ) (a' : ℤ) ∉ Λ ∧
        ∃ y ∈ B, iso (via s (p.1 : ℤ) (a' : ℤ)) p.2 = (y : ℤ)) ∪
  ((B ×ˢ S).filter fun p : ℕ × ℕ => ∃ y ∈ B, G.Adj p.2 y ∧ ∃ s : Bool,
      via s (p.2 : ℤ) (y : ℤ) ∉ Λ ∧
        p.1 ∈ hits S B (via s (p.2 : ℤ) (y : ℤ))))))))))

/-- An incidence in none of the nine charged classes is kept. -/
lemma good_of_not_charged {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)}
    {gx : ℕ → Bool × ℤ} (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hBU : B ⊆ U)
    (hBS : ∀ x ∈ B, x ∉ S) (hgx : ∀ x ∈ B, ∀ g ∈ Λ, x ∈ hits S B g → gx x = g) :
    ∀ x ∈ B, ∀ a ∈ S, ¬G.Adj x a → (¬∃ u ∈ S, x + u = 2 * a) →
      (x, a) ∉ quadPairs G U →
      (¬∃ y ∈ S, G.Adj x y ∧
        ((∃ w ∈ S, (a : ℤ) + w = x + y) ∨ ∃ w ∈ S, (a : ℤ) - w = x - y)) →
      (¬∃ a' ∈ S, (a : ℤ) + a' = 2 * x) → (¬∃ y ∈ B, x + y = 2 * a) →
      (¬∃ y ∈ B, G.Adj x y ∧
        ((∃ w ∈ S, (a : ℤ) + w = x + y) ∨ ∃ w ∈ S, (a : ℤ) - w = x - y)) →
      (¬∃ a' ∈ S, G.Adj x a' ∧ ∃ s : Bool, via s (x : ℤ) (a' : ℤ) ∉ Λ ∧
        ∃ y ∈ B, iso (via s (x : ℤ) (a' : ℤ)) a = (y : ℤ)) →
      (¬∃ y ∈ B, G.Adj a y ∧ ∃ s : Bool, via s (a : ℤ) (y : ℤ) ∉ Λ ∧
        x ∈ hits S B (via s (a : ℤ) (y : ℤ))) → Good G S B gx (x, a) := by
  intro x hx a ha n1 n2a nq n2e n3x n3a n3e n3h1 n3h2
  have hxS : x ∉ S := hBS x hx
  have hxa : x ≠ a := fun h => hxS (by rw [h]; exact ha)
  have hSS : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬G.Adj u w :=
    fun u hu w hw huw => hind (mem_coe.mpr hu) (mem_coe.mpr hw) huw
  -- the length of `(x, a)` is not a difference of `S`
  have hdiff : ∀ u ∈ S, ∀ w ∈ S, (x : ℤ) - a = u - w → False := by
    intro u hu w hw h
    have hxu : x ≠ u := fun h => hxS (by rw [h]; exact hu)
    have hxw : x ≠ w := fun h => hxS (by rw [h]; exact hw)
    by_cases hau : a = u
    · exact n2a ⟨w, hw, by omega⟩
    have haw : a ≠ w := by omega
    have huw : u ≠ w := by omega
    by_cases e1 : G.Adj x w
    · exact n2e ⟨w, hw, e1, Or.inl ⟨u, hu, by omega⟩⟩
    by_cases e2 : G.Adj x u
    · exact n2e ⟨u, hu, e2, Or.inr ⟨w, hw, by omega⟩⟩
    exact nq (mem_quadPairs (hBU hx) (hSU hw) (hSU ha) (hSU hu) (by omega) hxa hxu hau hxw
      e1 n1 e2 (hSS w hw a ha (Ne.symm haw)) (hSS w hw u hu (Ne.symm huw))
      (hSS a ha u hu hau) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))
  refine ⟨⟨n1, ?_⟩, ?_⟩
  · intro u hu w hw habs
    have habs' : ((u : ℤ) - w).natAbs = ((x : ℤ) - a).natAbs := habs
    rcases Int.natAbs_eq_natAbs_iff.mp habs' with h | h
    · exact hdiff u hu w hw (by omega)
    · exact hdiff w hw u hu (by omega)
  · rintro ⟨y, a'⟩ hp' hne ⟨m1, -⟩ hd
    obtain ⟨hy, ha'⟩ := mem_product.mp hp'
    have m1' : ¬G.Adj y a' := m1
    have hyS : y ∉ S := hBS y hy
    have hxa' : x ≠ a' := fun h => hxS (by rw [h]; exact ha')
    have hya : y ≠ a := fun h => hyS (by rw [h]; exact ha)
    have hd' : ((x : ℤ) - a).natAbs = ((y : ℤ) - a').natAbs := hd
    have hne' : ¬(y = x ∧ a' = a) := fun h => hne (Prod.ext h.1 h.2)
    show (y : ℤ) = iso (gx x) a ∧ (a' : ℤ) = iso (gx x) x
    -- the comparison goes through the isometry taking `x` to `a'` and `a` to `y`
    have stepA : ∀ s : Bool, iso (via s (x : ℤ) (a' : ℤ)) a = (y : ℤ) →
        via s (a : ℤ) (y : ℤ) = via s (x : ℤ) (a' : ℤ) → (G.Adj x a' ∨ G.Adj a y) →
        (y : ℤ) = iso (gx x) a ∧ (a' : ℤ) = iso (gx x) x := by
      intro s h1 h2 hadj
      have hxh : x ∈ hits S B (via s (x : ℤ) (a' : ℤ)) :=
        mem_hits.mpr ⟨hx, a', ha', iso_via s _ _⟩
      by_cases hΛ : via s (x : ℤ) (a' : ℤ) ∈ Λ
      · rw [hgx x hx _ hΛ hxh, h1, iso_via]
        exact ⟨rfl, rfl⟩
      · rcases hadj with hadj | hadj
        · exact (n3h1 ⟨a', ha', hadj, s, hΛ, y, hy, h1⟩).elim
        · exact (n3h2 ⟨y, hy, hadj, s, by rw [h2]; exact hΛ, by rw [h2]; exact hxh⟩).elim
    rcases Int.natAbs_eq_natAbs_iff.mp hd' with h | h
    · -- translated incidences, `x + a' = y + a`: the isometry is a reflection
      by_cases hxy : x = y
      · exact absurd ⟨hxy.symm, by omega⟩ hne'
      by_cases haa : a = a'
      · exact absurd (by omega : x = y) hxy
      have i1 : iso (via true (x : ℤ) (a' : ℤ)) a = (y : ℤ) := by
        simp only [iso, via, if_true]
        omega
      have i2 : via true (a : ℤ) (y : ℤ) = via true (x : ℤ) (a' : ℤ) := by
        simp only [via, if_true, Prod.mk.injEq, true_and]
        omega
      by_cases e1 : G.Adj x a'
      · exact stepA true i1 i2 (Or.inl e1)
      by_cases e2 : G.Adj a y
      · exact stepA true i1 i2 (Or.inr e2)
      by_cases e3 : G.Adj x y
      · exact (n3e ⟨y, hy, e3, Or.inr ⟨a', ha', by omega⟩⟩).elim
      exact (nq (mem_quadPairs (hBU hx) (hSU ha') (hBU hy) (hSU ha) (by omega) hxy hxa hya
        hxa' e1 e3 n1 (fun h => m1' h.symm) (hSS a' ha' a ha (Ne.symm haa))
        (fun h => e2 h.symm) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))).elim
    · -- reflected incidences, `x + y = a + a'`: the isometry is a translation
      by_cases hxy : x = y
      · exact (n3x ⟨a', ha', by omega⟩).elim
      by_cases haa : a = a'
      · exact (n3a ⟨y, hy, by omega⟩).elim
      have i1 : iso (via false (x : ℤ) (a' : ℤ)) a = (y : ℤ) := by
        simp only [iso, via, Bool.false_eq_true, if_false]
        omega
      have i2 : via false (a : ℤ) (y : ℤ) = via false (x : ℤ) (a' : ℤ) := by
        simp only [via, Bool.false_eq_true, if_false, Prod.mk.injEq, true_and]
        omega
      by_cases e1 : G.Adj x a'
      · exact stepA false i1 i2 (Or.inl e1)
      by_cases e2 : G.Adj a y
      · exact stepA false i1 i2 (Or.inr e2)
      by_cases e3 : G.Adj x y
      · exact (n3e ⟨y, hy, e3, Or.inl ⟨a', ha', by omega⟩⟩).elim
      exact (nq (mem_quadPairs (hBU hx) (hBU hy) (hSU ha) (hSU ha') (by omega) hxa hxa' haa
        hxy e3 n1 e1 (fun h => e2 h.symm) m1' (hSS a ha a' ha' haa)
        (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))).elim

lemma sdiff_subset_charged {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)}
    {gx : ℕ → Bool × ℤ} (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hBU : B ⊆ U)
    (hBS : ∀ x ∈ B, x ∉ S) (hgx : ∀ x ∈ B, ∀ g ∈ Λ, x ∈ hits S B g → gx x = g) :
    (B ×ˢ S) \ (B ×ˢ S).filter (Good G S B gx) ⊆ charged G U S B Λ := by
  rintro ⟨x, a⟩ hp
  obtain ⟨hI, hng⟩ := mem_sdiff.mp hp
  obtain ⟨hx, ha⟩ := mem_product.mp hI
  by_contra hcon
  simp only [charged, mem_union, mem_filter, not_or] at hcon
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcon
  exact hng (mem_filter.mpr ⟨hI, good_of_not_charged hSU hind hBU hBS hgx x hx a ha
    (fun h => c1 ⟨hI, h⟩) (fun h => c2 ⟨hI, h⟩) c3
    (fun h => c4 ⟨hI, h⟩) (fun h => c5 ⟨hI, h⟩) (fun h => c6 ⟨hI, h⟩) (fun h => c7 ⟨hI, h⟩)
    (fun h => c8 ⟨hI, h⟩) (fun h => c9 ⟨hI, h⟩)⟩)

lemma final_arith {c t1 t2a tq t2e t3x t3a t3e t3h1 t3h2 e2 e3 E Q n b : ℕ} {H r1 r2 : ℝ}
    (hc : c ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + (t3h1 + t3h2))))))))
    (b2a : (t2a : ℝ) ≤ r1) (bq : tq ≤ Q * 16) (b2e : t2e ≤ t1 * 3) (b3x : t3x ≤ 2 * b)
    (b3a : (t3a : ℝ) ≤ r2) (b3e : t3e ≤ e3 * 3) (b3h1 : t3h1 ≤ t1 * (2 * n))
    (b3h2 : t3h2 ≤ e2 * (2 * n)) (be : t1 + e2 + e3 ≤ E) (hn : (n : ℝ) ≤ H) :
    (c : ℝ) ≤ (13 / 2 + 2 * H) * E + 48 * Q + r1 + r2 + 2 * b := by
  have hcR : (c : ℝ) ≤ t1 + (t2a + (tq + (t2e + (t3x + (t3a + (t3e + (t3h1 + t3h2))))))) := by
    exact_mod_cast hc
  have bqR : (tq : ℝ) ≤ Q * 16 := by exact_mod_cast bq
  have b2eR : (t2e : ℝ) ≤ t1 * 3 := by exact_mod_cast b2e
  have b3xR : (t3x : ℝ) ≤ 2 * b := by exact_mod_cast b3x
  have b3eR : (t3e : ℝ) ≤ e3 * 3 := by exact_mod_cast b3e
  have b3h1R : (t3h1 : ℝ) ≤ t1 * (2 * n) := by exact_mod_cast b3h1
  have b3h2R : (t3h2 : ℝ) ≤ e2 * (2 * n) := by exact_mod_cast b3h2
  have beR : (t1 : ℝ) + e2 + e3 ≤ E := by exact_mod_cast be
  have h1 : (0 : ℝ) ≤ t1 := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ e2 := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ e3 := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hprod : ((t1 : ℝ) + e2) * (2 * n) ≤ E * (2 * H) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  linarith

/-- The charged classes are small. -/
lemma card_charged_le {U S B : Finset ℕ} {G : SimpleGraph ℕ} {Λ : Finset (Bool × ℤ)}
    (hSU : S ⊆ U) (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ U \ S) {H : ℝ} {n : ℕ}
    (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) (hlight : ∀ g ∉ Λ, (hits S B g).card ≤ n)
    (hn : (n : ℝ) ≤ H) :
    ((charged G U S B Λ).card : ℝ) ≤ (13 / 2 + 2 * H) * (adjacentPairs G U).card +
      48 * (edgeFreeQuadruples G U).card + S.card * √(2 * B.card) +
      B.card * √(S.card + B.card) + 2 * B.card := by
  have hc : (charged G U S B Λ).card ≤ _ := card_union_le_add (card_union_le_add
    (card_union_le_add (card_union_le_add (card_union_le_add (card_union_le_add
      (card_union_le_add (card_union_le _ _)))))))
  exact final_arith hc (card_doubled_seed_le hsid B) (card_quadPairs_le G U)
    (card_edge_rel_le (B := B) (G := G) hsid S) (card_same_outsider_le (B := B) hsid)
    (card_doubled_outsider_le hsid B) (card_edge_rel_le (B := B) (G := G) hsid B)
    (card_light_fst_le (G := G) hinv hlight) (card_light_snd_le (G := G) hlight)
    (card_edges_le G hSU hB) hn

end Discard

open Discard in
/-- **The discard count of the incidence lemma (§2).** For a Sidon set `S`, independent in
`G`, outsiders `B ⊆ U \ S` and an inverse-closed list `Λ` of isometries such that unlisted
isometries send fewer than `H` points of `B` into `S` and no point of `B` is sent into `S`
by two listed isometries, there are a set `P` of incidences and maps `g_x` with: the
discarded incidences are few; the lengths of `P` are not differences of `S`; and a second
incidence of the same length as `(x, a) ∈ P` is `(g_x a, g_x x)`. -/
theorem discard {U S B : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S)
    {H : ℝ} {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ)
    (hlight : ∀ g ∉ Λ, ((hits S B g).card : ℝ) < H)
    (huniq : ∀ x ∈ B, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g') :
    ∃ (P : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), P ⊆ B ×ˢ S ∧
      (((B ×ˢ S) \ P).card : ℝ) ≤ (13 / 2 + 2 * H) * (adjacentPairs G U).card +
          48 * (edgeFreeQuadruples G U).card + S.card * √(2 * B.card) +
          B.card * √(S.card + B.card) + 2 * B.card ∧
      (∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
      ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
        ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
          (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1 := by
  classical
  have hBU : B ⊆ U := fun x hx => (mem_sdiff.mp (hB hx)).1
  have hBS : ∀ x ∈ B, x ∉ S := fun x hx => (mem_sdiff.mp (hB hx)).2
  obtain ⟨g₀, hg₀⟩ := Infinite.exists_notMem_finset Λ
  have hH : 0 < H := lt_of_le_of_lt (Nat.cast_nonneg _) (hlight g₀ hg₀)
  have hn : ((⌊H⌋₊ : ℕ) : ℝ) ≤ H := Nat.floor_le hH.le
  have hlight' : ∀ g ∉ Λ, (hits S B g).card ≤ ⌊H⌋₊ :=
    fun g hg => Nat.le_floor (hlight g hg).le
  -- the listed isometry at `x`, if there is one
  let gx : ℕ → Bool × ℤ := fun x =>
    if h : ∃ g ∈ Λ, x ∈ hits S B g then h.choose else (false, 0)
  have hgx : ∀ x ∈ B, ∀ g ∈ Λ, x ∈ hits S B g → gx x = g := by
    intro x hx g hg hxg
    have h : ∃ g ∈ Λ, x ∈ hits S B g := ⟨g, hg, hxg⟩
    simp only [gx, dif_pos h]
    exact huniq x hx _ h.choose_spec.1 g hg h.choose_spec.2 hxg
  refine ⟨(B ×ˢ S).filter (Good G S B gx), gx, filter_subset _ _, ?_, ?_, ?_⟩
  · exact (Nat.cast_le.mpr (card_le_card (sdiff_subset_charged hSU hind hBU hBS hgx))).trans
      (card_charged_le hSU hsid hB hinv hlight' hn)
  · intro p hp
    exact (mem_filter.mp hp).2.1.2
  · intro p hp p' hp' hne hd
    exact (mem_filter.mp hp).2.2 p' (mem_filter.mp hp').1 hne.symm (mem_filter.mp hp').2.1 hd

end ErdosSwarm.Erdos530Gap103
