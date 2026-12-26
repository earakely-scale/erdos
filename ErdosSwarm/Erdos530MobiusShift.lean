import ErdosSwarm.Erdos530MobiusGrid
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Erdős #530 BOUND P9cm: the strip shift on `M(k,k)`, the Lemma F reduction, and (M) at `k = 3`

Paper: `experiments/erdos530/upper-terminal-hperfect/`, `MOBTERM_TAU7.md` §1 (Lemma 1) and
`MOBTERM_TAU6.md` §2. The grid `mob k`, `HasOddK4` and Lemma F come from `Erdos530MobiusGrid`.

**Lean-checked here:**

* `shift_adj`, `shift_bijective`: the strip shift, one column forward with the rows reversed at the
  seam, is an automorphism of `mob k` (for `k ≥ 3`; `k` need not be odd).
* `HasOddK4.map`, `hasOddK4_map_iff`: `HasOddK4` transfers along a graph isomorphism, with `T`
  mapped to its image.
* `reduction`: for odd `k ≥ 3` and `|T| ≤ k - 2`, a mirror pair of rows free of `T`, or two
  cyclically adjacent columns free of `T`, gives `HasOddK4 (mob k) T`.
* `M_three`: every `T` with at most one site has `HasOddK4 (mob 3) T`, which is (M) at `k = 3`.

**Proof of the reduction.** A free mirror pair is Lemma F (i): `|T| ≤ k - 2` leaves two free
columns. Two free adjacent columns are shifted until they are the last and the first one, where
Lemma F (ii) applies: `|T| ≤ k - 2` leaves two free rows.

**Not Lean-checked:** (M) for `k ≥ 5` is not yet formalised; there some sets `T` meet every mirror
pair of rows and every pair of adjacent columns. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

variable {k : ℕ}

/-- The strip shift: one column forward, with the rows reversed at the seam. -/
def shift (k : ℕ) (p : Fin k × Fin k) : Fin k × Fin k :=
  if h : p.2.val + 1 < k then (p.1, ⟨p.2.val + 1, h⟩)
  else (p.1.rev, ⟨0, by have := p.2.isLt; omega⟩)

/-- The coordinates of the shift, away from the seam and at it. -/
theorem shift_spec (p : Fin k × Fin k) :
    (p.2.val + 1 < k ∧ (shift k p).1.val = p.1.val ∧ (shift k p).2.val = p.2.val + 1) ∨
      (p.2.val + 1 = k ∧ (shift k p).1.val + p.1.val + 1 = k ∧ (shift k p).2.val = 0) := by
  have h1 := p.1.isLt
  have h2 := p.2.isLt
  unfold shift
  split_ifs with h
  · exact .inl ⟨h, rfl, rfl⟩
  · exact .inr ⟨by omega, by simp only [Fin.val_rev]; omega, rfl⟩

/-- Sites with equal coordinates are equal. -/
theorem site_ext {p q : Fin k × Fin k} (h1 : p.1.val = q.1.val) (h2 : p.2.val = q.2.val) : p = q :=
  Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The shift is injective. -/
theorem shift_injective : (shift k).Injective := by
  intro p q h
  have hp := shift_spec p
  have hq := shift_spec q
  rw [h] at hp
  exact site_ext (by omega) (by omega)

/-- The shift is a bijection of the sites. -/
theorem shift_bijective : (shift k).Bijective :=
  Finite.injective_iff_bijective.1 shift_injective

/-- Adjacency in `mob k` in terms of the coordinates. -/
theorem mob_adj_iff {p q : Fin k × Fin k} : (mob k).Adj p q ↔
    (p.1.val ≠ q.1.val ∨ p.2.val ≠ q.2.val) ∧
    ((p.1.val = q.1.val ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
     (p.2.val = q.2.val ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
     (p.1.val + q.1.val + 1 = k ∧
       ((p.2.val + 1 = k ∧ q.2.val = 0) ∨ (q.2.val + 1 = k ∧ p.2.val = 0)))) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [mob, SimpleGraph.fromRel_adj, clos, ne_eq, Prod.mk.injEq, Fin.ext_iff]
  omega

/-- The shift is an automorphism. -/
theorem shift_adj (hk3 : 3 ≤ k) (p q : Fin k × Fin k) :
    (mob k).Adj (shift k p) (shift k q) ↔ (mob k).Adj p q := by
  rw [mob_adj_iff, mob_adj_iff]
  have hp := shift_spec p
  have hq := shift_spec q
  have := p.1.isLt
  have := q.1.isLt
  have := p.2.isLt
  have := q.2.isLt
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> omega

/-- The shift as a graph automorphism. -/
noncomputable def shiftIso (hk3 : 3 ≤ k) : mob k ≃g mob k where
  toEquiv := .ofBijective _ shift_bijective
  map_rel_iff' := shift_adj hk3 _ _

/-- `HasOddK4` transfers along a graph isomorphism. -/
theorem HasOddK4.map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : Finset V} (h : HasOddK4 G T) : HasOddK4 H (T.map e.toEquiv.toEmbedding) := by
  obtain ⟨b, P, hb, h1, h2, h3⟩ := h
  refine ⟨e ∘ b, fun i j => (P i j).map e.toHom, e.injective.comp hb,
    fun i j hij => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (h1 i j hij).1.map e.injective
  · intro v hv hT
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨w, hw, hwu⟩ := Finset.mem_map.1 hT
    obtain rfl : w = u := e.injective hwu
    exact (h1 i j hij).2 _ hu hw
  · intro i j i' j' hij hij' hne v hv hv'
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv hv'
    obtain ⟨u, hu, rfl⟩ := hv
    obtain ⟨u', hu', huu⟩ := hv'
    obtain rfl : u' = u := e.injective huu
    obtain ⟨l, hl, hl'⟩ := h2 i j i' j' hij hij' hne _ hu hu'
    exact ⟨l, congrArg e hl, hl'⟩
  · intro i j l hij hjl
    simpa only [SimpleGraph.Walk.length_map] using h3 i j l hij hjl

/-- `HasOddK4` is invariant under a graph isomorphism. -/
theorem hasOddK4_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {T : Finset V} :
    HasOddK4 H (T.map e.toEquiv.toEmbedding) ↔ HasOddK4 G T := by
  refine ⟨fun h => ?_, .map e⟩
  have := h.map e.symm
  rw [Finset.map_map] at this
  convert this
  ext v
  simp

/-- A set of at most `k - 2` sites misses two values of any coordinate. -/
theorem exists_two_free (hk3 : 3 ≤ k) (T : Finset (Fin k × Fin k)) (hT : T.card ≤ k - 2)
    (f : Fin k × Fin k → Fin k) : ∃ c c' : Fin k, c < c' ∧ ∀ p ∈ T, f p ≠ c ∧ f p ≠ c' := by
  have h1 : (T.image f).card ≤ k - 2 := Finset.card_image_le.trans hT
  have h2 := Finset.card_compl (T.image f)
  rw [Fintype.card_fin] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (T.image f)ᶜ.card by omega)
  have key : ∀ a ∈ (T.image f)ᶜ, ∀ p ∈ T, f p ≠ a := fun a ha p hp h =>
    Finset.mem_compl.1 ha (Finset.mem_image.2 ⟨p, hp, h⟩)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, fun p hp => ⟨key a ha p hp, key b hb p hp⟩⟩
  · exact ⟨b, a, h, fun p hp => ⟨key b hb p hp, key a ha p hp⟩⟩

/-- Two free cyclically adjacent columns, by induction on the number of
shifts needed to reach the seam. -/
theorem reduction_columns (hk : Odd k) (hk3 : 3 ≤ k) (n : ℕ) :
    ∀ (T : Finset (Fin k × Fin k)), T.card ≤ k - 2 →
      ∀ c c' : Fin k, c.val + 1 + n = k → c'.val = (c.val + 1) % k →
        (∀ y, (y, c) ∉ T ∧ (y, c') ∉ T) → HasOddK4 (mob k) T := by
  induction n with
  | zero =>
    intro T hT c c' hc hc' h
    rw [show c.val + 1 = k by omega, Nat.mod_self] at hc'
    obtain ⟨r, r', hr, hf⟩ := exists_two_free hk3 T hT Prod.fst
    refine lemmaF_boundary hk T r r' hr
      (fun x => ⟨fun hx => (hf _ hx).1 rfl, fun hx => (hf _ hx).2 rfl⟩) ?_
    rintro y d (hd | hd)
    · obtain rfl : d = c' := Fin.ext (by omega)
      exact (h y).2
    · obtain rfl : d = c := Fin.ext (by omega)
      exact (h y).1
  | succ n ih =>
    intro T hT c c' hc hc' h
    rw [Nat.mod_eq_of_lt (by omega)] at hc'
    rw [← hasOddK4_map_iff (shiftIso hk3)]
    have hpos : 0 < k := by omega
    refine ih _ (by rwa [Finset.card_map]) c' ⟨(c'.val + 1) % k, Nat.mod_lt _ hpos⟩ (by omega) rfl
      fun y => ?_
    constructor
    · intro hy
      obtain ⟨p, hp, hpy⟩ := Finset.mem_map.1 hy
      have hpy : shift k p = (y, c') := hpy
      have hs := shift_spec p
      rw [hpy] at hs
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p2 = c := Fin.ext (by simp only at hs; omega)
      exact (h p1).1 hp
    · intro hy
      obtain ⟨p, hp, hpy⟩ := Finset.mem_map.1 hy
      have hpy : shift k p = (y, ⟨(c'.val + 1) % k, Nat.mod_lt _ hpos⟩) := hpy
      have hs := shift_spec p
      rw [hpy] at hs
      have hlt := c'.isLt
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p2 = c' := by
        apply Fin.ext
        rcases Nat.lt_or_ge (c'.val + 1) k with h' | h'
        · have hm := Nat.mod_eq_of_lt h'
          simp only at hs
          omega
        · have hm : (c'.val + 1) % k = 0 := by rw [show c'.val + 1 = k by omega, Nat.mod_self]
          simp only at hs
          omega
      exact (h p1).2 hp

/-- A free mirror pair of rows, or two free cyclically adjacent columns, gives an odd-face `K₄`
subdivision avoiding `T`. -/
theorem reduction (hk : Odd k) (hk3 : 3 ≤ k) (T : Finset (Fin k × Fin k)) (hT : T.card ≤ k - 2)
    (h : (∃ r r' : Fin k, r < r' ∧ r.val + r'.val + 1 = k ∧ ∀ x, (r, x) ∉ T ∧ (r', x) ∉ T) ∨
      ∃ c c' : Fin k, c'.val = (c.val + 1) % k ∧ ∀ y, (y, c) ∉ T ∧ (y, c') ∉ T) :
    HasOddK4 (mob k) T := by
  rcases h with ⟨r, r', hr, hm, h⟩ | ⟨c, c', hc, h⟩
  · obtain ⟨c, c', hc, hf⟩ := exists_two_free hk3 T hT Prod.snd
    exact lemmaF_mirror hk T r r' c c' hr hm hc h
      fun y => ⟨fun hy => (hf _ hy).1 rfl, fun hy => (hf _ hy).2 rfl⟩
  · have := c.isLt
    exact reduction_columns hk hk3 (k - 1 - c.val) T hT c c' (by omega) hc h

/-- Statement (M) at `k = 3`. -/
theorem M_three (T : Finset (Fin 3 × Fin 3)) (hT : T.card ≤ 1) : HasOddK4 (mob 3) T := by
  refine reduction (by decide) le_rfl T hT ?_
  obtain rfl | ⟨a, rfl⟩ : T = ∅ ∨ ∃ a, T = {a} := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h | h
    · exact .inl (Finset.card_eq_zero.1 h)
    · exact .inr (Finset.card_eq_one.1 h)
  · exact .inr ⟨0, 1, rfl, by simp⟩
  · right
    revert a
    decide

end ErdosSwarm.Erdos530MobiusGrid
