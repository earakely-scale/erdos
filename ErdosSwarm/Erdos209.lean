import FormalConjectures.ErdosProblems.«209»

/-!
# Erdős Problem 209: an arrangement of lines without a Gallai triangle

Formal Conjectures states `erdos_209`: it is not true that for every `d ≥ 4`, every family of `d`
pairwise non-parallel lines of the plane with no point on four of them has a Gallai triangle
(three of the lines meeting pairwise in three points, each on exactly two lines of the family).
FC credits Füredi–Palásti (`9 ∤ d`) and Escudero (all `d ≥ 4`).

FC's statement is the negation of a `∀ d`, so one family suffices, and `d = 4` already gives a
degenerate one. This proves FC's `erdos_209`; it does not give a family for every `d ≥ 4`
(Escudero's theorem). The family: the three lines
`a, b, c` through the origin with directions `(1, 0)`, `(0, 1)`, `(1, 1)`, and the line `d` through
`(1, 2)` and `(2, 0)`. No two of these lines are parallel, and no point lies on all four. Any three
distinct lines of the family include two of `a, b, c`, and those two meet only at the origin,
which lies on three lines of the family. So no three of them form a Gallai triangle.

Membership in a line `line[ℝ, p, q]` is turned into a vanishing cross product (`mem_cross`), and
parallel lines have proportional directions (`not_parallel`).
-/

namespace ErdosSwarm.Erdos209

open _root_.Erdos209 EuclideanGeometry Affine

noncomputable section

open scoped Classical

/-- Three collinear points of the plane have zero cross product. -/
lemma collinear_cross {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- A point on `line[ℝ, p, q]` has zero cross product with `p` and `q`. -/
lemma mem_cross {x p q : ℝ²} (h : x ∈ line[ℝ, p, q]) :
    (p 0 - x 0) * (q 1 - x 1) - (q 0 - x 0) * (p 1 - x 1) = 0 :=
  collinear_cross (collinear_insert_of_mem_affineSpan_pair h)

/-- Lines with non-proportional directions are not parallel. -/
lemma not_parallel {p q r s : ℝ²}
    (h : (p 0 - q 0) * (r 1 - s 1) - (r 0 - s 0) * (p 1 - q 1) ≠ 0) :
    ¬ line[ℝ, p, q] ∥ line[ℝ, r, s] := by
  intro hpar
  have hd := hpar.direction_eq
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair] at hd
  have hm : r -ᵥ s ∈ ℝ ∙ (p -ᵥ q) := hd ▸ Submodule.mem_span_singleton_self _
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hm
  have h0 := congrArg (· 0) ht
  have h1 := congrArg (· 1) ht
  simp only [PiLp.smul_apply, vsub_eq_sub, PiLp.sub_apply, smul_eq_mul] at h0 h1
  apply h
  rw [← h0, ← h1]
  ring

/-- A line through two distinct points is a line in FC's sense. -/
lemma isLine_pair {p q : ℝ²} (h : p ≠ q) : IsLine line[ℝ, p, q] := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.2 h)

/-- The origin. -/
def O : ℝ² := !₂[0, 0]

/-- The line `y = 0`. -/
def la : AffineSubspace ℝ ℝ² := line[ℝ, O, !₂[1, 0]]

/-- The line `x = 0`. -/
def lb : AffineSubspace ℝ ℝ² := line[ℝ, O, !₂[0, 1]]

/-- The line `y = x`. -/
def lc : AffineSubspace ℝ ℝ² := line[ℝ, O, !₂[1, 1]]

/-- The line `2x + y = 4`, which misses the origin. -/
def ld : AffineSubspace ℝ ℝ² := line[ℝ, !₂[1, 2], !₂[2, 0]]

/-- The family of four lines. -/
def L4 : Finset (AffineSubspace ℝ ℝ²) := {la, lb, lc, ld}

lemma O_ne_a : O ≠ !₂[1, 0] := fun h => by simpa [O] using congrArg (· 0) h
lemma O_ne_b : O ≠ !₂[0, 1] := fun h => by simpa [O] using congrArg (· 1) h
lemma O_ne_c : O ≠ !₂[1, 1] := fun h => by simpa [O] using congrArg (· 0) h
lemma d_ne : !₂[(1 : ℝ), 2] ≠ !₂[2, 0] := fun h => by simpa using congrArg (· 0) h

lemma ab : ¬ la ∥ lb := not_parallel (by simp [O])
lemma ac : ¬ la ∥ lc := not_parallel (by simp [O])
lemma ad : ¬ la ∥ ld := not_parallel (by norm_num [O])
lemma bc : ¬ lb ∥ lc := not_parallel (by simp [O])
lemma bd : ¬ lb ∥ ld := not_parallel (by norm_num [O])
lemma cd : ¬ lc ∥ ld := not_parallel (by norm_num [O])

lemma ne_of_not_par {L M : AffineSubspace ℝ ℝ²} (h : ¬ L ∥ M) : L ≠ M :=
  fun e => h (e ▸ AffineSubspace.Parallel.refl L)

lemma L4_card : L4.card = 4 := by
  have h1 := ne_of_not_par ab; have h2 := ne_of_not_par ac; have h3 := ne_of_not_par ad
  have h4 := ne_of_not_par bc; have h5 := ne_of_not_par bd; have h6 := ne_of_not_par cd
  rw [L4, Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6]

lemma O_mem_a : O ∈ la := left_mem_affineSpan_pair ℝ _ _
lemma O_mem_b : O ∈ lb := left_mem_affineSpan_pair ℝ _ _
lemma O_mem_c : O ∈ lc := left_mem_affineSpan_pair ℝ _ _

lemma O_not_mem_d : O ∉ ld := fun h => by
  have := mem_cross h
  norm_num [O] at this

/-- A point on two of `la, lb, lc` is the origin. -/
lemma eq_O_ab {x : ℝ²} (ha : x ∈ la) (hb : x ∈ lb) : x = O := by
  have e1 := mem_cross ha
  have e2 := mem_cross hb
  simp [O] at e1 e2
  ext i; fin_cases i <;> simp [O] <;> linarith

lemma eq_O_ac {x : ℝ²} (ha : x ∈ la) (hc : x ∈ lc) : x = O := by
  have e1 := mem_cross ha
  have e2 := mem_cross hc
  simp [O] at e1 e2
  ext i; fin_cases i <;> simp [O] <;> linarith

lemma eq_O_bc {x : ℝ²} (hb : x ∈ lb) (hc : x ∈ lc) : x = O := by
  have e1 := mem_cross hb
  have e2 := mem_cross hc
  simp [O] at e1 e2
  ext i; fin_cases i <;> simp [O] <;> linarith

lemma mult_O : pointMultiplicity L4 O = 3 := by
  have h : {L ∈ (L4 : Set (AffineSubspace ℝ ℝ²)) | O ∈ L} = ({la, lb, lc} : Finset _) := by
    ext L
    simp only [L4, Finset.coe_insert, Finset.coe_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h | h | h, hO⟩ <;> subst h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact absurd hO O_not_mem_d
    · rintro (h | h | h) <;> subst h
      · exact ⟨Or.inl rfl, O_mem_a⟩
      · exact ⟨Or.inr (Or.inl rfl), O_mem_b⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), O_mem_c⟩
  rw [pointMultiplicity, h, Set.ncard_coe_finset,
    Finset.card_insert_of_notMem (by simp [ne_of_not_par ab, ne_of_not_par ac]),
    Finset.card_pair (ne_of_not_par bc)]

lemma mult_le (p : ℝ²) : pointMultiplicity L4 p ≤ 3 := by
  have hsub : {L ∈ (L4 : Set (AffineSubspace ℝ ℝ²)) | p ∈ L} ⊆ (L4 : Set _) := fun L h => h.1
  have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, L4_card] at hle
  by_contra hgt
  have heq : {L ∈ (L4 : Set (AffineSubspace ℝ ℝ²)) | p ∈ L} = (L4 : Set _) :=
    Set.eq_of_subset_of_ncard_le hsub
      (by rw [Set.ncard_coe_finset, L4_card]; unfold pointMultiplicity at hgt; omega)
      (Finset.finite_toSet _)
  have mem : ∀ L ∈ L4, p ∈ L := fun L hL => by
    have : L ∈ {L ∈ (L4 : Set (AffineSubspace ℝ ℝ²)) | p ∈ L} := by
      rw [heq]; exact hL
    exact this.2
  have hp := eq_O_ab (mem la (by simp [L4])) (mem lb (by simp [L4]))
  exact O_not_mem_d (hp ▸ mem ld (by simp [L4]))

/-- Two distinct lines among `la, lb, lc` meet only at the origin, which is on three lines. -/
lemma key {L M : AffineSubspace ℝ ℝ²} (hL : L = la ∨ L = lb ∨ L = lc)
    (hM : M = la ∨ M = lb ∨ M = lc) (hLM : L ≠ M) {x : ℝ²} (hxL : x ∈ L) (hxM : x ∈ M)
    (h2 : pointMultiplicity L4 x = 2) : False := by
  have hx : x = O := by
    rcases hL with rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hLM
      | exact eq_O_ab hxL hxM | exact eq_O_ab hxM hxL
      | exact eq_O_ac hxL hxM | exact eq_O_ac hxM hxL
      | exact eq_O_bc hxL hxM | exact eq_O_bc hxM hxL
  rw [hx, mult_O] at h2
  omega

lemma no_gallai : ¬ HasGallaiTriangle L4 := by
  rintro ⟨L₁, h₁, L₂, h₂, L₃, h₃, n12, n23, n13, p₁, p₂, p₃, -, -, -, a1, a2, b2, b3, c3, c1,
    m1, m2, m3⟩
  simp only [L4, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂ h₃
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl n12 | exact absurd rfl n23 | exact absurd rfl n13
    | exact key (by simp) (by simp) n12 a1 a2 m1
    | exact key (by simp) (by simp) n23 b2 b3 m2
    | exact key (by simp) (by simp) (Ne.symm n13) c3 c1 m3

/-- **Erdős #209** as FC states it: FC's `erdos_209`, with `d = 4`. -/
theorem erdos_209 :
    ¬ ∀ d : ℕ, 4 ≤ d → ∀ A : Finset (AffineSubspace ℝ ℝ²), A.card = d →
      (∀ L ∈ A, IsLine L) →
      ((A : Set (AffineSubspace ℝ ℝ²)).Pairwise fun L₁ L₂ => ¬ L₁ ∥ L₂) →
      (∀ p : ℝ², pointMultiplicity A p ≤ 3) →
      HasGallaiTriangle A := by
  intro h
  refine no_gallai (h 4 le_rfl L4 L4_card ?_ ?_ mult_le)
  · intro L hL
    simp only [L4, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact isLine_pair O_ne_a
    · exact isLine_pair O_ne_b
    · exact isLine_pair O_ne_c
    · exact isLine_pair d_ne
  · intro L hL M hM hLM
    simp only [L4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hL hM
    have sab := ab; have sac := ac; have sad := ad; have sbc := bc; have sbd := bd
    have scd := cd
    rcases hL with rfl | rfl | rfl | rfl <;> rcases hM with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hLM
      | assumption
      | exact fun h => sab h.symm | exact fun h => sac h.symm | exact fun h => sad h.symm
      | exact fun h => sbc h.symm | exact fun h => sbd h.symm | exact fun h => scd h.symm

end

end ErdosSwarm.Erdos209
