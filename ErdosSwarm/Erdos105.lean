import FormalConjectures.ErdosProblems.«105»

/-!
# Erdős Problem 105, `variants.hickerson`: the claim fails with `|B| = |A| − 2`

FC asks whether disjoint `A, B ⊆ ℝ²` with `|A| = |B| + 3`, `A` not collinear, always have a
line through two points of `A` that misses `B`. Hickerson showed this fails for
`|A| = |B| + 2`. Here is an explicit integer witness, found by a computer search (three
points of `B` at infinity, then a projective map to make every point finite):

* `A = {(0,0), (30,30), (60,60), (12,84), (15,105), (0,180)}`,
* `B = {(20,20), (20,80), (20,140), (0,120)}`.

Every line through two points of `A` contains a point of `B` (`A2_cover`, one `decide`),
`A ∩ B = ∅`, and `(0,0), (30,30), (12,84)` are not collinear.

* `cross p q b = (q − p) × (b − p)` over `ℤ`.
* `mem_line_of_cross`: if `p ≠ q` and `cross p q b = 0`, then `pt b ∈ line[ℝ, pt p, pt q]`.
* `cross_eq_zero_of_mem_line`: the converse direction, used for non-collinearity.
* `not_forall_of_config`: any integer configuration with `|A| = |B| + k`, a non-collinear
  triple and the covering property refutes the FC statement with `+ k`.
* `hickerson`: the FC statement, taken by `type_of%`.
-/

namespace ErdosSwarm.Erdos105

/-- An integer point, as a point of `ℝ²`. -/
noncomputable def pt (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

theorem pt_injective : Function.Injective pt := by
  intro p q h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp [pt] at h0 h1
  exact Prod.ext h0 h1

/-- The cross product `(q − p) × (b − p)`; it vanishes iff `p, q, b` are collinear. -/
def cross (p q b : ℤ × ℤ) : ℤ := (q.1 - p.1) * (b.2 - p.2) - (q.2 - p.2) * (b.1 - p.1)

theorem mem_line_of_cross {p q b : ℤ × ℤ} (hpq : p ≠ q) (h : cross p q b = 0) :
    pt b ∈ line[ℝ, pt p, pt q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have h' : ((q.1 : ℝ) - p.1) * (b.2 - p.2) = (q.2 - p.2) * (b.1 - p.1) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    simp [cross] at this
    linarith
  by_cases h1 : (q.1 : ℝ) - p.1 = 0
  · have h2 : (q.2 : ℝ) - p.2 ≠ 0 := by
      intro h2
      apply hpq
      have e1 : q.1 = p.1 := by exact_mod_cast (sub_eq_zero.mp h1)
      have e2 : q.2 = p.2 := by exact_mod_cast (sub_eq_zero.mp h2)
      exact Prod.ext e1.symm e2.symm
    refine ⟨(b.2 - p.2) / (q.2 - p.2), ?_⟩
    ext i
    fin_cases i
    · simp [pt, AffineMap.lineMap_apply]
      rw [h1] at h'
      have h3 : ((q.2 : ℝ) - p.2) * (b.1 - p.1) = 0 := by rw [← h']; ring
      have : (b.1 : ℝ) - p.1 = 0 := by
        rcases mul_eq_zero.mp h3 with h3 | h3
        · exact absurd h3 h2
        · exact h3
      have e : (q.1 : ℝ) = p.1 := by linarith
      rw [e]; linarith
    · simp [pt, AffineMap.lineMap_apply]
      field_simp
      ring
  · refine ⟨(b.1 - p.1) / (q.1 - p.1), ?_⟩
    ext i
    fin_cases i
    · simp [pt, AffineMap.lineMap_apply]
      field_simp
      ring
    · simp [pt, AffineMap.lineMap_apply]
      field_simp
      first | linear_combination h' | linear_combination (-1) * h'

theorem cross_eq_zero_of_mem_line {p q b : ℤ × ℤ} (h : pt b ∈ line[ℝ, pt p, pt q]) :
    cross p q b = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at h
  obtain ⟨t, ht⟩ := h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) ht
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) ht
  simp [pt, AffineMap.lineMap_apply] at h0 h1
  have : ((cross p q b : ℤ) : ℝ) = 0 := by
    simp [cross]
    rw [← h0, ← h1]
    ring
  exact_mod_cast this

/-- A configuration of integer points refutes the statement with `A.card = B.card + k`. -/
theorem not_forall_of_config (k : ℕ) (A0 B0 : Finset (ℤ × ℤ)) (hdisj : Disjoint A0 B0)
    (hcard : A0.card = B0.card + k) (a b c : ℤ × ℤ) (ha : a ∈ A0) (hb : b ∈ A0) (hc : c ∈ A0)
    (hab : a ≠ b) (habc : cross a b c ≠ 0)
    (hcov : ∀ p ∈ A0, ∀ q ∈ A0, p ≠ q → ∃ r ∈ B0, cross p q r = 0) :
    ¬ ∀ A B : Finset (EuclideanSpace ℝ (Fin 2)), Disjoint A B → A.card = B.card + k →
      ¬ Collinear ℝ (A : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ ∀ b ∈ B, b ∉ line[ℝ, p, q] := by
  intro h
  let e : ℤ × ℤ ↪ EuclideanSpace ℝ (Fin 2) := ⟨pt, pt_injective⟩
  obtain ⟨p, hp, q, hq, hpq, hB⟩ := h (A0.map e) (B0.map e)
    ((Finset.disjoint_map e).mpr hdisj) (by simp [hcard])
    (by
      intro hcol
      apply habc
      apply cross_eq_zero_of_mem_line
      exact hcol.mem_affineSpan_of_mem_of_ne
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem e ha))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hb))
        (Finset.mem_coe.mpr (Finset.mem_map_of_mem e hc))
        (fun h' => hab (pt_injective h')))
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_map.mp hq
  have hpq0 : p0 ≠ q0 := fun h' => hpq (by rw [h'])
  obtain ⟨r, hr, hcr⟩ := hcov p0 hp0 q0 hq0 hpq0
  exact hB (e r) (Finset.mem_map_of_mem e hr) (mem_line_of_cross hpq0 hcr)

/-- Six points of `A` and four of `B` (a projective image of a configuration with three
points of `B` at infinity, found by computer search). -/
def A2 : Finset (ℤ × ℤ) := {(30, 30), (60, 60), (0, 0), (12, 84), (15, 105), (0, 180)}
def B2 : Finset (ℤ × ℤ) := {(20, 80), (20, 20), (20, 140), (0, 120)}

theorem A2_cover : ∀ p ∈ A2, ∀ q ∈ A2, p ≠ q → ∃ r ∈ B2, cross p q r = 0 := by
  decide +kernel

theorem hickerson : type_of% @_root_.Erdos105.erdos_105.variants.hickerson :=
  not_forall_of_config 2 A2 B2 (by decide +kernel) (by decide +kernel) (0, 0) (30, 30) (12, 84)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) A2_cover

end ErdosSwarm.Erdos105
