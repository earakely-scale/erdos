import ErdosSwarm.Erdos530MobiusGrid

/-!
# Erdős #530: the detour constructions of MOBTERM_TAU9 §2

This formalises the graph constructions of `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §2 on the
Möbius grid `mob k` of `ErdosSwarm.Erdos530MobiusGrid`. They are used when a row is hit, so that Lemma F doesn't
apply to it directly.

**Lean-checked here:**

* `detour_outward`, for every odd `k`: if row `r` is hit in column `1` only, its mirror row `r'` is free, the sites
  `(r - 1, 0)`, `(r - 1, 1)`, `(r - 1, 2)` are free and two columns are free, then an odd-face `K₄` subdivision
  avoids the hits;
* `detour_five`: the two sets of three hits in `M(5,5)` left over by the outward detour also allow one.

**Not proved here:** Theorem (M) of MOBTERM_TAU9 is not yet formalised. Moving a hit to column `1`, the counting
that finds a free detour, and the induction are separate steps. This module changes no bound on Sidon subsets, so the
bounds known for Erdős #530 are the same as before.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

variable {k : ℕ}

/-- Row `r` from column `0` to column `y ≥ 2`, with `(r, 1)` replaced by the first three sites of the row `r₀`
above it. -/
theorem hasPath_detour {r₀ r z y : Fin k} (hr₀ : r₀.val + 1 = r.val) (hz : z.val = 0) (hy : 2 ≤ y.val) :
    HasPath (mob k) (r, z) (r, y) (y.val + 2) fun v =>
      (v.1.val = r₀.val ∧ v.2.val ≤ 2) ∨ (v.1.val = r.val ∧ v.2.val ≠ 1 ∧ v.2.val ≤ y.val) := by
  have hyk := y.isLt
  have h1 := (HasPath.nil (G := mob k) (a := (r, z)) (S := fun v => v = (r, z)) rfl).join (adj_col z hr₀).symm
    (hasPath_row r₀ (x := z) (y := ⟨2, by omega⟩) (by rw [Fin.le_def]; simp only; omega))
    (by rintro _ rfl; simp only; omega)
  have h2 := h1.join (adj_col ⟨2, by omega⟩ hr₀) (hasPath_row r (y := y) (by rw [Fin.le_def]; exact hy)) (by
    rintro v (rfl | hv) h
    · simp only at h; omega
    · simp only at hv h; omega)
  simp only at h2
  rw [show 0 + 1 + (2 - z.val) + 1 + (y.val - 2) = y.val + 2 by omega] at h2
  refine h2.mono ?_
  rintro v ((rfl | hv) | hv)
  · exact .inr ⟨rfl, by simp only; omega, by simp only; omega⟩
  · omega
  · omega

/-- **The outward detour of MOBTERM_TAU9 §2.** Row `r` may be hit in column `1`, its mirror row `r'` and the columns
`c < d` are free, and so are the first three sites of the row `r₀ = r - 1`. The cycle runs along rows `r` and `r'`,
avoiding `(r, 1)` through row `r₀`, and the two columns are the chords. -/
theorem detour_outward (hk : Odd k) (T : Finset (Fin k × Fin k)) (r₀ r r' c d : Fin k)
    (hr₀ : r₀.val + 1 = r.val) (hr : r < r') (hm : r.val + r'.val + 1 = k) (hcd : c < d)
    (h0 : ∀ x : Fin k, x.val ≤ 2 → (r₀, x) ∉ T) (h1 : ∀ x : Fin k, x.val ≠ 1 → (r, x) ∉ T)
    (h1' : ∀ x, (r', x) ∉ T) (h2 : ∀ y, (y, c) ∉ T ∧ (y, d) ∉ T) :
    HasOddK4 (mob k) T := by
  by_cases h11 : c.val = 1 ∨ d.val = 1
  · refine lemmaF_mirror hk T r r' c d hr hm hcd (fun x => ⟨?_, h1' x⟩) h2
    by_cases hx : x.val = 1
    · rcases h11 with h | h
      · obtain rfl : x = c := Fin.ext (hx.trans h.symm)
        exact (h2 r).1
      · obtain rfl : x = d := Fin.ext (hx.trans h.symm)
        exact (h2 r).2
    · exact h1 x hx
  have hfree : ∀ v : Fin k × Fin k, (v.1.val = r₀.val ∧ v.2.val ≤ 2) ∨ (v.1.val = r.val ∧ v.2.val ≠ 1) ∨
      v.1.val = r'.val ∨ v.2.val = c.val ∨ v.2.val = d.val → v ∉ T := by
    rintro ⟨y, x⟩ (⟨h, h'⟩ | ⟨h, h'⟩ | h | h | h)
    · obtain rfl : y = r₀ := Fin.ext h
      exact h0 x h'
    · obtain rfl : y = r := Fin.ext h
      exact h1 x h'
    · obtain rfl : y = r' := Fin.ext h
      exact h1' x
    · obtain rfl : x = c := Fin.ext h
      exact (h2 y).1
    · obtain rfl : x = d := Fin.ext h
      exact (h2 y).2
  have hdk := d.isLt
  have hr' := hr
  have hcd' := hcd
  rw [Fin.lt_def] at hr' hcd'
  by_cases hc : c.val = 0
  · refine hasOddK4_of_six (b0 := (r, c)) (b1 := (r, d)) (b2 := (r', c)) (b3 := (r', d)) ?_
      (hasPath_detour hr₀ hc (by omega)) (hasPath_col c hr.le) (hasPath_row_clos (by omega) hr.ne' d c).symm
      (hasPath_row_clos hm hr.ne d c) (hasPath_col d hr.le) (hasPath_row r' hcd.le) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · intro v hv
      exact hfree v (by omega)
    · intro v
      omega
    iterate 4
      · intro v hv
        rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
    · obtain ⟨m, rfl⟩ := hk
      simp only [Nat.odd_iff]
      omega
  · have h03 := (hasPath_row r' (x := d) (y := ⟨k - 1, by omega⟩) (by rw [Fin.le_def]; simp only; omega)).join
      (adj_clos (by omega) (q := (r, ⟨0, by omega⟩)) ⟨by simp only; omega, rfl, by simp only; omega⟩)
      (hasPath_detour (y := c) hr₀ rfl (by omega)) (by intro v; simp only; omega)
    simp only at h03
    refine hasOddK4_of_six (b0 := (r, c)) (b1 := (r, d)) (b2 := (r', c)) (b3 := (r', d)) ?_
      (hasPath_row r hcd.le) (hasPath_col c hr.le) h03.symm
      (hasPath_row_clos hm hr.ne d c) (hasPath_col d hr.le) (hasPath_row r' hcd.le) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · intro v hv
      exact hfree v (by omega)
    · intro v
      omega
    iterate 4
      · intro v hv
        rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
        simp only
        omega
    · obtain ⟨m, rfl⟩ := hk
      simp only [Nat.odd_iff]
      omega

/-- **The inward detour of MOBTERM_TAU9 §2 for `k = 5`.** In site numbers `5 r + c`, both subdivisions use the cycle
`5, 10, 11, 12, 7, 8, 9, 15, 16, 17, 18, 19`, with the chords in columns `2` and `4` for the first set and in columns
`0` and `3` for the second. -/
theorem detour_five :
    HasOddK4 (mob 5) {(0, 0), (1, 1), (2, 3)} ∧ HasOddK4 (mob 5) {(0, 2), (1, 1), (2, 4)} := by
  constructor
  · have h01 := (HasPath.nil (G := mob 5) (a := (2, 2)) (S := fun v => v = (2, 2)) rfl).join
      (adj_col 2 (x := 1) (y := 2) rfl).symm (hasPath_row 1 (x := 2) (y := 4) (by decide)) (by decide)
    have h30 := ((hasPath_row_clos (k := 5) (r := 3) (r' := 1) rfl (by decide) 4 0).join
      (adj_col 0 (x := 1) (y := 2) rfl) (hasPath_row 2 (x := 0) (y := 2) (by decide)) (by decide))
    exact hasOddK4_of_six (by decide) h01 (hasPath_col 2 (x := 2) (y := 3) (by decide)) h30.symm
      (hasPath_row_clos (k := 5) (r := 1) (r' := 3) rfl (by decide) 4 2)
      (hasPath_col 4 (x := 1) (y := 3) (by decide)) (hasPath_row 3 (x := 2) (y := 4) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h01 := (hasPath_row (k := 5) 2 (x := 0) (y := 2) (by decide)).join
      (adj_col 2 (x := 1) (y := 2) rfl).symm (hasPath_row 1 (x := 2) (y := 3) (by decide)) (by decide)
    have h30 := (hasPath_row_clos (k := 5) (r := 3) (r' := 1) rfl (by decide) 3 0).join
      (adj_col 0 (x := 1) (y := 2) rfl) (HasPath.nil (S := fun v => v = (2, 0)) rfl) (by decide)
    exact hasOddK4_of_six (by decide) h01 (hasPath_col 0 (x := 2) (y := 3) (by decide)) h30.symm
      (hasPath_row_clos (k := 5) (r := 1) (r' := 3) rfl (by decide) 3 0)
      (hasPath_col 3 (x := 1) (y := 3) (by decide)) (hasPath_row 3 (x := 0) (y := 3) (by decide))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Example for `k = 7`: the hit `(1, 1)` is avoided through row `0`, with the chords in columns `0` and `2`. -/
example : HasOddK4 (mob 7) {(0, 4), (1, 1), (2, 1), (3, 3), (3, 6)} :=
  detour_outward (by decide) _ 0 1 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end ErdosSwarm.Erdos530MobiusGrid
