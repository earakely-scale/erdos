import ErdosSwarm.Erdos588Monotone
import FormalConjectures.ErdosProblems.«669»

/-!
# A quadratic lower bound for the unrestricted line counts in Erdős #669

Take `k = d + 1` horizontal rows of width `d * m`. A point on the first row
and a point on the last row determine an integer point on every intermediate
row whenever their columns agree modulo `d`. Each residue has `m` choices
at either end, giving `d * m²` distinct lines with exactly `k` grid points.
The horizontal rows themselves can contain more than `k` points.
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos669

private noncomputable def rowPoint (row col : ℝ) : ℝ² := !₂[col, row]

/-- The integer grid with `h` horizontal rows of `w` points each. -/
def parallelRows (h w : ℕ) : Set ℝ² :=
  Set.range fun ij : Fin h × Fin w ↦ rowPoint ij.1 ij.2

theorem ncard_parallelRows (h w : ℕ) : (parallelRows h w).ncard = h * w := by
  unfold parallelRows
  rw [Set.ncard_range_of_injective]
  · simp [Nat.card_eq_fintype_card]
  · rintro ⟨i, j⟩ ⟨i', j'⟩ he
    apply Prod.ext
    · apply Fin.ext
      have hrow : (i : ℝ) = i' := congrArg (fun p : ℝ² ↦ p 1) he
      exact_mod_cast hrow
    · apply Fin.ext
      have hcol : (j : ℝ) = j' := congrArg (fun p : ℝ² ↦ p 0) he
      exact_mod_cast hcol

/-- The column increases by `s` when the row increases by one. -/
private noncomputable def graphLine (c s : ℝ) : AffineSubspace ℝ ℝ² :=
  line[ℝ, rowPoint 0 c, rowPoint 1 (c + s)]

private theorem point_mem_graphLine (i x c s : ℝ) :
    rowPoint i x ∈ graphLine c s ↔ x = c + i * s := by
  rw [graphLine, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have hrow : t = i := by
      simpa [rowPoint, AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 1) ht
    subst t
    simpa [rowPoint, AffineMap.lineMap_apply, add_comm] using
      (congrArg (fun p : ℝ² ↦ p 0) ht).symm
  · rintro rfl
    refine ⟨i, ?_⟩
    ext j
    fin_cases j <;> simp [rowPoint, AffineMap.lineMap_apply, add_comm]

private def column (d r a b i : ℕ) : ℕ := r + (d - i) * a + i * b

private theorem column_lt_width {d r a b i m : ℕ} (hr : r < d) (ha : a < m) (hb : b < m)
    (hi : i ≤ d) : column d r a b i < d * m := by
  calc
    column d r a b i ≤ r + (d - i) * max a b + i * max a b := by
      dsimp [column]
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = r + d * max a b := by rw [Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel hi]
    _ < d + d * max a b := Nat.add_lt_add_right hr _
    _ = d * (max a b + 1) := by ring
    _ ≤ d * m := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (max_lt ha hb))

private noncomputable def gridLine (d r a b : ℕ) : AffineSubspace ℝ ℝ² :=
  graphLine (r + d * a : ℕ) ((b : ℝ) - a)

private theorem point_mem_gridLine {d i : ℕ} (hi : i ≤ d) (r a b : ℕ) (x : ℝ) :
    rowPoint i x ∈ gridLine d r a b ↔ x = (column d r a b i : ℝ) := by
  rw [gridLine, point_mem_graphLine]
  unfold column
  push_cast [Nat.cast_sub hi]
  ring_nf

private theorem gridLine_mem {d r a b m : ℕ} (hd : 0 < d) (hr : r < d) (ha : a < m)
    (hb : b < m) :
    gridLine d r a b ∈ linesWithPointsFor (d + 1) (parallelRows (d + 1) (d * m)) := by
  let p (i : Fin (d + 1)) := rowPoint i (column d r a b i)
  have hinj : Function.Injective p := by
    intro i j he
    apply Fin.ext
    have hrow : (i : ℝ) = j := congrArg (fun z : ℝ² ↦ z 1) he
    exact_mod_cast hrow
  have onLine (i : Fin (d + 1)) : p i ∈ gridLine d r a b :=
    (point_mem_gridLine (Nat.le_of_lt_succ i.isLt) r a b _).2 rfl
  have inGrid (i : Fin (d + 1)) : p i ∈ parallelRows (d + 1) (d * m) :=
    ⟨(i, ⟨_, column_lt_width hr ha hb (Nat.le_of_lt_succ i.isLt)⟩), rfl⟩
  have hinter : (gridLine d r a b : Set ℝ²) ∩ parallelRows (d + 1) (d * m) = Set.range p := by
    ext z
    constructor
    · rintro ⟨hL, ⟨⟨i, j⟩, rfl⟩⟩
      have he := (point_mem_gridLine (Nat.le_of_lt_succ i.isLt) r a b (j : ℝ)).1 hL
      exact ⟨i, congrArg (rowPoint (i : ℝ)) he.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨onLine i, inGrid i⟩
  let first : Fin (d + 1) := ⟨0, by omega⟩
  let last : Fin (d + 1) := ⟨d, by omega⟩
  have hne : p first ≠ p last := hinj.ne fun he ↦ by
    have h : 0 = d := congrArg Fin.val he
    omega
  refine ⟨⟨_, inGrid first, _, inGrid last, hne, ?_⟩, ?_⟩
  · exact affineSpan_pair_eq_of_mem_of_mem_of_ne (onLine first) (onLine last) hne
  · rw [hinter, Set.ncard_range_of_injective hinj, Nat.card_fin]

private theorem gridLine_injective (d m : ℕ) :
    Function.Injective (fun t : Fin d × Fin m × Fin m ↦ gridLine d t.1 t.2.1 t.2.2) := by
  rintro ⟨r, a, b⟩ ⟨r', a', b'⟩ he
  change gridLine d r a b = gridLine d r' a' b' at he
  have eqColumn (i : ℕ) (hi : i ≤ d) :
      column d r a b i = column d r' a' b' i := by
    have hL := (point_mem_gridLine hi r a b (column d r a b i)).2 rfl
    rw [he] at hL
    exact_mod_cast (point_mem_gridLine hi r' a' b' _).1 hL
  have hfirst := eqColumn 0 (Nat.zero_le d)
  have hlast := eqColumn d le_rfl
  simp only [column, Nat.sub_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_self] at hfirst hlast
  have hr : r = r' := by
    apply Fin.ext
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt r'.isLt] using
      congrArg (· % d) hfirst
  subst r'
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) r.isLt
  exact Prod.ext rfl (Prod.ext
    (Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hfirst)))
    (Fin.ext (Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel hlast))))

/-- The `d + 1` rows of width `d * m` determine at least `d * m²` lines meeting every row. -/
theorem grid_le_ncard_linesWithPointsFor {d : ℕ} (hd : 0 < d) (m : ℕ) :
    d * m ^ 2 ≤ (linesWithPointsFor (d + 1) (parallelRows (d + 1) (d * m))).ncard := by
  let f (t : Fin d × Fin m × Fin m) := gridLine d t.1 t.2.1 t.2.2
  have hsub : Set.range f ⊆ linesWithPointsFor (d + 1) (parallelRows (d + 1) (d * m)) := by
    rintro _ ⟨⟨r, a, b⟩, rfl⟩
    exact gridLine_mem hd r.isLt a.isLt b.isLt
  calc
    d * m ^ 2 = (Set.range f).ncard := by
      rw [Set.ncard_range_of_injective (gridLine_injective d m)]
      simp [Nat.card_eq_fintype_card, sq]
    _ ≤ _ := Set.ncard_le_ncard hsub (Erdos588.finite_linesWithPointsFor _ (Set.finite_range _))

/-- The parallel rows give a quadratic lower bound for the unrestricted exactly-`k` count. -/
theorem grid_le_maxLinesExactly {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (k - 1) * m ^ 2 ≤ _root_.Erdos669.maxLinesExactly k (k * (k - 1) * m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [Nat.succ_sub_one]
  let S := parallelRows (d + 1) (d * m)
  have hS : S.Finite := Set.finite_range _
  refine (grid_le_ncard_linesWithPointsFor (by omega : 0 < d) m).trans
    (le_csSup (_root_.Erdos669.lineCountsExactly_bddAbove _ _) ⟨hS.toFinset, ?_, ?_⟩)
  · rw [← Set.ncard_eq_toFinset_card S hS, ncard_parallelRows, Nat.mul_assoc]
  · rw [Set.Finite.coe_toFinset]

/-- The same construction bounds the unrestricted count of lines with at least `k` points. -/
theorem grid_le_maxLinesAtLeast {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (k - 1) * m ^ 2 ≤ _root_.Erdos669.maxLinesAtLeast k (k * (k - 1) * m) :=
  (grid_le_maxLinesExactly hk m).trans (_root_.Erdos669.erdos_669.variants.exactly_le_atLeast _ _)

end ErdosSwarm.Erdos669
