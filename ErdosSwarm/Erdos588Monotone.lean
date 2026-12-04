import ErdosSwarm.Erdos588Uniform

/-!
# Erdős #588: `f_k(n)` is monotone in the number of points

`Erdos588.numLinesWithPointsMax k n` is the largest number of lines with exactly `k` points among
`n`-point sets `S ⊆ ℝ²` with no `k + 1` collinear points. We show it is monotone in `n`.

Padding: a finite set `S` and the finitely many lines through two of its points do not cover the
plane, so there is a point `p ∉ S` on none of them (`exists_notMem_forall_notMem_line`; this
includes `S = ∅` and `S` a single point, where there are no such lines). Adding `p`

* creates no `m` collinear points for `m ≥ 3` (`nonCollinearFor_insert`): a line through `p` and
  two points of `S` is a line spanned by `S`;
* keeps every line counted before, with the same points on it (`linesWithPointsFor_subset_insert`,
  valid for every `k`).

Hence `f_k(n) ≤ f_k(n + 1)` for `k ≥ 2` (`numLinesWithPointsMax_le_succ`; for `k = 2` the condition
"no three collinear" is the case `m = 3` of the first bullet), and `numLinesWithPointsMax_monotone`
follows. For `k ≤ 1` the function is identically `0` (`numLinesWithPointsMax_eq_zero_of_lt_two`: a
counted line passes through two points of `S`), so monotonicity holds for every `k`
(`monotone_numLinesWithPointsMax`).
-/

open EuclideanGeometry

namespace ErdosSwarm.Erdos588

/-- The lines counted by `linesWithPointsFor k S` are spanned by pairs of points of `S`, so there
are finitely many when `S` is finite. -/
theorem finite_linesWithPointsFor (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  refine (hS.image2 (fun p q ↦ affineSpan ℝ {p, q}) hS).subset ?_
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨p, hp, q, hq, rfl⟩

/-- **A point in general position.** A finite set `S ⊆ ℝ²` and the lines through pairs of its
points do not cover the plane: some `p ∉ S` lies on no `line[ℝ, a, b]` with `a, b ∈ S`.

Explicitly: take an abscissa `t` different from that of every point of `S`; each line
`line[ℝ, a, b]` has at most one point with abscissa `t`, and we take an ordinate `y` avoiding these
finitely many values. -/
theorem exists_notMem_forall_notMem_line {S : Set ℝ²} (hS : S.Finite) :
    ∃ p : ℝ², p ∉ S ∧ ∀ a ∈ S, ∀ b ∈ S, p ∉ line[ℝ, a, b] := by
  obtain ⟨t, ht⟩ := (hS.image (fun a : ℝ² ↦ a 0)).infinite_compl.nonempty
  obtain ⟨y, hy⟩ := ((hS.prod hS).image (fun ab : ℝ² × ℝ² ↦
    (t - ab.1 0) / (ab.2 0 - ab.1 0) * (ab.2 1 - ab.1 1) + ab.1 1)).infinite_compl.nonempty
  have ht' : ∀ a ∈ S, a 0 ≠ t := fun a ha h ↦ ht ⟨a, ha, h⟩
  refine ⟨!₂[t, y], fun h ↦ ht' _ h rfl, fun a ha b hb hmem ↦ hy ⟨(a, b), ⟨ha, hb⟩, ?_⟩⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  obtain ⟨r, hr⟩ := hmem
  have h0 : r * (b 0 - a 0) + a 0 = t := by
    simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 0) hr
  have h1 : r * (b 1 - a 1) + a 1 = y := by
    simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 1) hr
  have hne : b 0 - a 0 ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_add] at h0
    exact ht' a ha h0
  have hr' : (t - a 0) / (b 0 - a 0) = r := by
    rw [div_eq_iff hne]
    linarith
  simp only [hr']
  exact h1

/-- Adding a point that lies on no line through two points of `S` creates no `m` collinear points,
for `m ≥ 3`. -/
theorem nonCollinearFor_insert {m : ℕ} (hm : 3 ≤ m) {S : Set ℝ²} {p : ℝ²}
    (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∉ line[ℝ, a, b]) (hS : NonCollinearFor m S) :
    NonCollinearFor m (insert p S) := by
  intro A hA hfin hcard hcol
  by_cases hpA : p ∈ A
  · have h2 : 1 < (A \ {p}).ncard := by
      have := Set.ncard_sdiff_singleton_add_one hpA hfin
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (hfin.sdiff)).1 h2
    have haS : a ∈ S := (hA ha.1).resolve_left ha.2
    have hbS : b ∈ S := (hA hb.1).resolve_left hb.2
    exact hp a haS b hbS hab (hcol.mem_affineSpan_of_mem_of_ne ha.1 hb.1 hpA hab)
  · exact hS A (fun x hx ↦ (hA hx).resolve_left fun h ↦ hpA (h ▸ hx)) hfin hcard hcol

/-- Adding a point that lies on no line through two points of `S` keeps every counted line: it is
still spanned by two points of the set and still contains exactly `k` of its points. -/
theorem linesWithPointsFor_subset_insert (k : ℕ) {S : Set ℝ²} {p : ℝ²}
    (hp : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∉ line[ℝ, a, b]) :
    linesWithPointsFor k S ⊆ linesWithPointsFor k (insert p S) := by
  rintro L ⟨⟨a, ha, b, hb, hab, rfl⟩, hk⟩
  refine ⟨⟨a, Set.mem_insert_of_mem _ ha, b, Set.mem_insert_of_mem _ hb, hab, rfl⟩, ?_⟩
  have hset : (line[ℝ, a, b] : Set ℝ²) ∩ insert p S = (line[ℝ, a, b] : Set ℝ²) ∩ S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hx, rfl | hx'⟩
      · exact absurd hx (hp a ha b hb hab)
      · exact ⟨hx, hx'⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨hx, Or.inr hx'⟩
  rw [hset]
  exact hk

/-- **Padding.** For `k ≥ 2`, every admissible finite `S` (no `k + 1` collinear points) extends by
one point to an admissible set with at least as many lines containing exactly `k` points. -/
theorem exists_insert_admissible {k : ℕ} (hk : 2 ≤ k) {S : Set ℝ²} (hS : S.Finite)
    (hnc : NonCollinearFor (k + 1) S) :
    ∃ p : ℝ², p ∉ S ∧ NonCollinearFor (k + 1) (insert p S) ∧
      linesWithPointsFor k S ⊆ linesWithPointsFor k (insert p S) := by
  obtain ⟨p, hpS, hp⟩ := exists_notMem_forall_notMem_line hS
  have hp' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → p ∉ line[ℝ, a, b] := fun a ha b hb _ ↦ hp a ha b hb
  exact ⟨p, hpS, nonCollinearFor_insert (by omega) hp' hnc, linesWithPointsFor_subset_insert k hp'⟩

/-- `f_k(n) ≤ f_k(n + 1)` for `k ≥ 2`. -/
theorem numLinesWithPointsMax_le_succ {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n ≤
      _root_.Erdos588.numLinesWithPointsMax k (n + 1) := by
  rcases Set.eq_empty_or_nonempty {((linesWithPointsFor k S).ncard) | (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor (k + 1) S)} with hE | hne
  · have h0 : _root_.Erdos588.numLinesWithPointsMax k n = 0 := by
      unfold _root_.Erdos588.numLinesWithPointsMax
      rw [hE, csSup_empty]
      rfl
    rw [h0]
    exact Nat.zero_le _
  · obtain ⟨S, hn, hS, hnc, hm⟩ := Nat.sSup_mem hne (bddAbove_lines k n)
    obtain ⟨p, hpS, hnc', hsub⟩ := exists_insert_admissible hk hS hnc
    have h1 := ncard_le_numLinesWithPointsMax k (insert p S) (hS.insert p) hnc'
    rw [Set.ncard_insert_of_notMem hpS hS, hn] at h1
    calc _root_.Erdos588.numLinesWithPointsMax k n
        = (linesWithPointsFor k S).ncard := hm.symm
      _ ≤ (linesWithPointsFor k (insert p S)).ncard :=
        Set.ncard_le_ncard hsub (finite_linesWithPointsFor k (hS.insert p))
      _ ≤ _ := h1

/-- **Monotonicity of `f_k` for `k ≥ 2`**, for the upstream `Erdos588.numLinesWithPointsMax`: more
points allow at least as many lines with exactly `k` points. -/
theorem numLinesWithPointsMax_monotone :
    ∀ k : ℕ, 2 ≤ k → Monotone (_root_.Erdos588.numLinesWithPointsMax k) :=
  fun _ hk ↦ monotone_nat_of_le_succ (numLinesWithPointsMax_le_succ hk)

/-- For `k ≤ 1` no line is counted: a counted line passes through two different points of `S`. -/
theorem linesWithPointsFor_eq_empty_of_lt_two {k : ℕ} (hk : k < 2) {S : Set ℝ²} (hS : S.Finite) :
    linesWithPointsFor k S = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro L ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩
  have hsub : ({a, b} : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) ∩ S := by
    rintro x (rfl | rfl)
    · exact ⟨left_mem_affineSpan_pair _ _ _, ha⟩
    · exact ⟨right_mem_affineSpan_pair _ _ _, hb⟩
  have h2 := Set.ncard_le_ncard hsub (hS.inter_of_right _)
  rw [Set.ncard_pair hab] at h2
  omega

/-- `f_0` and `f_1` vanish identically. -/
theorem numLinesWithPointsMax_eq_zero_of_lt_two {k : ℕ} (hk : k < 2) (n : ℕ) :
    _root_.Erdos588.numLinesWithPointsMax k n = 0 := by
  have h := numLinesWithPointsMax_le_of_forall k n 0 le_rfl fun S _ hS _ ↦ by
    rw [linesWithPointsFor_eq_empty_of_lt_two hk hS]
    simp
  have h' : _root_.Erdos588.numLinesWithPointsMax k n ≤ 0 := by exact_mod_cast h
  omega

/-- `f_k` is monotone in the number of points for every `k` (for `k ≤ 1` it is constantly `0`). -/
theorem monotone_numLinesWithPointsMax (k : ℕ) :
    Monotone (_root_.Erdos588.numLinesWithPointsMax k) := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · intro m n _
    rw [numLinesWithPointsMax_eq_zero_of_lt_two hk m]
    exact Nat.zero_le _
  · exact numLinesWithPointsMax_monotone k hk

end ErdosSwarm.Erdos588
