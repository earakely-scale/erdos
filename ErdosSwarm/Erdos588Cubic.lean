import ErdosSwarm.Erdos588Uniform

/-!
# Erdős #588: quadratically many three-point lines on the cubic `y = x³`

Three points `(a, a³)`, `(b, b³)`, `(c, c³)` with distinct abscissae are collinear exactly when
`a + b + c = 0`, and no line meets the cubic in four points. Taking the integer abscissae
`-3k, …, 3k` gives `6k + 1` points with no four on a line, and the `k²` pairs
`1 ≤ a ≤ k < b ≤ 2k` give `k²` different lines with exactly three of the points
(`(a, a³)`, `(b, b³)` and `(-a-b, (-a-b)³)`). Hence `f₃(6k + 1) ≥ k²`
(`sq_le_numLinesWithPointsMax_three`), so `f₃(n)` is not `o(n²)`
(`not_isLittleO_numLinesWithPointsMax_three`): the restriction `k ≥ 4` in Erdős #588 is needed.

The constant is not optimal: this gives `f₃(n) ≥ n²/36 - O(n)` along `n = 6k + 1`, whereas the
truth is `n²/6 + O(n)` (Sylvester; Burr–Grünbaum–Sloane), which needs a cubic whose group has
finite subgroups.
-/

open EuclideanGeometry Filter Asymptotics

namespace ErdosSwarm.Erdos588

/-- The point `(t, t³)` of the cubic `y = x³`. -/
noncomputable def cubicPoint (t : ℝ) : ℝ² := !₂[t, t ^ 3]

@[simp] theorem cubicPoint_apply_zero (t : ℝ) : cubicPoint t 0 = t := rfl

@[simp] theorem cubicPoint_apply_one (t : ℝ) : cubicPoint t 1 = t ^ 3 := rfl

theorem cubicPoint_injective : Function.Injective cubicPoint := fun s t h ↦ by
  simpa using congrArg (fun p : ℝ² ↦ p 0) h

/-- A point of the cubic lies on the line through `(a, a³)` and `(b, b³)`, `a ≠ b`, exactly when
its abscissa is `a`, `b` or `-a - b`. -/
theorem cubicPoint_mem_line_iff {a b x : ℝ} (hab : a ≠ b) :
    cubicPoint x ∈ line[ℝ, cubicPoint a, cubicPoint b] ↔ x = a ∨ x = b ∨ x = -a - b := by
  have hba : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨r, hr⟩
    have h0 : r * (b - a) + a = x := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 0) hr
    have h1 : r * (b ^ 3 - a ^ 3) + a ^ 3 = x ^ 3 := by
      simpa [AffineMap.lineMap_apply] using congrArg (fun p : ℝ² ↦ p 1) hr
    have h : (x - a) * ((x - b) * (x - (-a - b))) = 0 := by
      linear_combination (a ^ 2 + a * b + b ^ 2) * h0 - h1
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
      · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  · intro h
    refine ⟨(x - a) / (b - a), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      ring
    · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Fin.mk_one, PiLp.add_apply,
        PiLp.smul_apply, PiLp.sub_apply, cubicPoint_apply_one, smul_eq_mul]
      rcases h with rfl | rfl | rfl
      · simp
      · field_simp
        ring
      · field_simp
        ring

/-- The `2m + 1` points `(a, a³)` with `a` an integer, `|a| ≤ m`. -/
def cubicSet (m : ℕ) : Set ℝ² := (fun a : ℤ ↦ cubicPoint a) '' Set.Icc (-(m : ℤ)) m

theorem mem_cubicSet {m : ℕ} {p : ℝ²} :
    p ∈ cubicSet m ↔ ∃ a : ℤ, a ∈ Set.Icc (-(m : ℤ)) m ∧ cubicPoint a = p := Iff.rfl

theorem cubicSet_finite (m : ℕ) : (cubicSet m).Finite := (Set.finite_Icc _ _).image _

theorem cubicSet_ncard (m : ℕ) : (cubicSet m).ncard = 2 * m + 1 := by
  have hinj : Function.Injective (fun a : ℤ ↦ cubicPoint a) :=
    fun a b h ↦ Int.cast_injective (cubicPoint_injective h)
  rw [cubicSet, Set.ncard_image_of_injective _ hinj, ← Finset.coe_Icc, Set.ncard_coe_finset,
    Int.card_Icc]
  omega

/-- No line contains four points of the cubic. -/
theorem cubicSet_nonCollinearFor (m : ℕ) : NonCollinearFor 4 (cubicSet m) := by
  intro A hA hfin hcard hcol
  obtain ⟨p, q, hp, hq, hpq⟩ := (Set.one_lt_ncard_iff hfin).1 (by omega)
  obtain ⟨a, -, rfl⟩ := mem_cubicSet.1 (hA hp)
  obtain ⟨b, -, rfl⟩ := mem_cubicSet.1 (hA hq)
  have hab : (a : ℝ) ≠ b := fun h ↦ hpq (by rw [h])
  have hsub : A ⊆ ({cubicPoint a, cubicPoint b, cubicPoint (-a - b)} : Finset ℝ²) := by
    intro r hr
    obtain ⟨c, -, rfl⟩ := mem_cubicSet.1 (hA hr)
    have := (cubicPoint_mem_line_iff hab).1 (hcol.mem_affineSpan_of_mem_of_ne hp hq hr hpq)
    rcases this with h | h | h <;> simp [h]
  have h3 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h3
  have := Finset.card_le_three (a := cubicPoint a) (b := cubicPoint b) (c := cubicPoint (-a - b))
  omega

/-- For integers `1 ≤ a ≤ k < b ≤ 2k`, the line through `(a, a³)` and `(b, b³)` contains exactly
three points of `cubicSet (3 * k)`. -/
theorem line_mem_linesWithPointsFor {k : ℕ} {a b : ℤ} (ha : a ∈ Set.Icc (1 : ℤ) k)
    (hb : b ∈ Set.Icc ((k : ℤ) + 1) (2 * k)) :
    line[ℝ, cubicPoint a, cubicPoint b] ∈ linesWithPointsFor 3 (cubicSet (3 * k)) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hab : (a : ℝ) ≠ b := fun h ↦ by
    have : a = b := Int.cast_injective h
    omega
  have hmem : ∀ c : ℤ, c ∈ Set.Icc (-((3 * k : ℕ) : ℤ)) ((3 * k : ℕ) : ℤ) →
      cubicPoint c ∈ cubicSet (3 * k) := fun c hc ↦ ⟨c, hc, rfl⟩
  have hSa : cubicPoint a ∈ cubicSet (3 * k) := hmem a ⟨by push_cast; omega, by push_cast; omega⟩
  have hSb : cubicPoint b ∈ cubicSet (3 * k) := hmem b ⟨by push_cast; omega, by push_cast; omega⟩
  have hSc : cubicPoint ((-a - b : ℤ) : ℝ) ∈ cubicSet (3 * k) :=
    hmem (-a - b) ⟨by push_cast; omega, by push_cast; omega⟩
  refine ⟨⟨_, hSa, _, hSb, fun h ↦ hab (cubicPoint_injective h), rfl⟩, ?_⟩
  have hset : (line[ℝ, cubicPoint a, cubicPoint b] : Set ℝ²) ∩ cubicSet (3 * k) =
      {cubicPoint a, cubicPoint b, cubicPoint ((-a - b : ℤ) : ℝ)} := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hL, hp⟩
      obtain ⟨c, -, rfl⟩ := mem_cubicSet.1 hp
      rcases (cubicPoint_mem_line_iff hab).1 hL with h | h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (Or.inl (by rw [h]))
      · exact Or.inr (Or.inr (by rw [h]; push_cast; rfl))
    · rintro (rfl | rfl | rfl)
      · exact ⟨(cubicPoint_mem_line_iff hab).2 (Or.inl rfl), hSa⟩
      · exact ⟨(cubicPoint_mem_line_iff hab).2 (Or.inr (Or.inl rfl)), hSb⟩
      · exact ⟨(cubicPoint_mem_line_iff hab).2 (Or.inr (Or.inr (by push_cast; rfl))), hSc⟩
  rw [hset, Set.ncard_eq_three]
  refine ⟨_, _, _, ?_, ?_, ?_, rfl⟩
  · exact fun h ↦ hab (cubicPoint_injective h)
  · intro h
    have : a = -a - b := Int.cast_injective (cubicPoint_injective h)
    omega
  · intro h
    have : b = -a - b := Int.cast_injective (cubicPoint_injective h)
    omega

/-- The `6k + 1` integer points of the cubic with `|a| ≤ 3k` span at least `k²` lines with
exactly three of them. -/
theorem sq_le_ncard_linesWithPointsFor_cubicSet (k : ℕ) :
    k ^ 2 ≤ (linesWithPointsFor 3 (cubicSet (3 * k))).ncard := by
  classical
  set T : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) k ×ˢ Finset.Icc ((k : ℤ) + 1) (2 * k) with hT
  set f : ℤ × ℤ → AffineSubspace ℝ ℝ² := fun ab ↦ line[ℝ, cubicPoint ab.1, cubicPoint ab.2]
    with hf
  have hTmem : ∀ ab ∈ T, ab.1 ∈ Set.Icc (1 : ℤ) k ∧ ab.2 ∈ Set.Icc ((k : ℤ) + 1) (2 * k) := by
    intro ab hab
    simpa [hT, Finset.mem_product] using hab
  have hS := cubicSet_finite (3 * k)
  have hfin : (linesWithPointsFor 3 (cubicSet (3 * k))).Finite := by
    refine (hS.image2 (fun p q ↦ affineSpan ℝ {p, q}) hS).subset ?_
    rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
    exact ⟨p, hp, q, hq, rfl⟩
  have hsub : f '' (T : Set (ℤ × ℤ)) ⊆ linesWithPointsFor 3 (cubicSet (3 * k)) := by
    rintro L ⟨ab, hab, rfl⟩
    exact line_mem_linesWithPointsFor (hTmem ab hab).1 (hTmem ab hab).2
  have hinj : Set.InjOn f (T : Set (ℤ × ℤ)) := by
    rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' h
    obtain ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ := hTmem _ hab
    obtain ⟨⟨ha1', ha2'⟩, ⟨hb1', hb2'⟩⟩ := hTmem _ hab'
    simp only at ha1 ha2 hb1 hb2 ha1' ha2' hb1' hb2'
    have hne : (a : ℝ) ≠ b := fun h ↦ by
      have : a = b := Int.cast_injective h
      omega
    have h1 : cubicPoint a' ∈ line[ℝ, cubicPoint a, cubicPoint b] := by
      have : cubicPoint a' ∈ f (a', b') := left_mem_affineSpan_pair _ _ _
      rwa [← h] at this
    have h2 : cubicPoint b' ∈ line[ℝ, cubicPoint a, cubicPoint b] := by
      have : cubicPoint b' ∈ f (a', b') := right_mem_affineSpan_pair _ _ _
      rwa [← h] at this
    have ea : a' = a := by
      rcases (cubicPoint_mem_line_iff hne).1 h1 with e | e | e
      · exact_mod_cast e
      · have : a' = b := by exact_mod_cast e
        omega
      · have : a' = -a - b := by exact_mod_cast e
        omega
    have eb : b' = b := by
      rcases (cubicPoint_mem_line_iff hne).1 h2 with e | e | e
      · have : b' = a := by exact_mod_cast e
        omega
      · exact_mod_cast e
      · have : b' = -a - b := by exact_mod_cast e
        omega
    rw [ea, eb]
  calc k ^ 2 = T.card := by
        rw [hT, Finset.card_product, Int.card_Icc, Int.card_Icc,
          show ((k : ℤ) + 1 - 1).toNat = k by omega,
          show (2 * (k : ℤ) + 1 - (k + 1)).toNat = k by omega, sq]
    _ = (f '' (T : Set (ℤ × ℤ))).ncard := by
      rw [hinj.ncard_image, Set.ncard_coe_finset]
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

/-- `f₃(6k + 1) ≥ k²`, for the upstream `Erdos588.numLinesWithPointsMax`. -/
theorem sq_le_numLinesWithPointsMax_three (k : ℕ) :
    k ^ 2 ≤ _root_.Erdos588.numLinesWithPointsMax 3 (6 * k + 1) := by
  have h := ncard_le_numLinesWithPointsMax 3 (cubicSet (3 * k)) (cubicSet_finite _)
    (cubicSet_nonCollinearFor _)
  rw [cubicSet_ncard, show 2 * (3 * k) + 1 = 6 * k + 1 by ring] at h
  exact (sq_le_ncard_linesWithPointsFor_cubicSet k).trans h

/-- `f₃(n)` is not `o(n²)`: the restriction `k ≥ 4` in Erdős #588 is necessary. -/
theorem not_isLittleO_numLinesWithPointsMax_three :
    ¬ (fun n : ℕ ↦ (_root_.Erdos588.numLinesWithPointsMax 3 n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.bound (show (0 : ℝ) < 1 / 100 by norm_num))
  have h1 := hN (6 * (N + 1) + 1) (by omega)
  simp only [Real.norm_natCast, norm_pow] at h1
  have h2 : (((N + 1) ^ 2 : ℕ) : ℝ) ≤ _root_.Erdos588.numLinesWithPointsMax 3 (6 * (N + 1) + 1) := by
    exact_mod_cast sq_le_numLinesWithPointsMax_three (N + 1)
  push_cast at h1 h2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_nonneg hN0 hN0]

end ErdosSwarm.Erdos588
