import FormalConjectures.ErdosProblems.«1066»

/-!
# Pollack's lower bound for Erdős problem 1066

At a lexicographically largest point of a separated planar set, all unit neighbours lie on a
half-open semicircle. Each of its three half-open arcs of angle `π / 3` contains at most one
neighbour. Choosing this point and deleting its neighbours costs at most four points per choice.

The Formal Conjectures statement attributes the bound to R. Pollack, “Increasing the minimum
distance of a set of points”, J. Combin. Theory Ser. A 40 (1985), 450.
-/

namespace ErdosSwarm.Erdos1066

open Finset
open SimpleGraph (UnitDistancePlaneGraph)
open scoped EuclideanGeometry Real

-- For a lexicographically smaller q, coord p - coord q has positive imaginary part,
-- or lies on the positive real axis when the first coordinates tie.
private def coord (p : ℝ²) : ℂ := ⟨p 1, p 0⟩

private lemma norm_coord_sub (p q : ℝ²) : ‖coord p - coord q‖ = dist p q := by
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Complex.sub_re, Complex.sub_im, coord, Real.dist_eq, ← sq, sq_abs]
  rw [add_comm]

private lemma chord_lt_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : |u.arg - v.arg| < π / 3) : ‖u - v‖ < 1 := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg (u.arg - v.arg))
    (by linarith [Real.pi_pos] : π / 3 ≤ π) h
  rw [Real.cos_abs, Real.cos_pi_div_three, Real.cos_sub] at hc
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hv₀ : v ≠ 0 := norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero)
  simp only [Complex.cos_arg hu₀, Complex.cos_arg hv₀, Complex.sin_arg, hu, hv, div_one] at hc
  have hs := Complex.normSq_sub u v
  simp only [Complex.normSq_eq_norm_sq, hu, hv, Complex.mul_re, Complex.conj_re,
    Complex.conj_im] at hs
  nlinarith [norm_nonneg (u - v)]

open scoped Classical in
/-- At most three unit neighbours of any point have lexicographically smaller coordinates.
The weak lexicographic comparison also covers the centre, whose distance from itself is zero. -/
theorem card_lex_unit_neighbours_le_three (X : Finset ℝ²)
    (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) (p : ℝ²) :
    (X.filter (fun q ↦ toLex (q 0, q 1) ≤ toLex (p 0, p 1) ∧ dist q p = 1)).card ≤ 3 := by
  classical
  let z (q : ℝ²) := coord p - coord q
  let sector (q : ℝ²) : ℤ := ⌊(z q).arg / (π / 3)⌋
  have hwidth : 0 < π / 3 := by positivity
  calc
    _ ≤ (Ico (0 : ℤ) 3).card := by
      refine card_le_card_of_injOn sector ?_ ?_
      · intro q hq
        obtain ⟨_, hlex, _⟩ := mem_filter.mp hq
        rw [Prod.Lex.le_iff] at hlex
        simp only [ofLex_toLex] at hlex
        have him : 0 ≤ (z q).im := by
          change 0 ≤ p 0 - q 0
          rcases hlex with h | ⟨h, _⟩ <;> linarith
        have harg : (z q).arg < π := by
          apply Complex.arg_lt_pi_iff.mpr
          rcases hlex with h | ⟨_, h⟩
          · exact Or.inr (sub_ne_zero.mpr h.ne')
          · exact Or.inl (sub_nonneg.mpr h)
        exact mem_Ico.mpr ⟨Int.floor_nonneg.mpr (div_nonneg (Complex.arg_nonneg_iff.mpr him)
          hwidth.le), Int.floor_lt.mpr ((div_lt_iff₀ hwidth).mpr (by push_cast; linarith))⟩
      · intro a ha b hb he
        obtain ⟨haX, _, ha₁⟩ := mem_filter.mp ha
        obtain ⟨hbX, _, hb₁⟩ := mem_filter.mp hb
        have hclose := Int.abs_sub_lt_one_of_floor_eq_floor (a := (z a).arg / (π / 3))
          (b := (z b).arg / (π / 3)) he
        rw [← sub_div, abs_div, abs_of_pos hwidth, div_lt_one hwidth] at hclose
        have hu (q : ℝ²) (hq : dist q p = 1) : ‖z q‖ = 1 :=
          (norm_coord_sub p q).trans ((dist_comm p q).trans hq)
        have hd := chord_lt_one (hu a ha₁) (hu b hb₁) hclose
        change ‖(coord p - coord a) - (coord p - coord b)‖ < 1 at hd
        rw [sub_sub_sub_cancel_left, norm_coord_sub, dist_comm] at hd
        by_contra hne
        exact hd.not_ge (hX haX hbX hne)
    _ = 3 := by decide

/-- Every finite separated set has a subset with all distances strictly above one and
at least one point for every four in the original set. -/
theorem exists_large_separated_subset (X : Finset ℝ²)
    (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    ∃ I ⊆ X, X.card ≤ 4 * I.card ∧ (I : Set ℝ²).Pairwise (fun x y ↦ 1 < dist x y) := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨p, hp, hmax⟩ := X.exists_max_image (fun q : ℝ² ↦ toLex (q 0, q 1)) hne
    let neighbours := X.filter (fun q ↦ toLex (q 0, q 1) ≤ toLex (p 0, p 1) ∧ dist q p = 1)
    let removed := insert p neighbours
    let R := X \ removed
    have hRX : R ⊆ X := sdiff_subset
    have hpR : p ∉ R := by simp [R, removed]
    have hproper := (ssubset_iff_of_subset hRX).mpr ⟨p, hp, hpR⟩
    obtain ⟨I, hIR, hcard, hI⟩ := ih R hproper (hX.mono hRX)
    have hpI : p ∉ I := fun h ↦ hpR (hIR h)
    refine ⟨insert p I, insert_subset hp (hIR.trans hRX), ?_, ?_⟩
    · have hremoved : removed.card ≤ 4 :=
        (card_insert_le p neighbours).trans
          (Nat.add_le_add_right (card_lex_unit_neighbours_le_three X hX p) 1)
      have hcount : X.card ≤ R.card + removed.card := card_le_card_sdiff_add_card
      rw [card_insert_of_notMem hpI]
      omega
    · rw [coe_insert, Set.pairwise_insert]
      refine ⟨hI, fun q hq hpq ↦ ?_⟩
      have hqR := mem_sdiff.mp (hIR hq)
      have hfar : dist q p ≠ 1 := fun he ↦ hqR.2 (mem_insert_of_mem
        (mem_filter.mpr ⟨hqR.1, hmax q hqR.1, he⟩))
      have hd := lt_of_le_of_ne (hX hqR.1 hp hpq.symm) hfar.symm
      exact ⟨(dist_comm q p) ▸ hd, hd⟩

/-- The unit distance graph on a separated configuration has independence number at least
one quarter of its vertex count. -/
theorem card_le_four_mul_indepNum (X : Finset ℝ²)
    (hX : (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    X.card ≤ 4 * (UnitDistancePlaneGraph (X : Set ℝ²)).indepNum := by
  classical
  obtain ⟨I, hIX, hsize, hI⟩ := exists_large_separated_subset X hX
  let J := I.subtype (· ∈ X)
  have hind : (UnitDistancePlaneGraph (X : Set ℝ²)).IsIndepSet (J : Set _) := by
    intro a ha b hb hab
    exact (hI (mem_subtype.mp ha) (mem_subtype.mp hb) (fun h ↦ hab (Subtype.ext h))).ne'
  have hcard : J.card = I.card := by
    exact (card_subtype _ _).trans (congrArg card (filter_eq_self.mpr fun _ h ↦ hIX h))
  rw [← hcard] at hsize
  exact hsize.trans (Nat.mul_le_mul_left 4 hind.card_le_indepNum)

-- A configuration of every size bounds the set whose supremum defines g.
private lemma exists_separated_config (n : ℕ) :
    ∃ X : Finset ℝ², X.card = n ∧ (X : Set ℝ²).Pairwise (fun x y ↦ 1 ≤ dist x y) := by
  classical
  let f (i : ℕ) : ℝ² := PiLp.single 2 (0 : Fin 2) (2 * (i : ℝ))
  have hinj : Function.Injective f := by
    intro i j he
    have h := congrArg (fun x : ℝ² ↦ x 0) he
    simp only [f, PiLp.single_eq_same] at h
    exact_mod_cast (by linarith : (i : ℝ) = (j : ℝ))
  refine ⟨(range n).image f, (card_image_of_injective _ hinj).trans (card_range n), ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have hij : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast fun h ↦ hxy (congrArg f h)
  have hgap : (1 : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hij)
  simp only [f, PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Pollack's lower bound, obtained by taking a lexicographically largest remaining point
at every step. -/
theorem pollack : type_of% @_root_.Erdos1066.erdos_1066.variants.pollack := by
  intro n
  obtain ⟨X, hcard, hX⟩ := exists_separated_config n
  have hlower : (n + 3) / 4 ≤ _root_.Erdos1066.g n := by
    unfold _root_.Erdos1066.g
    refine le_csSup ?_ ?_
    · exact ⟨(UnitDistancePlaneGraph (X : Set ℝ²)).indepNum, fun _ hk ↦ hk X hcard hX⟩
    · intro Y hY hsep
      have := card_le_four_mul_indepNum Y hsep
      omega
  have hnat : n ≤ 4 * _root_.Erdos1066.g n := by omega
  exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast hnat.trans_eq (Nat.mul_comm 4 _))

end ErdosSwarm.Erdos1066
