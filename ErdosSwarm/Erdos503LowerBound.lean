import FormalConjectures.ErdosProblems.«503»

/-!
# Erdős problem 503: Alweiss's lower bound

Let `u₀, …, uₘ₋₁` be points of a real inner product space with all pairwise distances `√2`
(a regular simplex). Two sums `uₐ + u_b` and `u_c + u_d` with `{a, b} ≠ {c, d}` are at
distance `√2` if the pairs share an index, and at distance `2` if they are disjoint. So the
`C(m, 2)` pair sums form a two-distance set, and every triangle in it is isosceles.

In `ℝⁿ` (`n ≥ 1`) the points `e₀, …, eₙ₋₁` and `c·(1, …, 1)` with `n c² - 2c - 1 = 0` form
such a simplex with `n + 1` vertices. This gives FC `erdos_503.variants.lower_bound`: an
isosceles set in `ℝⁿ` with `C(n + 1, 2)` points.
-/

namespace ErdosSwarm.Erdos503

open Finset

section Simplex

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A polarization identity for four points. -/
theorem two_inner_sub_sub (x y z w : E) :
    2 * inner ℝ (x - z) (y - w) = ‖x - w‖ ^ 2 + ‖z - y‖ ^ 2 - ‖x - y‖ ^ 2 - ‖z - w‖ ^ 2 := by
  simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

/-- In a regular simplex with squared side `2`, the sums over two disjoint pairs are at
squared distance `4`. -/
theorem norm_sq_pair_sub_pair {m : ℕ} {u : Fin m → E} (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2)
    {a b c d : Fin m} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) : ‖(u a + u b) - (u c + u d)‖ ^ 2 = 4 := by
  have h1 : (u a + u b) - (u c + u d) = (u a - u c) + (u b - u d) := by abel
  have key := two_inner_sub_sub (u a) (u b) (u c) (u d)
  rw [hu a d had, hu c b hbc.symm, hu a b hab, hu c d hcd] at key
  rw [h1, norm_add_sq_real, hu a c hac, hu b d hbd]
  linarith

/-- The sum of `u` over a finset. -/
noncomputable def pairSum {m : ℕ} (u : Fin m → E) (s : Finset (Fin m)) : E := ∑ i ∈ s, u i

/-- Distinct two-element sets have pair sums at squared distance `2` or `4`. -/
theorem norm_sq_pairSum_sub {m : ℕ} {u : Fin m → E} (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2)
    {s t : Finset (Fin m)} (hs : s.card = 2) (ht : t.card = 2) (hst : s ≠ t) :
    ‖pairSum u s - pairSum u t‖ ^ 2 = 2 ∨ ‖pairSum u s - pairSum u t‖ ^ 2 = 4 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp ht
  simp only [pairSum, sum_pair hab, sum_pair hcd]
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := by rintro rfl; exact hst rfl
    left
    rw [show u a + u b - (u a + u d) = u b - u d by abel]
    exact hu b d hbd
  by_cases had : a = d
  · subst had
    have hbc : b ≠ c := by rintro rfl; exact hst (Finset.pair_comm _ _)
    left
    rw [show u a + u b - (u c + u a) = u b - u c by abel]
    exact hu b c hbc
  by_cases hbc : b = c
  · subst hbc
    left
    rw [show u a + u b - (u b + u d) = u a - u d by abel]
    exact hu a d had
  by_cases hbd : b = d
  · subst hbd
    left
    rw [show u a + u b - (u c + u b) = u a - u c by abel]
    exact hu a c hac
  right
  exact norm_sq_pair_sub_pair hu hab hac had hbc hbd hcd

/-- The pair sums of a regular simplex with squared side `2`. -/
noncomputable def pairSums {m : ℕ} (u : Fin m → E) : Set E :=
  pairSum u '' ((powersetCard 2 (univ : Finset (Fin m)) : Finset (Finset (Fin m))) :
    Set (Finset (Fin m)))

theorem pairSum_injOn {m : ℕ} {u : Fin m → E} (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2) :
    Set.InjOn (pairSum u) (powersetCard 2 (univ : Finset (Fin m)) : Set (Finset (Fin m))) := by
  intro s hs t ht hst
  by_contra hne
  have hs2 : s.card = 2 := (mem_powersetCard.mp hs).2
  have ht2 : t.card = 2 := (mem_powersetCard.mp ht).2
  have h0 : ‖pairSum u s - pairSum u t‖ ^ 2 = 0 := by rw [hst, sub_self, norm_zero]; norm_num
  rcases norm_sq_pairSum_sub hu hs2 ht2 hne with h | h <;> rw [h] at h0 <;> norm_num at h0

theorem ncard_pairSums {m : ℕ} {u : Fin m → E} (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2) :
    (pairSums u).ncard = m.choose 2 := by
  rw [pairSums, (pairSum_injOn hu).ncard_image, Set.ncard_coe_finset,
    card_powersetCard, card_univ, Fintype.card_fin]

/-- Distinct points of `pairSums u` are at squared distance `2` or `4`. -/
theorem norm_sq_sub_of_mem_pairSums {m : ℕ} {u : Fin m → E}
    (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2) {x y : E} (hx : x ∈ pairSums u)
    (hy : y ∈ pairSums u) (hxy : x ≠ y) : ‖x - y‖ ^ 2 = 2 ∨ ‖x - y‖ ^ 2 = 4 := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  have hst : s ≠ t := by rintro rfl; exact hxy rfl
  exact norm_sq_pairSum_sub hu (mem_powersetCard.mp hs).2 (mem_powersetCard.mp ht).2 hst

/-- Three numbers from `{2, 4}`: two of them agree. -/
private theorem two_eq_of_mem {p q r : ℝ} (hp : p = 2 ∨ p = 4) (hq : q = 2 ∨ q = 4)
    (hr : r = 2 ∨ r = 4) : p = q ∨ q = r ∨ r = p := by
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;> simp

/-- The pair sums of a regular simplex form an isosceles set. -/
theorem triplewise_isIsosceles_pairSums {m : ℕ} {u : Fin m → E}
    (hu : ∀ i j, i ≠ j → ‖u i - u j‖ ^ 2 = 2) :
    (pairSums u).Triplewise (IsIsosceles · · ·) := by
  intro x hx y hy z hz hxy hyz hxz
  have h1 := norm_sq_sub_of_mem_pairSums hu hx hy hxy
  have h2 := norm_sq_sub_of_mem_pairSums hu hy hz hyz
  have h3 := norm_sq_sub_of_mem_pairSums hu hz hx (Ne.symm hxz)
  unfold IsIsosceles
  simp only [dist_eq_norm]
  rcases two_eq_of_mem h1 h2 h3 with h | h | h
  · exact Or.inl ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h)
  · exact Or.inr (Or.inl ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h))
  · exact Or.inr (Or.inr ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h))

end Simplex

section Euclid

open EuclideanGeometry

/-- The positive root of `n c² - 2c - 1 = 0` for `n ≥ 1`. -/
noncomputable def simplexC (n : ℕ) : ℝ := (1 + Real.sqrt (n + 1)) / n

theorem simplexC_eq {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * simplexC n ^ 2 - 2 * simplexC n - 1 = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (n + 1) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  unfold simplexC
  field_simp
  linear_combination hs

/-- The vertices `e₀, …, eₙ₋₁, c·(1, …, 1)` of a regular simplex in `ℝⁿ`. -/
noncomputable def vtx (n : ℕ) (i : Fin (n + 1)) : ℝ^n :=
  if h : (i : ℕ) < n then EuclideanSpace.single ⟨i, h⟩ 1 else WithLp.toLp 2 (fun _ => simplexC n)

theorem norm_sq_single_sub_single {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ‖(EuclideanSpace.single a (1 : ℝ) : ℝ^n) - EuclideanSpace.single b 1‖ ^ 2 = 2 := by
  rw [norm_sub_sq_real, EuclideanSpace.inner_single_left]
  simp [hab]
  norm_num

theorem norm_sq_const {n : ℕ} (c : ℝ) :
    ‖(WithLp.toLp 2 (fun _ => c) : ℝ^n)‖ ^ 2 = n * c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem norm_sq_single_sub_const {n : ℕ} (a : Fin n) (c : ℝ) :
    ‖(EuclideanSpace.single a (1 : ℝ) : ℝ^n) - WithLp.toLp 2 (fun _ => c)‖ ^ 2 =
      1 - 2 * c + n * c ^ 2 := by
  rw [norm_sub_sq_real, EuclideanSpace.inner_single_left, norm_sq_const]
  simp

theorem norm_sq_vtx_sub {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    ‖vtx n i - vtx n j‖ ^ 2 = 2 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
    · exact h
  have hc := simplexC_eq hn
  have hval : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  unfold vtx
  by_cases hi : (i : ℕ) < n <;> by_cases hj : (j : ℕ) < n
  · rw [dif_pos hi, dif_pos hj]
    exact norm_sq_single_sub_single (fun h => hval (Fin.mk.inj_iff.mp h))
  · rw [dif_pos hi, dif_neg hj, norm_sq_single_sub_const]
    linarith
  · rw [dif_neg hi, dif_pos hj, norm_sub_rev, norm_sq_single_sub_const]
    linarith
  · exact absurd (by omega : (i : ℕ) = j) hval

set_option linter.unusedVariables false in
/-- FC `erdos_503.variants.lower_bound`: Alweiss's isosceles set of size `C(n + 1, 2)`. -/
theorem lower_bound (n : ℕ) :
    ∃ m ∈ {(A.ncard) | (A : Set (ℝ^n)) (hA : A.IsIsosceles)}, (n + 1).choose 2 ≤ m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ⟨{0}, ⟨⟨⟨0, rfl⟩⟩, fun x hx y hy _ _ hxy =>
      absurd ((Set.mem_singleton_iff.1 hx).trans (Set.mem_singleton_iff.1 hy).symm) hxy⟩, Set.ncard_singleton _⟩, by simp⟩
  · have hu : ∀ i j, i ≠ j → ‖vtx n i - vtx n j‖ ^ 2 = 2 := fun _ _ h => norm_sq_vtx_sub h
    have hcard := ncard_pairSums hu
    have hpos : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
    have hne : (pairSums (vtx n)).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hcard]; omega)
    refine ⟨(n + 1).choose 2, ⟨pairSums (vtx n), ⟨hne.to_subtype,
      triplewise_isIsosceles_pairSums hu⟩, hcard⟩, le_rfl⟩

end Euclid

end ErdosSwarm.Erdos503
