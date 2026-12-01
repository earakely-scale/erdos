import ErdosSwarm.Erdos69Moments
import ErdosSwarm.Erdos69Model
import ErdosSwarm.Erdos69ResidueModel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparison with independent residues

The CRT controls each mixed moment. Scaling the subset expansion bounds both
the omitted moment and the sum of the low-degree CRT errors.
-/

namespace ErdosSwarm.Erdos69

open Finset

private theorem localAverage_sub_one {p : ℕ} (hp : 0 < p) (z : Fin p → ℂ) :
    localAverage z - 1 = localAverage fun r ↦ z r - 1 := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp [localAverage, sum_sub_distrib, sub_div, hp']

set_option maxHeartbeats 100000 in
private theorem average_prod_error {ι : Type*} (s : Finset ι) (p : ι → ℕ)
    (hp : ∀ i, 0 < p i) (hpair : (s : Set ι).Pairwise fun i j ↦ (p i).Coprime (p j))
    (z : (i : ι) → Fin (p i) → ℂ) {M : ℕ} (hM : 0 < M) :
    ‖(∑ t ∈ range M, ∏ i ∈ s, z i (residueFin t (p i) (hp i))) / (M : ℂ) -
      ∏ i ∈ s, localAverage (z i)‖ ≤
      (∏ i ∈ s, ∑ r, ‖z i r‖) / (M : ℝ) := by
  classical
  have h := norm_residue_moment_sub_prod_le (ι := s) (fun i ↦ p i) (fun i ↦ hp i)
    (fun i j hij ↦ hpair i.property j.property (Subtype.val_injective.ne hij))
    (fun i r ↦ z i r) hM
  have h1 (t : ℕ) : (∏ i : s, z i (residueFin t (p i) (hp i))) =
      ∏ i ∈ s, z i (residueFin t (p i) (hp i)) :=
    prod_coe_sort (s := s) (f := fun i ↦ z i (residueFin t (p i) (hp i)))
  have h2 : (∏ i : s, localAverage (z i)) = ∏ i ∈ s, localAverage (z i) :=
    prod_coe_sort (s := s) (f := fun i ↦ localAverage (z i))
  have h3 : (∏ i : s, ∑ r, ‖z i r‖) = ∏ i ∈ s, ∑ r, ‖z i r‖ :=
    prod_coe_sort (s := s) (f := fun i ↦ ∑ r, ‖z i r‖)
  change ‖(∑ t ∈ range M, ∏ i : s, z i (residueFin t (p i) (hp i))) / (M : ℂ) -
      ∏ i : s, localAverage (z i)‖ ≤ (∏ i : s, ∑ r, ‖z i r‖) / (M : ℝ) at h
  simp_rw [h1, h2, h3] at h
  exact h

private theorem sum_scaled_products_le {ι : Type*} (s : Finset ι) (a : Finset (Finset ι))
    (ha : a ⊆ s.powerset) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ b ∈ a, ∏ i ∈ b, w i) ≤ Real.exp (∑ i ∈ s, w i) := calc
  _ ≤ ∑ b ∈ s.powerset, ∏ i ∈ b, w i := by
    exact sum_le_sum_of_subset_of_nonneg ha fun b hb _ ↦
      prod_nonneg fun i hi ↦ hw i (mem_powerset.mp hb hi)
  _ = ∏ i ∈ s, (1 + w i) := (prod_one_add s).symm
  _ ≤ _ := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun i hi ↦ by linarith [hw i hi]) (fun i _ ↦ Real.add_one_le_exp (w i) |>.trans_eq' (add_comm _ _))

/-- Boundary and low-degree terms of a scaled subset expansion. -/
theorem sum_subset_products_at_degree_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (r : ℕ) :
    (∑ b ∈ s.powersetCard r, ∏ i ∈ b, w i) ≤
      Real.exp (2 * ∑ i ∈ s, w i) / (2 : ℝ) ^ r := by
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm _ ((2 : ℝ) ^ r), mul_sum]
  have h := sum_scaled_products_le s (s.powersetCard r)
    (fun _ hb ↦ mem_powerset.mpr (mem_powersetCard.mp hb).1) (fun i ↦ 2 * w i) (fun i hi ↦ by linarith [hw i hi])
  rw [← mul_sum] at h
  have he : (∑ b ∈ s.powersetCard r, ∏ i ∈ b, (2 * w i)) =
      ∑ b ∈ s.powersetCard r, (2 : ℝ) ^ r * ∏ i ∈ b, w i := by
    apply sum_congr rfl
    intro b hb
    rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hb).2]
  rwa [he] at h

/-- Low-degree CRT errors have an exponential bound in a freely chosen scale. -/
theorem sum_subset_products_below_degree_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (r : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    (∑ b ∈ s.powerset.filter (fun b ↦ b.card ≤ r), ∏ i ∈ b, w i) ≤
      D ^ r * Real.exp ((∑ i ∈ s, w i) / D) := by
  have hD0 : 0 < D := by linarith
  calc
    _ ≤ ∑ b ∈ s.powerset.filter (fun b ↦ b.card ≤ r),
        D ^ r * ∏ i ∈ b, (w i / D) := by
      apply sum_le_sum
      intro b hb
      have hpow : D ^ b.card ≤ D ^ r := pow_le_pow_right₀ hD (mem_filter.mp hb).2
      rw [prod_div_distrib, prod_const]
      have hprod : 0 ≤ (∏ i ∈ b, w i) / D ^ b.card :=
        div_nonneg (prod_nonneg fun i hi ↦ hw i (mem_powerset.mp (mem_filter.mp hb).1 hi)) (by positivity)
      calc
        _ = D ^ b.card * ((∏ i ∈ b, w i) / D ^ b.card) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow hprod
    _ ≤ _ := by
      rw [← mul_sum, sum_div]
      exact mul_le_mul_of_nonneg_left
        (sum_scaled_products_le s _ (filter_subset _ _) _ (fun i hi ↦ div_nonneg (hw i hi) hD0.le))
        (by positivity)

/-- Compare a finite interval average with the product of uniform local averages. -/
theorem norm_residue_product_sub_independent_le {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (hp : ∀ i, 0 < p i)
    (hpair : (s : Set ι).Pairwise fun i j ↦ (p i).Coprime (p j))
    (z : (i : ι) → Fin (p i) → ℂ)
    (hz : ∀ i ∈ s, ∀ r, ‖z i r‖ ≤ 1) {M : ℕ} (hM : 0 < M)
    (r : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    let L (i : ι) := ∑ u, ‖z i u - 1‖
    ‖(∑ t ∈ range M, ∏ i ∈ s, z i (residueFin t (p i) (hp i))) / (M : ℂ) -
      ∏ i ∈ s, localAverage (z i)‖ ≤
      2 * (Real.exp (2 * ∑ i ∈ s, L i / (p i : ℝ)) / (2 : ℝ) ^ r) +
        D ^ r * Real.exp ((∑ i ∈ s, L i) / D) / M := by
  classical
  dsimp only
  let L (i : ι) := ∑ u, ‖z i u - 1‖
  let w (i : ι) := L i / (p i : ℝ)
  let a (t : ℕ) (i : ι) := z i (residueFin t (p i) (hp i))
  let b (i : ι) := localAverage (z i)
  let J := s.powerset.filter (fun u ↦ u.card < r)
  let K := s.powersetCard r
  let avg (f : ℕ → ℂ) := (∑ t ∈ range M, f t) / (M : ℂ)
  let T := Real.exp (2 * ∑ i ∈ s, w i) / (2 : ℝ) ^ r
  have w0 (i : ι) : 0 ≤ w i := by dsimp [w, L]; positivity
  have L0 (i : ι) : 0 ≤ L i := by dsimp [L]; positivity
  have hrM : 0 < (M : ℝ) := by exact_mod_cast hM
  have havg_sub (f g : ℕ → ℂ) :
      avg f - avg g = avg (fun t ↦ f t - g t) := by
    simp [avg, sum_sub_distrib, sub_div]
  have norm_avg_le (f : ℕ → ℂ) : ‖avg f‖ ≤ (∑ t ∈ range M, ‖f t‖) / (M : ℝ) := by
    dsimp only [avg]
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) hrM.le
  have havg_sum (U : Finset (Finset ι)) (f : Finset ι → ℕ → ℂ) :
      avg (fun t ↦ ∑ u ∈ U, f u t) = ∑ u ∈ U, avg (f u) := by
    simp only [avg, ← sum_div]
    rw [sum_comm]
  have hsmall (u : Finset ι) (hu : u ⊆ s) :
      ‖avg (fun t ↦ ∏ i ∈ u, (a t i - 1)) - ∏ i ∈ u, (b i - 1)‖ ≤
        (∏ i ∈ u, L i) / (M : ℝ) := by
    simp only [b, localAverage_sub_one (hp _)]
    exact average_prod_error u p hp (hpair.mono hu) (fun i v ↦ z i v - 1) hM
  have hboundary (u : Finset ι) (hu : u ⊆ s) :
      (∑ t ∈ range M, ∏ i ∈ u, ‖a t i - 1‖) / (M : ℝ) ≤
        (∏ i ∈ u, w i) + (∏ i ∈ u, L i) / (M : ℝ) := by
    have h := average_prod_error u p hp (hpair.mono hu)
      (fun i v ↦ (‖z i v - 1‖ : ℂ)) hM
    let x := (∑ t ∈ range M, ∏ i ∈ u, ‖a t i - 1‖) / (M : ℝ)
    let y := ∏ i ∈ u, w i
    have hx : (x : ℂ) =
        (∑ t ∈ range M, ∏ i ∈ u, (‖a t i - 1‖ : ℂ)) / (M : ℂ) := by
      dsimp only [x]
      push_cast
      rfl
    have hy : (y : ℂ) =
        ∏ i ∈ u, localAverage (fun v ↦ (‖z i v - 1‖ : ℂ)) := by
      dsimp only [y, w, L, localAverage]
      push_cast
      rfl
    change ‖(∑ t ∈ range M, ∏ i ∈ u, (‖a t i - 1‖ : ℂ)) / (M : ℂ) -
        ∏ i ∈ u, localAverage (fun v ↦ (‖z i v - 1‖ : ℂ))‖ ≤ _ at h
    rw [← hx, ← hy, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    change x ≤ y + _
    change |x - y| ≤ (∏ i ∈ u, L i) / (M : ℝ) at h
    linarith only [h, le_abs_self (x - y)]
  have hemp :
      ‖avg (fun t ↦ ∏ i ∈ s, a t i) - avg (fun t ↦ truncatedProduct s (a t) r)‖ ≤
        T + (∑ u ∈ K, ∏ i ∈ u, L i) / (M : ℝ) := by
    rw [havg_sub]
    apply (norm_avg_le _).trans
    calc
      _ ≤ (∑ t ∈ range M, ∑ u ∈ K, ∏ i ∈ u, ‖a t i - 1‖) / (M : ℝ) :=
        div_le_div_of_nonneg_right (sum_le_sum fun t _ ↦
          norm_prod_sub_truncatedProduct_le s (a t) (fun i hi ↦ hz i hi _) r) hrM.le
      _ = ∑ u ∈ K, (∑ t ∈ range M, ∏ i ∈ u, ‖a t i - 1‖) / (M : ℝ) := by
        rw [sum_comm, sum_div]
      _ ≤ (∑ u ∈ K, ∏ i ∈ u, w i) + (∑ u ∈ K, ∏ i ∈ u, L i) / (M : ℝ) := by
        rw [sum_div, ← sum_add_distrib]
        exact sum_le_sum fun u hu ↦ hboundary u (mem_powersetCard.mp hu).1
      _ ≤ _ := add_le_add_left (sum_subset_products_at_degree_le s w (fun i _ ↦ w0 i) r) _
  have hind : ‖truncatedProduct s b r - (∏ i ∈ s, b i)‖ ≤ T := by
    rw [norm_sub_rev]
    apply (norm_prod_sub_truncatedProduct_le s b (fun i hi ↦ norm_localAverage_le _ (hz i hi)) r).trans
    apply le_trans _ (sum_subset_products_at_degree_le s w (fun i _ ↦ w0 i) r)
    apply sum_le_sum
    intro u _
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro i _
    dsimp only [b]
    rw [localAverage_sub_one (hp i), localAverage, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)
  have hmid : ‖avg (fun t ↦ truncatedProduct s (a t) r) - truncatedProduct s b r‖ ≤
      (∑ u ∈ J, ∏ i ∈ u, L i) / (M : ℝ) := by
    let g (u : Finset ι) (t : ℕ) := ∏ i ∈ u, (a t i - 1)
    let k (u : Finset ι) := ∏ i ∈ u, (b i - 1)
    have hsum := norm_sum_le J (fun u ↦ avg (g u) - k u)
    rw [sum_sub_distrib] at hsum
    have htot := sum_le_sum (fun u (hu : u ∈ J) ↦ hsmall u (mem_powerset.mp (mem_filter.mp hu).1))
    rw [← sum_div] at htot
    change ‖avg (fun t ↦ ∑ u ∈ J, g u t) - ∑ u ∈ J, k u‖ ≤ _
    rw [havg_sum J g]
    exact hsum.trans htot
  have hsplit : (∑ u ∈ K, ∏ i ∈ u, L i) + (∑ u ∈ J, ∏ i ∈ u, L i) =
      ∑ u ∈ s.powerset.filter (fun u ↦ u.card ≤ r), ∏ i ∈ u, L i := by
    rw [← sum_union]
    · congr 1
      ext u
      simp only [J, K, mem_union, mem_powersetCard, mem_filter, mem_powerset]
      constructor
      · rintro (⟨hus, hr⟩ | ⟨hus, hr⟩) <;> exact ⟨hus, by omega⟩
      · rintro ⟨hus, hr⟩
        by_cases he : u.card = r
        · exact Or.inl ⟨hus, he⟩
        · exact Or.inr ⟨hus, by omega⟩
    · rw [disjoint_left]
      simp only [J, K, mem_powersetCard, mem_filter]
      omega
  have htri := dist_triangle (avg (fun t ↦ ∏ i ∈ s, a t i))
    (avg (fun t ↦ truncatedProduct s (a t) r)) (∏ i ∈ s, b i)
  have htri' := dist_triangle (avg (fun t ↦ truncatedProduct s (a t) r))
    (truncatedProduct s b r) (∏ i ∈ s, b i)
  have hbound := div_le_div_of_nonneg_right
    (sum_subset_products_below_degree_le s L (fun i _ ↦ L0 i) r hD) hrM.le
  rw [← hsplit, add_div] at hbound
  change ‖avg (fun t ↦ ∏ i ∈ s, a t i) - (∏ i ∈ s, b i)‖ ≤
    2 * T + D ^ r * Real.exp ((∑ i ∈ s, L i) / D) / M
  simp only [dist_eq_norm] at htri htri'
  have hfirst := htri.trans (add_le_add_right htri' _)
  apply hfirst.trans
  apply (add_le_add hemp (add_le_add hmid hind)).trans
  calc
    _ = 2 * T + ((∑ u ∈ K, ∏ i ∈ u, L i) / (M : ℝ) +
        (∑ u ∈ J, ∏ i ∈ u, L i) / (M : ℝ)) := by ring
    _ ≤ _ := add_le_add_right hbound _

end ErdosSwarm.Erdos69
