import ErdosSwarm.Erdos530Gap78.Data

/-!
# Charging repeated distances in Erdős #530

Equation (1) of `experiments/erdos530/upper-smaller-k2/NOTES.md` assigns complementary
endpoint weights to the two incidences at a repeated distance. Their scores sum to one
kernel weight. A single incidence costs at most the same weight.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (coord iso)

/-- The kernel is nonnegative and attains its maximum at zero. -/
theorem kernel_mem_Icc (y : ℝ) : kernel y ∈ Set.Icc 0 (kernel 0) := by
  constructor
  · exact add_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
      (mul_nonneg (by norm_num) (le_max_left _ _))
  · have h₁ : max 0 (1 - |y| / 5) ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg y])
    have h₂ : max 0 (1 - 24 * |y|) ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg y])
    have h₀ : kernel 0 = 7 / 10 / 5 + 3 / 10 * 24 := by norm_num [kernel]
    rw [h₀]
    unfold kernel
    linarith only [h₁, h₂]

/-- Linear interpolation keeps the endpoint profile between zero and one. -/
theorem profile_mem_Icc (y : ℝ) : profile y ∈ Set.Icc 0 1 := by
  have heights (j : ℕ) : profileHeights.getD j 0 ∈ Set.Icc (0 : ℝ) 1000 := by
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> norm_num [profileHeights, Set.mem_Icc]
  unfold profile
  split_ifs with h
  · exact ⟨le_rfl, zero_le_one⟩
  · rw [not_or, not_lt, not_le] at h
    set j := ⌊2 * y⌋₊
    have h₀ : 0 ≤ 2 * y - (j : ℝ) := sub_nonneg.mpr (Nat.floor_le (by linarith only [h.1]))
    have h₁ : 0 ≤ 1 - (2 * y - (j : ℝ)) := by
      linarith only [show 2 * y < (j : ℝ) + 1 from Nat.lt_floor_add_one _]
    refine ⟨div_nonneg (add_nonneg (mul_nonneg (heights j).1 h₁)
      (mul_nonneg (heights (j + 1)).1 h₀)) (by norm_num), ?_⟩
    rw [div_le_one (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (heights j).2 h₁,
      mul_le_mul_of_nonneg_right (heights (j + 1)).2 h₀]

/-- The left and reflected profiles have disjoint supports. -/
theorem psi_mem_Icc (y : ℝ) : psi y ∈ Set.Icc 0 1 := by
  have zero_of_ge {z : ℝ} (hz : 4 ≤ z) : profile z = 0 := if_pos (Or.inr hz)
  unfold psi
  split_ifs
  · rcases le_total 4 y with h | h
    · rw [zero_of_ge h, zero_add]
      exact profile_mem_Icc _
    · rw [zero_of_ge (show 4 ≤ 32 - y by linarith only [h]), add_zero]
      exact profile_mem_Icc _
  · exact ⟨le_rfl, zero_le_one⟩

/-- One incidence costs at most the kernel weight of its distance. -/
theorem score_le_kernel (t y gy : ℝ) : score t y gy ≤ kernel (y - t) := by
  unfold score
  split_ifs
  · calc
      _ ≤ kernel (y - t) / 2 * 2 := mul_le_mul_of_nonneg_left
        (by linarith only [(psi_mem_Icc t).2, (psi_mem_Icc gy).1])
        (div_nonneg (kernel_mem_Icc _).1 (by norm_num))
      _ = _ := by ring
  · exact le_rfl

/-- At a repeated distance the transported seed points are the two opposite outsiders.
The profile differences cancel exactly. -/
theorem score_add_of_swapped_endpoints {t y t' y' : ℝ}
    (ht : t ∈ Set.Icc 0 32) (ht' : t' ∈ Set.Icc 0 32)
    (hW : kernel (y - t) = kernel (y' - t')) :
    score t y t' + score t' y' t = kernel (y - t) := by
  simp only [score, if_pos (Set.mem_Icc.mp ht), if_pos (Set.mem_Icc.mp ht'), ← hW]
  ring

/-- Each host point has coordinate strictly between the two endpoints. -/
theorem coord_mem_Ioo {M x : ℕ} (hx : x ∈ host M) : coord M x ∈ Set.Ioo (0 : ℝ) 32 := by
  obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
  have h₁ : (1 : ℝ) ≤ x := by exact_mod_cast hx₁
  have h₂ : (x : ℝ) ≤ M := by exact_mod_cast hx₂
  have hM : (0 : ℝ) < M := by linarith only [h₁, h₂]
  unfold coord
  push_cast
  exact ⟨div_pos (by linarith only [h₁]) hM, (div_lt_iff₀ hM).mpr (by linarith only [h₂])⟩

private theorem kernel_coord_sub (M a x : ℕ) :
    kernel (coord M a - coord M x) = kernel (32 * (((x : ℤ) - a).natAbs : ℝ) / M) := by
  have e : coord M a - coord M x = 32 * ((a : ℝ) - x) / M := by
    unfold coord
    push_cast
    ring
  have habs : (((x : ℤ) - a).natAbs : ℝ) = |(a : ℝ) - x| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_sub_comm]
    push_cast
    rfl
  have h : |32 * ((a : ℝ) - x) / M| = |32 * |(a : ℝ) - x| / M| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_abs]
  unfold kernel
  rw [e, habs, h]

/-- Grouping the retained incidences by distance costs at most the missing weight.
Each discarded incidence contributes at most `kernel 0`. -/
theorem second_occurrence {M : ℕ} {S B : Finset ℕ} {P : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hS : S ⊆ host M) (hB : B ⊆ host M \ S) (hP : P ⊆ B ×ˢ S)
    (hD : ∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
    (hg : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
        (p'.1 : ℤ) = Erdos530Gap103.iso (g p.1) p.2 ∧
          (p'.2 : ℤ) = Erdos530Gap103.iso (g p.1) p.1) :
    ∑ x ∈ B, ∑ a ∈ S, score (Erdos530Gap103.coord M x) (Erdos530Gap103.coord M a)
        (Erdos530Gap103.coord M (Erdos530Gap103.iso (g x) a)) ≤
      missingWeight M S + kernel 0 * ((B ×ˢ S) \ P).card := by
  classical
  let len (p : ℕ × ℕ) := ((p.1 : ℤ) - p.2).natAbs
  let W (d : ℕ) := kernel (32 * (d : ℝ) / M)
  let cost (p : ℕ × ℕ) := score (coord M p.1) (coord M p.2) (coord M (iso (g p.1) p.2))
  have hker (p : ℕ × ℕ) : kernel (coord M p.2 - coord M p.1) = W (len p) :=
    kernel_coord_sub M p.2 p.1
  have hone (p : ℕ × ℕ) : cost p ≤ W (len p) := (score_le_kernel _ _ _).trans_eq (hker p)
  have hcoord {p : ℕ × ℕ} (hp : p ∈ P) : coord M p.1 ∈ Set.Icc (0 : ℝ) 32 :=
    Set.Ioo_subset_Icc_self (coord_mem_Ioo (mem_sdiff.mp (hB (mem_product.mp (hP hp)).1)).1)
  have hfiber (d : ℕ) (hd : d ∈ P.image len) :
      ∑ p ∈ P.filter (fun p => len p = d), cost p ≤ W d := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    let F := P.filter fun r => len r = len p
    change ∑ r ∈ F, cost r ≤ W (len p)
    have hpF : p ∈ F := mem_filter.mpr ⟨hp, rfl⟩
    by_cases hex : ∃ q ∈ F, q ≠ p
    · obtain ⟨q, hqF, hqp⟩ := hex
      obtain ⟨hq, hlen⟩ := mem_filter.mp hqF
      have partner {r : ℕ × ℕ} (hr : r ∈ F) (hrp : r ≠ p) :=
        hg p hp r (mem_filter.mp hr).1 hrp.symm (mem_filter.mp hr).2.symm
      have hq' := partner hqF hqp
      have hp' := hg q hq p hp hqp hlen
      have hF : F = {p, q} := by
        refine Subset.antisymm ?_ (insert_subset hpF (singleton_subset_iff.mpr hqF))
        intro r hr
        by_cases hrp : r = p
        · simp [hrp]
        · have hr' := partner hr hrp
          have hrq : r = q := Prod.ext (by exact_mod_cast hr'.1.trans hq'.1.symm)
            (by exact_mod_cast hr'.2.trans hq'.2.symm)
          simp [hrq]
      rw [hF, sum_pair hqp.symm]
      apply le_of_eq
      dsimp only [cost]
      rw [← hq'.1, ← hp'.1]
      have hw : kernel (coord M p.2 - coord M p.1) = kernel (coord M q.2 - coord M q.1) := by
        rw [hker p, hker q, hlen]
      exact (score_add_of_swapped_endpoints (hcoord hp) (hcoord hq) hw).trans (hker p)
    · have hF : F = {p} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr hpF)
        intro q hq
        exact mem_singleton.mpr (by by_contra hne; exact hex ⟨q, hq, hne⟩)
      rw [hF, sum_singleton]
      exact hone p
  have hretained : ∑ p ∈ P, cost p ≤ missingWeight M S := by
    calc
      _ = ∑ d ∈ P.image len, ∑ p ∈ P.filter (fun p => len p = d), cost p :=
        (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem len hp) cost).symm
      _ ≤ ∑ d ∈ P.image len, W d := sum_le_sum hfiber
      _ ≤ missingWeight M S := by
        unfold missingWeight
        refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => (kernel_mem_Icc _).1
        intro d hd
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
        obtain ⟨hx, ha⟩ := mem_product.mp (hP hp)
        obtain ⟨hxM, hxS⟩ := mem_sdiff.mp (hB hx)
        have hne : p.1 ≠ p.2 := fun he => hxS (he ▸ ha)
        have hxI := mem_Icc.mp hxM
        have haI := mem_Icc.mp (hS ha)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [len]; omega, by dsimp [len]; omega⟩, hD p hp⟩
  have hdiscarded : ∑ p ∈ (B ×ˢ S) \ P, cost p ≤ kernel 0 * ((B ×ˢ S) \ P).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => (hone p).trans (kernel_mem_Icc _).2
  calc
    _ = ∑ p ∈ B ×ˢ S, cost p := (sum_product _ _ cost).symm
    _ = (∑ p ∈ (B ×ˢ S) \ P, cost p) + ∑ p ∈ P, cost p := (sum_sdiff hP).symm
    _ ≤ _ := by linarith only [hretained, hdiscarded]

end ErdosSwarm.Erdos530Gap78
