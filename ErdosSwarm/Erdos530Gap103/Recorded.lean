import ErdosSwarm.Erdos530Gap103.Data
import ErdosSwarm.Erdos530Gap.RefinementCounts
import ErdosSwarm.Erdos530Gap.RefinementPath

/-!
# Counting terminal leaves from their recorded sets

In the refinement of §1 of `experiments/erdos530/upper-new-cover/NOTES.md`, each positive
answer records the entire queried face. The final recorded set therefore reproduces every
answer. Weighting its possible values by `ρ ^ |F|`, with `ρ = 32 / m^(1/8)`, bounds the
number of leaves inside one initial container. The initial containers come from
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Gap.Refinement

/-- At every prefix, testing containment in any intermediate set between the recorded
vertices and the original set gives exactly the same state and the same yes indices. -/
private theorem replay_prefix (C I : Finset ℕ) (l i : ℕ) :
    let r := run C l (fun _ q => decide (q ⊆ I)) i
    r.1.fixed ⊆ I ∧ ∀ F : Finset ℕ, r.1.fixed ⊆ F → F ⊆ I →
      run C l (fun _ q => decide (q ⊆ F)) i = r := by
  induction i with
  | zero => exact ⟨empty_subset _, fun _ _ _ => rfl⟩
  | succ i ih =>
    dsimp only at ih ⊢
    rcases hr : run C l (fun _ q => decide (q ⊆ I)) i with ⟨s, Y⟩
    rw [hr] at ih
    cases hq : query s l with
    | none =>
      simp only [run, hr, hq]
      exact ⟨ih.1, fun F hs hFI => by rw [ih.2 F hs hFI, hq]⟩
    | some q =>
      by_cases hy : q.face ⊆ I
      · simp only [run, hr, hq, decide_eq_true hy, ↓reduceIte]
        change s.fixed ∪ q.face ⊆ I ∧ _
        refine ⟨union_subset ih.1 hy, fun F hs hFI => ?_⟩
        change s.fixed ∪ q.face ⊆ F at hs
        rw [ih.2 F (subset_union_left.trans hs) hFI, hq]
        simp [decide_eq_true (subset_union_right.trans hs : q.face ⊆ F)]
      · simp only [run, hr, hq, decide_eq_false hy, Bool.false_eq_true, ↓reduceIte]
        refine ⟨ih.1, fun F hs hFI => ?_⟩
        rw [ih.2 F hs hFI, hq]
        simp [show ¬ q.face ⊆ F from fun h => hy (h.trans hFI)]

/-- Replaying the five-rule run with its recorded set recovers the whole terminal state
and the yes indices. -/
theorem follow_fixed (C : Finset ℕ) (l : ℕ) (I : Finset ℕ) :
    follow C l (follow C l I).1.fixed = follow C l I := by
  obtain ⟨hsub, hreplay⟩ := replay_prefix C I l (steps C)
  exact hreplay _ Subset.rfl hsub

/-- Each positive answer records at most two points, hence `l |F| ≤ 18 |C|`.
Any density `ρ` with `18 ≤ ρ l` bounds the recorded fraction of the container. -/
theorem fixed_card_le_of_level {C I : Finset ℕ} {l : ℕ} {ρ : ℝ}
    (hl : 3 ≤ l) (hρl : 18 ≤ ρ * l) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    ((follow C l I).1.fixed.card : ℝ) ≤ ρ * C.card := by
  obtain ⟨_, _, _, _, _, hfixed⟩ := refinement_path C I l hl hI hsid
  have hcount : l * (follow C l I).1.fixed.card ≤ 18 * C.card := calc
    _ ≤ l * (2 * (follow C l I).2.card) := Nat.mul_le_mul_left _ hfixed
    _ = 2 * (l * (follow C l I).2.card) := by ring
    _ ≤ 2 * (9 * C.card) := Nat.mul_le_mul_left _ (follow_yes_bound C I l hl)
    _ = _ := by ring
  apply le_of_mul_le_mul_left _ (show 0 < (l : ℝ) by exact_mod_cast (show 0 < l by omega))
  calc (l : ℝ) * (follow C l I).1.fixed.card ≤ 18 * C.card := by exact_mod_cast hcount
       _ ≤ (ρ * l) * C.card := mul_le_mul_of_nonneg_right hρl (Nat.cast_nonneg _)
       _ = _ := by ring

/-- Replay bounds the number of leaves by the number of eligible recorded sets. -/
private theorem leaves_card_le_small (C : Finset ℕ) {l : ℕ} {ρ : ℝ}
    (hl : 3 ≤ l) (hρl : 18 ≤ ρ * l) :
    (leaves C l).card ≤ (C.powerset.filter fun F => (F.card : ℝ) ≤ ρ * C.card).card := by
  classical
  let A := C.powerset.filter fun F => (F.card : ℝ) ≤ ρ * C.card
  let f := fun F => (follow C l F).1.leaf
  refine (card_le_card (t := A.image f) ?_).trans card_image_le
  intro L hL
  obtain ⟨I, hI, rfl⟩ := mem_image.mp hL
  obtain ⟨hIC, hsid⟩ := mem_filter.mp hI
  have hsub := mem_powerset.mp hIC
  obtain ⟨_, _, _, hinside, _, _⟩ := refinement_path C I l hl hsub hsid
  let F := (follow C l I).1.fixed
  have hFr := fixed_card_le_of_level hl hρl hsub hsid
  refine mem_image.mpr ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (subset_union_left.trans hinside),
    hFr⟩, ?_⟩
  exact congrArg (fun r : State × Finset ℕ => r.1.leaf) (follow_fixed C l I)

/-- Each eligible set contributes at least `ρ^(ρ |C|)` to the powerset sum
`(1 + ρ)^|C|`. -/
private theorem small_subsets_bound (C : Finset ℕ) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    ((C.powerset.filter fun F => (F.card : ℝ) ≤ ρ * C.card).card : ℝ) ≤
      Real.exp (ρ * C.card * (1 - Real.log ρ)) := by
  classical
  let A := C.powerset.filter fun F => (F.card : ℝ) ≤ ρ * C.card
  change (A.card : ℝ) ≤ _
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hρ (ρ * C.card))
  calc
    (A.card : ℝ) * ρ ^ (ρ * C.card) = ∑ _F ∈ A, ρ ^ (ρ * C.card) := by simp
    _ ≤ ∑ F ∈ A, ρ ^ F.card := by
      refine sum_le_sum fun F hF => ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ₁ (mem_filter.mp hF).2
    _ ≤ ∑ F ∈ C.powerset, ρ ^ F.card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (1 + ρ) ^ C.card := by
      simpa using (prod_one_add (f := fun _ : ℕ => ρ) C).symm
    _ ≤ Real.exp ((C.card : ℝ) * ρ) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp ρ) _
    _ = Real.exp (ρ * C.card * (1 - Real.log ρ)) * ρ ^ (ρ * C.card) := by
      rw [Real.rpow_def_of_pos hρ, ← Real.exp_add]
      congr 1
      ring

/-- At any level `l ≥ 3`, count the leaves by weighting their recorded sets at
density `ρ`, provided `18 ≤ ρ l`. -/
theorem leaf_count_of_level (C : Finset ℕ) {l : ℕ} {ρ : ℝ}
    (hl : 3 ≤ l) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hρl : 18 ≤ ρ * l) :
    ((leaves C l).card : ℝ) ≤ Real.exp (ρ * C.card * (1 - Real.log ρ)) := by
  have hleaves := leaves_card_le_small C hl hρl
  exact (show ((leaves C l).card : ℝ) ≤ _ by exact_mod_cast hleaves).trans
    (small_subsets_bound C hρ hρ₁)

/-- For `m = √M ≥ 2²⁴⁰`, a container of size at most `5m` yields at most
`exp (160 m^(7/8) (1 + (log m)/8 - log 32))` terminal leaves at level `⌈m^(1/8)⌉`. -/
theorem leaf_count {M : ℕ} {C : Finset ℕ} (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 5 * Real.sqrt M) :
    ((leaves C (level8 (Real.sqrt M))).card : ℝ) ≤ Real.exp (recordLog (Real.sqrt M)) := by
  set m := Real.sqrt M
  let u := m ^ (1 / 8 : ℝ)
  let ρ := 32 / u
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu8 : u ^ 8 = m := by dsimp [u]; rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hu7 : u ^ 7 = m ^ (7 / 8 : ℝ) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hu32 : 32 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [hu8]
    exact le_trans (by norm_num) hm
  have huL : u ≤ (level8 m : ℝ) := Nat.le_ceil _
  have hl : 3 ≤ level8 m := by exact_mod_cast (show (3 : ℝ) ≤ level8 m by linarith)
  have hρ : 0 < ρ := div_pos (by norm_num) hu₀
  have hρ₁ : ρ ≤ 1 := (div_le_one hu₀).mpr hu32
  have hρu : ρ * u = 32 := div_mul_cancel₀ _ hu₀.ne'
  have hρl : 32 ≤ ρ * level8 m := hρu ▸ mul_le_mul_of_nonneg_left huL hρ.le
  refine (leaf_count_of_level C hl hρ hρ₁ ((by norm_num : (18 : ℝ) ≤ 32).trans hρl)).trans
    (Real.exp_le_exp.mpr ?_)
  calc
    ρ * C.card * (1 - Real.log ρ) ≤ ρ * (5 * m) * (1 - Real.log ρ) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hρ.le)
      linarith [Real.log_nonpos hρ.le hρ₁]
    _ = recordLog m := by
      have hcoef : ρ * (5 * m) = 160 * m ^ (7 / 8 : ℝ) := calc
        ρ * (5 * m) = 5 * (ρ * u) * u ^ 7 := by rw [← hu8]; ring
        _ = _ := by rw [hρu, hu7]; ring
      have hlog : Real.log ρ = Real.log 32 - (1 / 8) * Real.log m := by
        rw [show ρ = 32 / u from rfl, Real.log_div (by norm_num) hu₀.ne', Real.log_rpow hm₀]
      rw [hcoef, hlog, recordLog]
      ring

end ErdosSwarm.Erdos530Gap103
