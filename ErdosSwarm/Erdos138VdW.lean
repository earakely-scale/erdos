import FormalConjectures.ErdosProblems.«138»
import Mathlib.Combinatorics.HalesJewett

/-!
# Erdős Problem 138: van der Waerden's theorem, `monoAP_guarantee_set r k` is nonempty

FC's `Erdos138.monoAP_guarantee_set_nonempty` is the finite van der Waerden theorem: for all
`r k`, some `N` has the property that every `r`-colouring of `{1, …, N}` contains a
monochromatic `k`-term arithmetic progression.

We derive it from Mathlib's Hales–Jewett theorem
`Combinatorics.Line.exists_mono_in_high_dimension`. Applied to the alphabet `Fin k` and `r`
colours, it gives a finite type `ι` such that every `r`-colouring of the cube `ι → Fin k`
has a monochromatic combinatorial line. Take `N = (k - 1) * |ι| + 1` and colour a word `v` by
the colour of `1 + ∑ i, v i ∈ {1, …, N}`. Along a combinatorial line `l`, the sum is
`1 + B + d * x` for `x : Fin k`, where `d > 0` is the number of active coordinates of `l` and
`B` collects the fixed ones. So a monochromatic line gives a monochromatic progression with
first term `1 + B`, difference `d` and `k` distinct terms.

This is the same reduction as Mathlib's `Combinatorics.exists_mono_homothetic_copy`, with the
sums kept inside `{1, …, N}`.
-/

open Finset Combinatorics

namespace ErdosSwarm.Erdos138

/-- Along a combinatorial line in `ι → Fin k`, the coordinate sum is affine in the parameter:
`∑ i, l x i = (#active) * x + ∑ i, (fixed value at i or 0)`. -/
lemma sum_line_apply {k : ℕ} {ι : Type} [Fintype ι] (l : Line (Fin k) ι) (x : Fin k) :
    ∑ i, ((l x i : Fin k) : ℕ) =
      #{i | l.idxFun i = none} * (x : ℕ) + ∑ i, ((l.idxFun i).map Fin.val).getD 0 := by
  classical
  have hpt : ∀ i, ((l x i : Fin k) : ℕ) =
      (if l.idxFun i = none then (x : ℕ) else 0) + ((l.idxFun i).map Fin.val).getD 0 := by
    intro i
    cases h : l.idxFun i <;> simp [Line.coe_apply, h]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]

/-- **Van der Waerden's theorem**, finite form: every `r`-colouring of `{1, …, N}` with
`N = (k - 1) * |ι| + 1` (for the Hales–Jewett dimension `ι` of `Fin k`, `Fin r`) contains a
monochromatic `k`-term arithmetic progression. -/
theorem monoAP_guarantee_set_nonempty (r k : ℕ) :
    (_root_.Erdos138.monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  obtain ⟨N, hN⟩ : ∃ N, N = (k - 1) * Fintype.card ι + 1 := ⟨_, rfl⟩
  refine ⟨N, ?_⟩
  intro coloring
  have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := by simp [hN]
  let C : ℕ → Fin r := fun m =>
    if h : m ∈ Finset.Icc 1 N then coloring ⟨m, h⟩ else coloring ⟨1, h1⟩
  obtain ⟨l, c, hl⟩ := hι (fun v => C (1 + ∑ i, ((v i : Fin k) : ℕ)))
  have hbound : ∀ v : ι → Fin k, 1 + ∑ i, ((v i : Fin k) : ℕ) ∈ Finset.Icc 1 N := by
    intro v
    have hle : ∑ i, ((v i : Fin k) : ℕ) ≤ ∑ _i : ι, (k - 1) :=
      Finset.sum_le_sum fun i _ => by have := (v i).isLt; omega
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    rw [Finset.mem_Icc, hN]
    constructor
    · omega
    · have : Fintype.card ι * (k - 1) = (k - 1) * Fintype.card ι := Nat.mul_comm _ _
      omega
  set d := #{i | l.idxFun i = none} with hd
  set B := ∑ i, ((l.idxFun i).map Fin.val).getD 0 with hB
  have hdpos : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  let p : Fin k → Finset.Icc 1 N := fun x => ⟨1 + ∑ i, ((l x i : Fin k) : ℕ), hbound (l x)⟩
  have hp : ∀ x : Fin k, (p x : ℕ) = (1 + B) + (x : ℕ) • d := by
    intro x
    change 1 + ∑ i, ((l x i : Fin k) : ℕ) = _
    rw [sum_line_apply, smul_eq_mul]
    ring
  refine ⟨c, Set.range p, ⟨1 + B, d, ?_, ?_⟩, ?_⟩
  · -- `k` distinct terms
    have hinj : Function.Injective (fun x : Fin k => ((p x : Finset.Icc 1 N) : ℕ)) := by
      intro x y hxy
      simp only [hp, smul_eq_mul] at hxy
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hdpos (by omega))
    rw [← Set.range_comp]
    exact (ENat.card_congr (Equiv.ofInjective _ hinj).symm).trans
      (by rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin])
  · ext m
    simp only [Set.mem_image, Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, by exact_mod_cast x.isLt, (hp x).symm⟩
    · rintro ⟨n, hn, rfl⟩
      have hn' : n < k := by exact_mod_cast hn
      exact ⟨p ⟨n, hn'⟩, ⟨⟨n, hn'⟩, rfl⟩, hp ⟨n, hn'⟩⟩
  · rintro _ ⟨x, rfl⟩
    have := hl x
    simp only [C, dif_pos (hbound (l x))] at this
    exact this

/-- With the guarantee set nonempty, the van der Waerden number `monoAPNumber r k` itself has
the defining property: every `r`-colouring of `{1, …, monoAPNumber r k}` contains a
monochromatic `k`-term arithmetic progression. -/
theorem monoAPNumber_mem (r k : ℕ) :
    _root_.Erdos138.monoAPNumber r k ∈ _root_.Erdos138.monoAP_guarantee_set r k :=
  Nat.sInf_mem (monoAP_guarantee_set_nonempty r k)

/-- Every `r`-colouring of `{1, …, N}` contains a monochromatic `k`-term progression
exactly when `N` is at least the van der Waerden number. -/
theorem mem_monoAP_guarantee_set_iff (r k N : ℕ) :
    N ∈ _root_.Erdos138.monoAP_guarantee_set r k ↔ _root_.Erdos138.monoAPNumber r k ≤ N := by
  refine ⟨Nat.sInf_le, ?_⟩
  intro hN coloring
  let incl : Finset.Icc 1 (_root_.Erdos138.monoAPNumber r k) → Finset.Icc 1 N :=
    Set.inclusion (Finset.Icc_subset_Icc_right hN)
  obtain ⟨c, ap, hap, hcolor⟩ := monoAPNumber_mem r k (coloring ∘ incl)
  refine ⟨c, incl '' ap, ?_, ?_⟩
  · rw [Set.image_image]
    exact hap
  · rintro _ ⟨x, hx, rfl⟩
    exact hcolor x hx

end ErdosSwarm.Erdos138
