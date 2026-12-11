import FormalConjectures.ErdosProblems.«692»
import ErdosSwarm.Erdos692CambieThree

/-!
# Erdős #692, `parts.i`: `m ↦ δ₁(n, m)` is not unimodular for every `n`

`δ₁(n, m)` is the density of the integers with exactly one divisor in the open interval `(n, m)`.
The FC statement says that not every admissible choice of `δ` makes `δ n` unimodular on
`(n + 1, ∞)` for all `n`. Two facts give this.

* **The densities exist** (`exists_isDelta₁`). Every integer in `(a, b)` divides
  `M = ∏_{d ∈ (a, b)} d > 0`, so the set has period `M` (`periodic_oneDivisorIn`), and a periodic
  set has density `count / M` (`ErdosSwarm.Erdos929.hasDensity_of_periodic`). Choosing these
  values gives a `δ` with `∀ a b, IsDelta₁ a b (δ a b)` (`delta`, `isDelta₁_delta`), so the
  hypothesis of the FC statement is not vacuous.
* **`δ 3` is not unimodular on `(4, ∞)`** (`not_unimodularOn_three`). By Cambie
  (`cambie_three`), `δ₁(3, 7) < δ₁(3, 6)` and `δ₁(3, 7) < δ₁(3, 8)`. A peak `M > 4` with
  `M ≥ 7` would make `δ 3` monotone on `(4, M] ∋ 6, 7`, so `δ₁(3, 6) ≤ δ₁(3, 7)`. A peak with
  `M ≤ 7` would make it antitone on `[M, ∞) ∋ 7, 8`, so `δ₁(3, 8) ≤ δ₁(3, 7)`.
-/

namespace ErdosSwarm.Erdos692

open _root_.Erdos692

/-- For all `a, b` the density `δ₁(a, b)` exists: the set is periodic modulo `∏_{d ∈ (a, b)} d`. -/
theorem exists_isDelta₁ (a b : ℕ) : ∃ d : ℝ, IsDelta₁ a b d := by
  set M := ∏ d ∈ Finset.Ioo a b, d
  have hM : 0 < M := Finset.prod_pos fun d hd => by
    have := (Finset.mem_Ioo.mp hd).1
    omega
  have hdvd : ∀ d ∈ Finset.Ioo a b, d ∣ M := fun d hd => Finset.dvd_prod_of_mem _ hd
  refine ⟨(Nat.count (OneDivisorIn a b) M : ℝ) / M, ?_⟩
  unfold IsDelta₁
  rw [exactlyOneDivisorIn_eq]
  exact ErdosSwarm.Erdos929.hasDensity_of_periodic hM (periodic_oneDivisorIn hdvd)

/-- A choice of the densities `δ₁(a, b)`. -/
noncomputable def delta (a b : ℕ) : ℝ := Classical.choose (exists_isDelta₁ a b)

theorem isDelta₁_delta (a b : ℕ) : IsDelta₁ a b (delta a b) :=
  Classical.choose_spec (exists_isDelta₁ a b)

/-- For every admissible `δ`, `m ↦ δ 3 m` is not unimodular on `(4, ∞)`. -/
theorem not_unimodularOn_three (δ : ℕ → ℕ → ℝ) (hδ : ∀ a b, IsDelta₁ a b (δ a b)) :
    ¬ UnimodularOn (δ 3) (3 + 1) := by
  obtain ⟨h76, h78⟩ := cambie_three δ hδ
  rintro ⟨M, hM, hmono, hanti⟩
  rcases le_or_gt 7 M with h7 | h7
  · have := hmono (a := 6) (b := 7) (by simp only [Set.mem_Ioc]; omega)
      (by simp only [Set.mem_Ioc]; omega) (by norm_num)
    linarith
  · have := hanti (a := 7) (b := 8) (by simp only [Set.mem_Ici]; omega)
      (by simp only [Set.mem_Ici]; omega) (by norm_num)
    linarith

/-- Erdős #692 (i): the densities `δ₁(n, m)` are not unimodular in `m > n + 1` for every `n`. -/
theorem parts_i : type_of% @_root_.Erdos692.erdos_692.parts.i := by
  intro h
  exact not_unimodularOn_three delta isDelta₁_delta (h delta isDelta₁_delta 3)

end ErdosSwarm.Erdos692
