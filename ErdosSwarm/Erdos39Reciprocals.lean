import ErdosSwarm.Erdos329
import Mathlib.Analysis.PSeries
import Mathlib.Order.OrderIsoNat

/-!
# Erdős #39: the reciprocals of a Sidon set have a finite sum

For a Sidon set `A ⊆ ℕ`, `∑_{a ∈ A} 1/a` converges. Listing an infinite `A` increasingly as
`e 0 < e 1 < …`, the `k + 1` positive elements `e 1, …, e (k + 1)` lie in `[1, e (k + 1)]`, so the
counting bound `Erdos329.sidon_card_sq` gives `(k + 1)² ≤ 4 · e (k + 1)`, and the series is
dominated by `4 · ∑ 1/(k + 1)²`. (If `0 ∈ A`, its term is `0⁻¹ = 0` in Lean.)
-/

namespace ErdosSwarm.Erdos39

theorem summable_inv_of_isSidon {A : Set ℕ} (hA : IsSidon A) :
    Summable fun a : A => ((a : ℕ) : ℝ)⁻¹ := by
  classical
  rcases A.finite_or_infinite with hfin | hinf
  · have := hfin.to_subtype
    exact Summable.of_finite
  have : Infinite A := hinf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat A
  have key : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 4 * ((e (k + 1) : ℕ) : ℝ) := by
    intro k
    let F : Finset ℕ := (Finset.range (k + 1)).image fun i => (e (i + 1) : ℕ)
    have hinj : Function.Injective fun i => (e (i + 1) : ℕ) := fun i j h => by
      have := e.injective (Subtype.ext h)
      omega
    have hcard : F.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hFS : IsSidon (F : Set ℕ) := Set.IsSidon.subset hA <| by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (e (i + 1)).2
    have hFN : ∀ x ∈ F, x ∈ Finset.Icc 1 (e (k + 1) : ℕ) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hi
      have h0 : (e 0 : ℕ) < e (i + 1) := e.strictMono (Nat.succ_pos i)
      have h1 : (e (i + 1) : ℕ) ≤ e (k + 1) := e.monotone (by omega)
      exact Finset.mem_Icc.mpr ⟨by omega, h1⟩
    have h := Erdos329.sidon_card_sq hFS hFN
    rw [hcard] at h
    have h' : ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ 2 * (2 * ((e (k + 1) : ℕ) : ℝ)) := by
      exact_mod_cast h
    linarith
  have h2 : Summable fun k : ℕ => 4 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    exact (h.mul_left 4).congr fun k => by push_cast; rfl
  have hs : Summable fun k : ℕ => ((e (k + 1) : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hek : (0 : ℝ) < ((e (k + 1) : ℕ) : ℝ) := by nlinarith [key k]
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hek, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    nlinarith [key k]
  have hall : Summable fun k : ℕ => ((e k : ℕ) : ℝ)⁻¹ :=
    (summable_nat_add_iff 1).mp hs
  exact (e.toEquiv.summable_iff (f := fun a : A => ((a : ℕ) : ℝ)⁻¹)).mp hall

end ErdosSwarm.Erdos39
