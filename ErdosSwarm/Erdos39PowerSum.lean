import ErdosSwarm.Erdos329
import Mathlib.Analysis.PSeries
import Mathlib.Order.OrderIsoNat

/-!
# Erdős #39: the exponent of convergence of a Sidon set is at most `1/2`

For a Sidon set `A ⊆ ℕ` and `s > 1/2`, `∑_{a ∈ A} a^(-s)` converges. Listing an infinite `A`
increasingly as `e 0 < e 1 < …`, the `k + 1` positive elements `e 1, …, e (k + 1)` lie in
`[1, e (k + 1)]`, so the counting bound `Erdos329.sidon_card_sq` gives `(k + 1)² ≤ 4 · e (k + 1)`,
and the series is dominated by `4^s · ∑ (k + 1)^(-2s)`, where `2s > 1`.
-/

namespace ErdosSwarm.Erdos39

theorem summable_rpow_neg_of_isSidon {A : Set ℕ} (hA : IsSidon A) {s : ℝ} (hs : 1 / 2 < s) :
    Summable fun a : A => ((a : ℕ) : ℝ) ^ (-s) := by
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
  have h2 : Summable fun k : ℕ => (4 : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-(2 * s)) :=
    ((summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith : -(2 * s) < -1))).mul_left _
  have h3 : Summable fun k : ℕ => ((e (k + 1) : ℕ) : ℝ) ^ (-s) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hle : (4 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((e (k + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_two]
      nlinarith [key k]
    calc ((e (k + 1) : ℕ) : ℝ) ^ (-s)
        ≤ ((4 : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ)) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
      _ = (4 : ℝ) ^ s * ((k + 1 : ℕ) : ℝ) ^ (-(2 * s)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk.le,
            Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, mul_neg]
  have hall : Summable fun k : ℕ => ((e k : ℕ) : ℝ) ^ (-s) :=
    (summable_nat_add_iff 1).mp h3
  exact (e.toEquiv.summable_iff (f := fun a : A => ((a : ℕ) : ℝ) ^ (-s))).mp hall

end ErdosSwarm.Erdos39
