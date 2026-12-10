import ErdosSwarm.Erdos28AbelResidues
import ErdosSwarm.Erdos28LaplaceIntervals

/-!
# Counting a basis in intervals and residue classes

Along cutoffs `X` with first representation moment at most `2X + K√X`,
the residue-class Laplace limits determine the ordinary counts in every
fixed interval on scale `L`, where `√X / L → 0` and `L / X → 0`.
The upper endpoint of such an interval eventually lies below `⌊X/2⌋`,
so the resulting count involves only the basis, the interval and the class.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Filter Finset Real
open scoped Classical Pointwise Topology

/-- Elements of `A` in residue class `b` modulo `q` in the half-open interval
with real endpoints `s` and `t`. -/
noncomputable def residueInterval (A : Set ℕ) (q b : ℕ) (s t : ℝ) : Finset ℕ :=
  (Ico ⌈s⌉₊ ⌈t⌉₊).filter fun a => a ∈ A ∧ a % q = b

private lemma eventually_ceil_le_half {X : ℕ → ℕ} {L : ℕ → ℝ}
    (hX : Tendsto X atTop atTop) (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))
    (v : ℝ) : ∀ᶠ j in atTop, ⌈v * L j⌉₊ ≤ X j / 2 := by
  have h : Tendsto (fun j => v * (L j / (X j : ℝ))) atTop (𝓝 0) := by
    simpa using hlarge.const_mul v
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 3 by norm_num),
    hX.eventually_ge_atTop 3] with j hj hXj
  have hpos : 0 < (X j : ℝ) := by exact_mod_cast (show 0 < X j by omega)
  rw [← mul_div_assoc, div_lt_iff₀ hpos] at hj
  have hhalf : (X j : ℝ) ≤ (X j / 2 : ℕ) * (3 : ℝ) := by
    exact_mod_cast (show X j ≤ X j / 2 * 3 by omega)
  exact Nat.ceil_le.mpr (by linarith)

variable (A : Set ℕ) (hA : (A + A)ᶜ.Finite) {X : ℕ → ℕ} {L : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hX : Tendsto X atTop atTop)
    (hlow : ∀ᶠ j in atTop, ((∑ s ∈ range (X j), sumRep A s : ℕ) : ℝ) ≤
      2 * X j + K * √(X j))
    (hL : ∀ j, 0 < L j) (hsmall : Tendsto (fun j => √(X j) / L j) atTop (𝓝 0))
    (hlarge : Tendsto (fun j => L j / (X j : ℝ)) atTop (𝓝 0))
    {q b : ℕ} (hq : 0 < q) (hb : b < q) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)

include hA hK hX hlow hL hsmall hlarge hq hb hu huv

/-- On every intermediate scale, the unweighted count in each fixed class
has the square-root interval profile, including intervals starting at zero. -/
theorem tendsto_residueInterval_card :
    Tendsto (fun j => ((residueInterval A q b (u * L j) (v * L j)).card : ℝ) / √(L j))
      atTop (𝓝 ((2 * √2 / (q * √π)) * (√v - √u))) := by
  let S (j : ℕ) := (range (X j / 2)).filter (fun a => a ∈ A ∧ a % q = b)
  let C : ℝ := √2 / q
  have rates (k : ℕ) (hk : 0 < k) :
      Tendsto (fun j => ∑ a ∈ S j, (1 / √(L j)) * exp (-(k : ℝ) * ((a : ℝ) / L j)))
        atTop (𝓝 (C / √k)) := by
    have ht : 0 < (k : ℝ) := by exact_mod_cast hk
    have h := tendsto_laplace_residue A hA hK hX hlow hL hsmall hlarge hq hb ht
    rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 2), div_right_comm] at h
    apply h.congr
    intro j
    dsimp only [S]
    rw [← mul_sum]
    simp_rw [← mul_div_assoc]
    ring
  have h := tendsto_Ico_sum_of_laplace_sqrt S (fun j _ => 1 / √(L j))
    (fun j (a : ℕ) => (a : ℝ) / L j) (fun _ _ _ => by positivity)
    (fun j a _ => div_nonneg a.cast_nonneg (hL j).le) (C := C)
    (by dsimp [C]; positivity) rates hu huv
  rw [show 2 * C / √π = 2 * √2 / (q * √π) by dsimp [C]; ring] at h
  apply h.congr'
  filter_upwards [eventually_ceil_le_half hX hlarge v] with j hcut
  have hset : (S j).filter (fun a : ℕ => u ≤ (a : ℝ) / L j ∧ (a : ℝ) / L j < v) =
      residueInterval A q b (u * L j) (v * L j) := by
    ext a
    simp only [S, residueInterval, mem_filter, mem_range, mem_Ico, le_div_iff₀ (hL j),
      div_lt_iff₀ (hL j), ← Nat.ceil_le, ← Nat.lt_ceil]
    exact ⟨fun ⟨⟨_, ha⟩, hab⟩ => ⟨hab, ha⟩,
      fun ⟨hab, ha⟩ => ⟨⟨hab.2.trans_le hcut, ha⟩, hab⟩⟩
  rw [hset, sum_const, nsmul_eq_mul]
  ring

/-- Within any such nondegenerate interval, the fraction of basis elements
in a specified residue class tends to the reciprocal of the modulus. -/
theorem tendsto_residueInterval_proportion :
    Tendsto (fun j => ((residueInterval A q b (u * L j) (v * L j)).card : ℝ) /
      ((Ico ⌈u * L j⌉₊ ⌈v * L j⌉₊).filter (· ∈ A)).card) atTop (𝓝 (1 / (q : ℝ))) := by
  have hn := tendsto_residueInterval_card A hA hK hX hlow hL hsmall hlarge hq hb hu huv
  have hd := tendsto_residueInterval_card A hA hK hX hlow hL hsmall hlarge
    (q := 1) (b := 0) (by decide) (by decide) hu huv
  simp only [residueInterval, Nat.mod_one, and_true, Nat.cast_one, one_mul] at hd
  have hdiff : 0 < √v - √u := sub_pos.mpr (sqrt_lt_sqrt hu huv)
  have hpi : 0 < √π := sqrt_pos.mpr pi_pos
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := hn.div hd (by positivity)
  have coeff : (2 * √2 / (q * √π) * (√v - √u)) / (2 * √2 / √π * (√v - √u)) =
      1 / (q : ℝ) := by
    field_simp
  rw [coeff] at h
  exact h.congr fun j => div_div_div_cancel_right₀ (sqrt_pos.mpr (hL j)).ne' _ _

end ErdosSwarm.Erdos28
