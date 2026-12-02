import ErdosSwarm.Erdos30CyclicGap
import ErdosSwarm.Erdos30Lower

/-!
# A strict subsequence lower bound for the Sidon extremal function

Cutting Ruzsa's cyclic Sidon set at its largest gap gives a Sidon subset of
`[1, k² - k/2]` of size `k = p - 1` for every prime `p`. Along the odd primes,
these lengths witness `h N > √N + 1/4`.
The construction is Ruzsa's Theorem 4.4 in *Solving a linear equation in a set of
integers I*, formalized in `ErdosSwarm.Erdos530.exists_ruzsa_sidon`.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter ErdosSwarm.Erdos530

local notation "h" => _root_.Erdos30.h

/-- Lift a translated cyclic Sidon set with representatives below `L` into `[1, L]`. -/
private theorem card_le_h_of_translate_val_lt {m L : ℕ} [NeZero m] (S : Finset (ZMod m))
    (hS : IsSidon (S : Set (ZMod m))) (t : ZMod m) (hval : ∀ x ∈ S, (x + t).val < L) :
    S.card ≤ h L := by
  classical
  let U := S.image (fun x => t + 1 + x)
  let repr (x : ZMod m) : ℕ := (x - 1).val + 1
  have hsection (x : ZMod m) : (repr x : ZMod m) = x := by simp [repr]
  have hU : IsSidon (U : Set (ZMod m)) := by
    simp only [U, coe_image]
    exact isSidon_image_add_left (t + 1) hS
  have hsidon : IsSidon (U.image repr : Set ℕ) := by
    rw [coe_image]
    exact isSidon_image_of_section (Nat.castAddMonoidHom (ZMod m)) repr
      (fun x _ => hsection x) hU
  have hinterval : U.image repr ⊆ Icc 1 L := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    have heq : t + 1 + x - 1 = x + t := by abel
    simpa only [mem_Icc, repr, heq] using
      And.intro (Nat.le_add_left 1 (x + t).val) (Nat.succ_le_of_lt (hval x hx))
  simpa only [U, card_image_of_injective _ (Function.LeftInverse.injective hsection),
    card_image_of_injective _ (add_right_injective (t + 1))] using card_le_h hsidon hinterval

/-- A prime `p` gives `p - 1` Sidon points in an interval of length
`(p - 1)² - (p - 1)/2` by cutting Ruzsa's set at its largest cyclic gap. -/
theorem pred_prime_le_h_sq_sub_half (p : ℕ) (hp : p.Prime) :
    p - 1 ≤ h ((p - 1) ^ 2 - (p - 1) / 2) := by
  by_cases hp2 : p = 2
  · subst p
    change 1 ≤ h 1
    rw [h_one]
  set k := p - 1 with hk
  have hk2 : 2 ≤ k := by
    have := hp.two_le
    omega
  have hkpos : 0 < k := by omega
  have hpk : p = k + 1 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p * k) := ⟨(Nat.mul_pos hp.pos hkpos).ne'⟩
  obtain ⟨S, hcard, hS⟩ := exists_ruzsa_sidon (p := p)
  change S.card = k at hcard
  obtain ⟨t, L, hLm, hval, hgap⟩ :=
    exists_translate_val_lt_of_isSidon (m := p * k) S hS (by rwa [hcard])
  rw [hcard] at hgap
  -- Cancel the set size from the gap estimate, then round up to an integer gap.
  have htwice : 2 * p + (k - 1) ≤ 2 * (p * k + 1 - L) := by
    apply Nat.le_of_mul_le_mul_right _ hkpos
    simpa only [add_mul, mul_add, mul_comm, mul_left_comm, mul_assoc] using hgap
  have hround : p + k / 2 ≤ p * k + 1 - L := by omega
  have hm : p * k = k ^ 2 + k := by
    rw [hpk]
    ring
  have hL : L ≤ k ^ 2 - k / 2 := by omega
  calc
    k = S.card := hcard.symm
    _ ≤ h L := card_le_h_of_translate_val_lt S hS t hval
    _ ≤ _ := h_mono hL

/-- For infinitely many interval lengths, the largest Sidon subset has size strictly
greater than `√N + 1/4`. Take `N = k² - k/2` with `k = p - 1` even. -/
theorem frequently_sqrt_add_quarter_lt_h :
    ∃ᶠ N : ℕ in atTop, Real.sqrt N + 1 / 4 < (h N : ℝ) := by
  rw [frequently_atTop]
  intro M
  obtain ⟨p, hMp, hp⟩ := Nat.exists_infinite_primes (M + 3)
  set k := p - 1 with hk
  have hk2 : 2 ≤ k := by omega
  have hsq : 2 * k ≤ k ^ 2 := by simpa only [sq] using Nat.mul_le_mul_right k hk2
  refine ⟨k ^ 2 - k / 2, by omega, ?_⟩
  have hbound : (k : ℝ) ≤ h (k ^ 2 - k / 2) := by
    exact_mod_cast pred_prime_le_h_sq_sub_half p hp
  apply lt_of_lt_of_le _ hbound
  rw [← lt_sub_iff_add_lt]
  have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  apply (Real.sqrt_lt' (by linarith : 0 < (k : ℝ) - 1 / 4)).2
  obtain ⟨q, hq⟩ := hp.even_sub_one (by omega)
  have hhalf : (k / 2 : ℕ) * 2 = k := by omega
  have hhalfReal : ((k / 2 : ℕ) : ℝ) * 2 = k := by exact_mod_cast hhalf
  rw [Nat.cast_sub (by omega), Nat.cast_pow]
  nlinarith only [hhalfReal]

end ErdosSwarm.Erdos30
