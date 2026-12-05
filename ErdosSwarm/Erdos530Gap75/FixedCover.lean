import ErdosSwarm.Erdos530Gap75.Cover
import ErdosSwarm.Erdos530Gap75.FixedLevel

/-!
# The fixed-level cover of Erdős #530 at `m ≥ 2^256` from its three inputs

Step 4 and Theorem 1 of `experiments/erdos530/upper-fixed-level/NOTES.md` (F2 and F5 of its
§6). `few_outsiders_fixed` is `few_outsiders_of_inputs` of `Cover.lean` with the
square-root-scale incidence lemma `incidence_sqrt` in place of `Erdos530Gap103.incidence`:
on the live set of a level-`2^48` refinement of a container with at most `5m` points, an
independent Sidon seed of size at least `(1 − τ − 90/2^48)m` has fewer than `(s + ε)τm`
outsiders. The discard count is at most `2^62·m^(3/2)`, so the score error is
`1024·W(0)·(1 + 2^63)/m^(1/2) < 2/1000` already at `m = 2^256`.

`fixed_level_cover` combines this with `cover_of_outsider_bound48` and `fixed_count_le` of
`FixedLevel.lean` and gives `Cover75At512` from the charging lemma, the missing-energy
bound and the seed lower bound, which are **hypotheses** here; `Main512.lean` supplies them.
-/

namespace ErdosSwarm.Erdos530Gap75.FixedLevel

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau iso adjacentPairs edgeFreeQuadruples)

set_option exponentiation.threshold 1024

open ErdosSwarm.Erdos530Gap103 (coord coord_iso coord_mem_Ioo isoR)

noncomputable section

/-- The upper bound in step 4 of the note, summed over the `b` tested outsiders. Write
`m = r²` and `w = 32/m`. The discard loses at most `2^62·r³` terms of weight `W(0)`, and the
diagonal of the seed energy costs at most `m·W(0)`; the error is
`1024·W(0)·(1 + 2^63)/r ≤ 2/1000` for `r ≥ 2^128`. -/
private theorem score_sum_le {r n b E Q T D : ℝ}
    (hr : (2 : ℝ) ^ 128 ≤ r) (hn : n ≤ r ^ 2) (hb₀ : 0 ≤ b)
    (hb : sCoef ≤ b * (32 / r ^ 2)) (hD : D ≤ 2 ^ 62 * r ^ 3)
    (hbudget : 0 ≤ Q + kernel 0 * D) (hch : T ≤ Q + kernel 0 * D)
    (hen : 2 * Q + E ≤ (r ^ 2) ^ 2 / 32 + n * kernel 0) :
    b * ((32 / r ^ 2) ^ 2 * E) + 2 * sCoef * (32 / r ^ 2) * T ≤
      b * (32 + 2 / 1000) := by
  let w := 32 / r ^ 2
  have hr₁ : 1 ≤ r := le_trans (by norm_num) hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hs : 0 ≤ sCoef := by norm_num [sCoef]
  have hscale : w ^ 2 * ((r ^ 2) ^ 2 / 32) = 32 := by
    dsimp [w]; field_simp
  have herr : w ^ 2 * (n * kernel 0 + 2 * (kernel 0 * D)) ≤ 2 / 1000 := by
    have hn' : n ≤ r ^ 3 := hn.trans (pow_le_pow_right₀ hr₁ (by decide : 2 ≤ 3))
    rw [kernel_zero]
    calc w ^ 2 * (n * (2929 / 700) + 2 * (2929 / 700 * D)) ≤
          w ^ 2 * (r ^ 3 * (2929 / 700) + 2 * (2929 / 700 * (2 ^ 62 * r ^ 3))) := by gcongr
      _ = (1024 * (1 + 2 ^ 63) * (2929 / 700)) / r := by dsimp [w]; field_simp; ring
      _ ≤ (1024 * (1 + 2 ^ 63) * (2929 / 700)) / 2 ^ 128 := by gcongr
      _ ≤ _ := by norm_num
  have henergy : E + 2 * (Q + kernel 0 * D) ≤
      (r ^ 2) ^ 2 / 32 + (n * kernel 0 + 2 * (kernel 0 * D)) := by linarith only [hen]
  calc b * (w ^ 2 * E) + 2 * sCoef * w * T ≤
        b * (w ^ 2 * E) + 2 * sCoef * w * (Q + kernel 0 * D) := by gcongr
    _ ≤ b * (w ^ 2 * E) + 2 * (b * w) * w * (Q + kernel 0 * D) := by gcongr
    _ = b * (w ^ 2 * (E + 2 * (Q + kernel 0 * D))) := by ring
    _ ≤ b * (w ^ 2 * ((r ^ 2) ^ 2 / 32 + (n * kernel 0 + 2 * (kernel 0 * D)))) := by
      gcongr
    _ = b * (32 + w ^ 2 * (n * kernel 0 + 2 * (kernel 0 * D))) := by rw [mul_add, hscale]
    _ ≤ _ := by gcongr

/-- **F2.** The outsider bound (NOTES §2 step 4): `few_outsiders_of_inputs` of `Cover.lean`
with `incidence_sqrt` in place of `Erdos530Gap103.incidence`. On the live set of a
level-`2^48` refinement, an independent Sidon seed of size at least `(1 − τ − 90/2^48)m`
has fewer than `(s + ε)τm` outsiders. -/
theorem few_outsiders_fixed {A : Allocation} (hcharge : Charging A) (henergy : MissingEnergy)
    (hlow : SeedLower A) {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    OutsiderBound48 M ((sCoef + eps) * tau * Real.sqrt M) := by
  intro U S G hU hSU hsid hind hedges hquads hle hge
  classical
  by_contra! hmany
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  let r := Real.sqrt (Real.sqrt M)
  have hr2 : Real.sqrt M = r ^ 2 := (Real.sq_sqrt hm₀.le).symm
  have hr : (2 : ℝ) ^ 128 ≤ r := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hm)
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) hr
  obtain ⟨B₀, hB₀, hcap, hsample⟩ := Erdos530Gap103.outsider_samples (s := sCoef)
    (le_trans (by norm_num) hm) (by norm_num [sCoef]) (by norm_num [sCoef]) hmany
  obtain ⟨Z, hZ, hZcard, hrest⟩ := incidence_sqrt hSU hsid hind hle hB₀ hcap
  obtain ⟨B, hBsub, hBcard⟩ := hsample Z hZ (hZcard.trans (by linarith only [hm₀]))
  obtain ⟨P, g, hP, hdisc, hD, hg⟩ := hrest B hBsub
  have hBU : B ⊆ U \ S := (hBsub.trans sdiff_subset).trans hB₀
  have hB : B ⊆ host M \ S := fun x hx =>
    mem_sdiff.mpr ⟨hU (mem_sdiff.mp (hBU hx)).1, (mem_sdiff.mp (hBU hx)).2⟩
  have hS := hSU.trans hU

  -- Keep the supplied isometry at repeated distances and use the identity elsewhere.
  let paired (x : ℕ) : Prop := ∃ p ∈ P, p.1 = x ∧ ∃ p' ∈ P, p ≠ p' ∧
    ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs
  let g' (x : ℕ) : Bool × ℤ := if paired x then g x else (false, 0)
  have hch := hcharge (g := g') hS hB hP hD (by
    intro p hp p' hp' hne he
    have h : paired p.1 := ⟨p, hp, rfl, p', hp', hne, he⟩
    simpa only [g', if_pos h] using hg p hp p' hp' hne he)
  have hcenter (x : ℕ) (hx : x ∈ B) : coord M (iso (g' x) x) ∈ Set.Icc (0 : ℝ) 32 := by
    by_cases h : paired x
    · simp only [g', if_pos h]
      obtain ⟨p, hp, rfl, p', hp', hne, he⟩ := h
      rw [← (hg p hp p' hp' hne he).2]
      exact Set.Ioo_subset_Icc_self (coord_mem_Ioo (hS (mem_product.mp (hP hp')).2))
    · simpa [g', h, iso] using
        Set.Ioo_subset_Icc_self (coord_mem_Ioo (mem_sdiff.mp (hB hx)).1)

  let w := 32 / Real.sqrt M
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmass : 31 - 1 / 10 ^ 5 ≤ (S.card : ℝ) * w := by
    dsimp only [w]
    rw [← mul_div_assoc, le_div_iff₀ hm₀]
    norm_num [tau, Erdos530Gap103.tau] at hge
    linarith only [hge, hm₀]
  have hlower (x : ℕ) (hx : x ∈ B) : (32 + 2 / 1000 : ℝ) <
      w ^ 2 * (∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a')) +
        2 * sCoef * w * ∑ a ∈ S, score A (coord M x) (coord M a) (g' x).1
          (isoShift M (g' x)) :=
    hlow S (fun a : ℕ => coord M a) hw (fun _ ha => coord_mem_Ioo (hS ha))
      hmass (coord_mem_Ioo (mem_sdiff.mp (hB hx)).1) (g' x).1 (isoShift M (g' x))
      (by unfold isoShift; rw [coord_iso]; exact hcenter x hx)
  have hBne : B.Nonempty := by
    apply card_pos.mp
    rw [hBcard]
    exact Nat.ceil_pos.mpr (mul_pos (by norm_num [sCoef, tau, Erdos530Gap103.tau]) hm₀)
  have hsum := sum_lt_sum_of_nonempty hBne hlower
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum

  have hb : sCoef ≤ (B.card : ℝ) * w := by
    rw [hBcard, ← mul_div_assoc, le_div_iff₀ hm₀]
    have h := Nat.le_ceil (sCoef * tau * Real.sqrt M)
    simp only [tau, Erdos530Gap103.tau] at h ⊢
    linarith only [h]
  -- The discard count: `D ≤ 2^62·r³` from the census of the level-`2^48` leaf.
  have hdisc' : (((B ×ˢ S) \ P).card : ℝ) ≤ 2 ^ 62 * r ^ 3 := by
    change _ ≤ (13 / 2 + 2000 * r) * _ + 48 * _ + 2 * (Real.sqrt M * r) + 2 / 3 * Real.sqrt M
      at hdisc
    rw [hr2] at hdisc hedges hquads
    have h1 : (13 / 2 + 2000 * r) * ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
        (13 / 2 + 2000 * r) * (5 * 2 ^ 48 * r ^ 2) := by gcongr
    have h2 : r ^ 2 * 2 ^ 128 ≤ r ^ 3 := by
      calc r ^ 2 * 2 ^ 128 ≤ r ^ 2 * r := by gcongr
        _ = r ^ 3 := by ring
    linarith only [hdisc, h1, hquads, h2]
  have hen := henergy hM hS hsid
  rw [← Real.sq_sqrt (Nat.cast_nonneg M)] at hen
  have hW (z : ℝ) : 0 ≤ kernel z := kernel_nonneg z
  have hbudget : 0 ≤ missingWeight M S + kernel 0 * (((B ×ˢ S) \ P).card : ℝ) :=
    add_nonneg (sum_nonneg fun d _ => hW _) (mul_nonneg (hW 0) (Nat.cast_nonneg _))
  dsimp only [w] at hb hsum
  rw [hr2] at hb hsum hle hen
  exact hsum.not_ge (score_sum_le hr hle (Nat.cast_nonneg _) hb hdisc' hbudget hch hen)

/-- **F5.** Theorem 1 of `experiments/erdos530/upper-fixed-level/NOTES.md`: the cover at
`m ≥ 2^256` from the three inputs of the final pass, by one refinement at the level `2^48`. -/
theorem fixed_level_cover {P : Allocation} (hch : Charging P) (hen : MissingEnergy)
    (hlow : SeedLower P) : Cover75At512 := by
  intro M hm
  obtain ⟨𝒞, hcount, hsize, hcover⟩ := cover_of_outsider_bound48
    (few_outsiders_fixed hch hen hlow hm)
    (width := (1 + K * tau) * Real.sqrt M) (by
      norm_num [K, sCoef, eps, tau, Erdos530Gap103.tau]
      linarith only [hm]) hm
  exact ⟨𝒞, hcount.trans (Real.exp_le_exp.mpr (fixed_count_le hm)), hsize, hcover⟩

end

end ErdosSwarm.Erdos530Gap75.FixedLevel
