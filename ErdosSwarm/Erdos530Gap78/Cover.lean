import ErdosSwarm.Erdos530Gap103.Assembly
import ErdosSwarm.Erdos530Gap78.Data

/-!
# The conditional `K = 7` cover for Erdős #530

Theorem 1 of `experiments/erdos530/upper-smaller-k2/NOTES.md` at `R = 32` follows from
three inputs for the new kernel. The incidence lemma supplies the outsiders and their
isometries. Summing the seed lower bound over these outsiders contradicts the combined
charging and energy bounds. The level-`⌈m^(1/8)⌉` refinement is applied to the one-step
extension containers from the fingerprint method of Phal and Gemini, §4 of
*An Upper Bound Below √N for Guaranteed Sidon Subsets of N-Element Sets*.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap
open Erdos530Gap103 (coord coord_iso coord_mem_Ioo iso isoR)

noncomputable section

set_option exponentiation.threshold 1024

/-- The charging, energy and seed estimates for the kernel with endpoint scores. -/
structure OutsiderInputs : Prop where
  charging {M : ℕ} {S B : Finset ℕ} {P : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
      (hS : S ⊆ host M) (hB : B ⊆ host M \ S) (hP : P ⊆ B ×ˢ S)
      (hD : ∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
      (hg : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
        ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
          (p'.1 : ℤ) = Erdos530Gap103.iso (g p.1) p.2 ∧
            (p'.2 : ℤ) = Erdos530Gap103.iso (g p.1) p.1) :
      ∑ x ∈ B, ∑ a ∈ S, score (Erdos530Gap103.coord M x) (Erdos530Gap103.coord M a)
          (Erdos530Gap103.coord M (Erdos530Gap103.iso (g x) a)) ≤
        missingWeight M S + kernel 0 * ((B ×ˢ S) \ P).card
  energy {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
      (hsid : IsSidon (S : Set ℕ)) :
      2 * missingWeight M S +
          ∑ a ∈ S, ∑ a' ∈ S, kernel (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a') ≤
        (M : ℝ) / 32 + S.card * kernel 0
  lower {ι : Type} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
      (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
      {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
      (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
      32 + 14 / 1000 <
        w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
          2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a))

/-- The inputs of the cover. -/
structure CoverInputs : Prop extends OutsiderInputs

/-- The upper bound in (2), summed over the `b` tested outsiders. Write `m = u^8` and
`w = 32/m`. The incidence estimate loses at most `183 u^15` terms of weight `W(0)`,
and the diagonal of the seed energy costs at most `m W(0)`. -/
private theorem score_sum_le {u n b E Q T D : ℝ}
    (hu : (2 : ℝ) ^ 30 ≤ u) (hn : n ≤ u ^ 8) (hb₀ : 0 ≤ b)
    (hb : sCoef ≤ b * (32 / u ^ 8)) (hD : D ≤ 183 * u ^ 15)
    (hbudget : 0 ≤ Q + kernel 0 * D) (hch : T ≤ Q + kernel 0 * D)
    (hen : 2 * Q + E ≤ (u ^ 8) ^ 2 / 32 + n * kernel 0) :
    b * ((32 / u ^ 8) ^ 2 * E) + 2 * sCoef * (32 / u ^ 8) * T ≤
      b * (32 + 14 / 1000) := by
  let w := 32 / u ^ 8
  have hu₁ : 1 ≤ u := le_trans (by norm_num) hu
  have hu₀ : 0 < u := zero_lt_one.trans_le hu₁
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hs : 0 ≤ sCoef := by norm_num [sCoef]
  have hscale : w ^ 2 * ((u ^ 8) ^ 2 / 32) = 32 := by
    dsimp [w]; field_simp
  have herr : w ^ 2 * (n * kernel 0 + 2 * (kernel 0 * D)) ≤ 14 / 1000 := by
    have hn' : n ≤ u ^ 15 := hn.trans (pow_le_pow_right₀ hu₁ (by decide : 8 ≤ 15))
    rw [show kernel 0 = 367 / 50 by norm_num [kernel]]
    calc w ^ 2 * (n * (367 / 50) + 2 * (367 / 50 * D)) ≤
          w ^ 2 * (u ^ 15 * (367 / 50) + 2 * (367 / 50 * (183 * u ^ 15))) := by gcongr
      _ = (1024 * 367 * (367 / 50)) / u := by dsimp [w]; field_simp; ring
      _ ≤ (1024 * 367 * (367 / 50)) / 2 ^ 30 := by gcongr
      _ ≤ _ := by norm_num
  have henergy : E + 2 * (Q + kernel 0 * D) ≤
      (u ^ 8) ^ 2 / 32 + (n * kernel 0 + 2 * (kernel 0 * D)) := by linarith only [hen]
  calc b * (w ^ 2 * E) + 2 * sCoef * w * T ≤
        b * (w ^ 2 * E) + 2 * sCoef * w * (Q + kernel 0 * D) := by gcongr
    _ ≤ b * (w ^ 2 * E) + 2 * (b * w) * w * (Q + kernel 0 * D) := by gcongr
    _ = b * (w ^ 2 * (E + 2 * (Q + kernel 0 * D))) := by ring
    _ ≤ b * (w ^ 2 * ((u ^ 8) ^ 2 / 32 + (n * kernel 0 + 2 * (kernel 0 * D)))) := by
      gcongr
    _ = b * (32 + w ^ 2 * (n * kernel 0 + 2 * (kernel 0 * D))) := by rw [mul_add, hscale]
    _ ≤ _ := by gcongr

/-- For an independent Sidon seed of size at least `(1−τ)m − 160m^(7/8)`, the charging,
energy and seed estimates imply that fewer than `(s + ε)τm` live vertices are outsiders. -/
theorem few_outsiders_of_inputs (inputs : OutsiderInputs)
    {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) (hU : U ⊆ host M) (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ))
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      101 / 20 * Real.sqrt M ^ (9 / 8 : ℝ))
    (hquads : ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      5 * (101 / 100) ^ 3 * Real.sqrt M ^ (11 / 8 : ℝ))
    (hle : (S.card : ℝ) ≤ Real.sqrt M)
    (hge : (1 - tau) * Real.sqrt M - 160 * Real.sqrt M ^ (7 / 8 : ℝ) ≤ S.card) :
    ((U \ S).card : ℝ) < (sCoef + eps) * tau * Real.sqrt M := by
  classical
  by_contra! hmany
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  let u := Real.sqrt M ^ (1 / 8 : ℝ)
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu8 : Real.sqrt M = u ^ 8 := by
    rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hu : (2 : ℝ) ^ 30 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [← hu8]
    exact le_trans (by norm_num) hm
  obtain ⟨B₀, hB₀, hcap, hsample⟩ := Erdos530Gap103.outsider_samples (s := sCoef) hm
    (by norm_num [sCoef]) (by norm_num [sCoef]) hmany
  obtain ⟨Z, hZ, hZcard, hrest⟩ := Erdos530Gap103.incidence hm hU hSU hsid hind
    hedges hquads hle hB₀ hcap
  obtain ⟨B, hBsub, hBcard⟩ := hsample Z hZ hZcard
  obtain ⟨P, g, hP, hdisc, hD, hg⟩ := hrest B hBsub
  have hBU : B ⊆ U \ S := (hBsub.trans sdiff_subset).trans hB₀
  have hB : B ⊆ host M \ S := fun x hx =>
    mem_sdiff.mpr ⟨hU (mem_sdiff.mp (hBU hx)).1, (mem_sdiff.mp (hBU hx)).2⟩
  have hS := hSU.trans hU

  -- Keep the supplied isometry at repeated distances and use the identity elsewhere.
  let paired (x : ℕ) : Prop := ∃ p ∈ P, p.1 = x ∧ ∃ p' ∈ P, p ≠ p' ∧
    ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs
  let g' (x : ℕ) : Bool × ℤ := if paired x then g x else (false, 0)
  have hch := inputs.charging (g := g') hS hB hP hD (by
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

  have h78 : Real.sqrt M ^ (7 / 8 : ℝ) = u ^ 7 := by
    rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  rw [h78] at hge
  have hmass := Erdos530Gap103.seed_mass_ge hu hu8 hge
  let w := 32 / Real.sqrt M
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hlower (x : ℕ) (hx : x ∈ B) : (32 + 14 / 1000 : ℝ) <
      w ^ 2 * (∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a')) +
        2 * sCoef * w * ∑ a ∈ S, score (coord M x) (coord M a) (coord M (iso (g' x) a)) := by
    have h := inputs.lower S (fun a : ℕ => coord M a) hw (fun _ ha => coord_mem_Ioo (hS ha))
      hmass (coord_mem_Ioo (mem_sdiff.mp (hB hx)).1) (g' x).1
      (if (g' x).1 then 32 * (((g' x).2 : ℝ) - 1) / M else 32 * ((g' x).2 : ℝ) / M)
      (by rw [coord_iso]; exact hcenter x hx)
    simpa only [coord_iso] using h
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
  have h158 : Real.sqrt M ^ (15 / 8 : ℝ) = u ^ 15 := by
    rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  rw [h158] at hdisc
  have hen := inputs.energy hM hS hsid
  rw [← Real.sq_sqrt (Nat.cast_nonneg M)] at hen
  have hW (z : ℝ) : 0 ≤ kernel z := by unfold kernel; positivity
  have hbudget : 0 ≤ missingWeight M S + kernel 0 * (((B ×ˢ S) \ P).card : ℝ) :=
    add_nonneg (sum_nonneg fun d _ => hW _) (mul_nonneg (hW 0) (Nat.cast_nonneg _))
  dsimp only [w] at hb hsum
  rw [hu8] at hb hsum hle hen
  exact hsum.not_ge (score_sum_le hu hle (Nat.cast_nonneg _) hb hdisc hbudget hch hen)

/-- The conditional cover in Theorem 1 at `R = 32`. Each container has at most
`(1 + 7τ)m` points, and the count is the same as for the initial level-`⌈m^(1/8)⌉` cover. -/
theorem cover_7_of_inputs (inputs : CoverInputs) {M : ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) :
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤
        Real.exp (coverLog M tau + Erdos530Gap103.recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C := by
  refine Erdos530Gap103.cover_of_outsider_bound
    (@Erdos530Gap103.exceptional_card_32) Erdos530Gap103.leaf_census (@Erdos530Gap103.leaf_count)
    (b := (sCoef + eps) * tau * Real.sqrt M) ?_ ?_ hm
  · intro U S G
    exact few_outsiders_of_inputs inputs.toOutsiderInputs (U := U) (S := S) (G := G) hm
  · norm_num [K, sCoef, eps, tau, Erdos530Gap103.tau]
    linarith only [hm]

end

end ErdosSwarm.Erdos530Gap78
