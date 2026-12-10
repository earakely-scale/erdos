import ErdosSwarm.Erdos530Gap94.AlphaUpper
import ErdosSwarm.Erdos530Gap94.Transfer
import ErdosSwarm.Erdos530Gap96.CommonHits
import ErdosSwarm.Erdos530Gap96.Discard
import ErdosSwarm.Erdos530Gap96.HeavyPacking
import ErdosSwarm.Erdos530Gap96.RepBounds
import ErdosSwarm.Erdos530Gap103.IncidenceList

/-!
# The packed endpoint score for the 47/50 bound in Erdős #530

Brief W2 of `PLAN.md`, from `experiments/erdos530/upper-slope/NOTES.md` §5 (11).
`mapped_packing` (P1, moved here unchanged from `Plan.lean`) gives the partner maps
and bounds the discarded incidences by `loss`. The endpoint transfer `TransferBudget`
(E1) turns them into the score bound `R + (R/m)² W(0) (2D + 2X + |S|)`, where `D`
counts the discarded incidences and `X = excessBound M S` the repeated seed distances.

At the last level `L = ⌈3w²/2⌉ ≤ 2w²` with cap `4m`, the terminal census (F3) gives
`Q₄ ≤ 4mL³ ≤ 32w²²` and `P² ≤ 39(4m)³L`, so `P ≤ 80w²⁵`. The local representation bound
(F2) gives `J = 3L² ≤ 12w⁴`, and `H = w¹²`. Gap96's comparison gives
`X ≤ |S| + 3Q₄ ≤ 128w²²`. With `m = w¹⁶`, `|S| ≤ 2m` and `|B| R ≤ 2m`, the five summands
of `incidenceError` come out exactly. The three powers of `R` stay separate.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves)
open ErdosSwarm.Erdos530Gap96 (diffCount progCount)
open scoped Classical

noncomputable section

-- `loss` and `MappedPacking` are in Data.lean.

/-- P1. Use the public partner-returning core before the Gap96 wrapper
projects its conclusion to a bound of two incidences per distance. -/
theorem mapped_packing : MappedPacking := by
  intro U S B G L J H hSU hind hBU hrep hdeg hH hsep
  obtain ⟨Λ, Z, hZB, hZ, _, hinv, hlight, huniq⟩ :=
    Erdos530Gap96.packed_heavy_list_of_common_hits
      (fun _ _ h => Erdos530Gap96.card_hits_inter_le hrep.1 hrep.2 h) hH hsep
  have hsmall : B \ Z ⊆ B := sdiff_subset
  have hit := fun g => Erdos530Gap103.hits_mono (S := S) hsmall g
  obtain ⟨A, g, hA, hbad, havoid, hpartner⟩ := Erdos530Gap96.Discard96.discard_core
    hSU hind (hsmall.trans hBU) hrep.1 hrep.2 hdeg hinv
    (fun g hg => (Nat.cast_le.mpr (card_le_card (hit g))).trans_lt (hlight g hg))
    (fun x hx g hg k hk hxg hxk => huniq x hx g hg k hk (hit g hxg) (hit k hxk))
  have hAB : A ⊆ B ×ˢ S := hA.trans (product_subset_product_left hsmall)
  refine ⟨A, g, ⟨hAB, havoid, hpartner⟩, ?_⟩
  have hcard : ((B ×ˢ S) \ A).card = Z.card * S.card + ((((B \ Z) ×ˢ S) \ A).card) := by
    have h₁ := card_sdiff_add_card_eq_card hAB
    have h₂ := card_sdiff_add_card_eq_card hA
    have h₃ := congrArg (· * S.card) (card_sdiff_add_card_eq_card hZB)
    simp only [card_product, Nat.add_mul] at h₁ h₂ h₃
    omega
  have hJ : 0 ≤ J := (Nat.cast_nonneg _).trans (hrep.1 1 one_pos)
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hprod : ((B \ Z).card : ℝ) * L * (1 + 4 * J + 4 * H) ≤
      B.card * (L : ℝ) * (1 + 300 * J + 8 * H) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsmall)) hL
    · linarith
    · linarith
    · positivity
  rw [hcard, Nat.cast_add, Nat.cast_mul]
  unfold loss
  have hz := mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg S.card)
  rw [div_mul_eq_mul_div] at hz
  have hP : (0 : ℝ) ≤ progCount U := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ (edgeFreeQuadruples G U).card := Nat.cast_nonneg _
  linarith only [hz, hbad, hprod, hP, hQ]

/-- The repeated distances of `S`: Gap96's comparison (3) up to the cutoff `M`. -/
theorem excessBound_le (M : ℕ) (S : Finset ℕ) :
    excessBound M S ≤ (S.card : ℝ) + 3 * (additiveQuadruples S).card := by
  have h := sum_choose_two_differenceStarts_le S M
  simp only [← Erdos530Gap96.diffCount_eq_card_differenceStarts] at h
  unfold excessBound
  exact_mod_cast h

/-- The arithmetic of (11). Here `u = |B| R`, `J = 3L²`, `H = w¹²`, and `m = w¹⁶`.
`X` is the discarded count and `E` the repeated seed distances. Each summand of
`loss` and the two seed terms give one summand of `incidenceError / W(0)`. -/
theorem packed_arith {w R b s L J P Q E X : ℝ} (hw : 2 ≤ w) (hR : 0 ≤ R)
    (hb0 : 0 ≤ b) (hb : b * R ≤ 2 * w ^ 16) (hs0 : 0 ≤ s) (hs : s ≤ 2 * w ^ 16)
    (hL0 : 0 ≤ L) (hL : L ≤ 2 * w ^ 2) (hJ0 : 0 ≤ J) (hJ : J ≤ 12 * w ^ 4)
    (hP : P ≤ 80 * w ^ 25) (hQ : Q ≤ 32 * w ^ 22) (hE : E ≤ 128 * w ^ 22)
    (hX : X ≤ 8 * b ^ 2 * J * s / (w ^ 12) ^ 2 +
      b * L * (1 + 300 * J + 8 * w ^ 12) + 48 * P + 100 * Q) :
    (R / w ^ 16) ^ 2 * (2 * X + 2 * E + s) ≤
      1536 / w ^ 4 + 8 * R * (1 / w ^ 14 + 3600 / w ^ 10 + 8 / w ^ 2) +
        R ^ 2 * (7680 / w ^ 7 + 6656 / w ^ 10 + 2 / w ^ 16) := by
  have hw0 : 0 < w := by linarith
  have hu0 : 0 ≤ b * R := mul_nonneg hb0 hR
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have h1 : R ^ 2 * (8 * b ^ 2 * J * s / (w ^ 12) ^ 2) ≤ 768 * w ^ 28 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    calc R ^ 2 * (8 * b ^ 2 * J * s) = 8 * (b * R) ^ 2 * J * s := by ring
      _ ≤ 8 * (2 * w ^ 16) ^ 2 * (12 * w ^ 4) * (2 * w ^ 16) := by gcongr
      _ = 768 * w ^ 28 * (w ^ 12) ^ 2 := by ring
  have h2 : R ^ 2 * (b * L * (1 + 300 * J + 8 * w ^ 12)) ≤
      4 * R * (w ^ 18 + 3600 * w ^ 22 + 8 * w ^ 30) := by
    calc R ^ 2 * (b * L * (1 + 300 * J + 8 * w ^ 12))
        = R * (b * R) * L * (1 + 300 * J + 8 * w ^ 12) := by ring
      _ ≤ R * (2 * w ^ 16) * (2 * w ^ 2) * (1 + 300 * (12 * w ^ 4) + 8 * w ^ 12) := by
        gcongr
      _ = 4 * R * (w ^ 18 + 3600 * w ^ 22 + 8 * w ^ 30) := by ring
  have h3 : R ^ 2 * (48 * P + 100 * Q) ≤ R ^ 2 * (3840 * w ^ 25 + 3200 * w ^ 22) :=
    mul_le_mul_of_nonneg_left (by linarith only [hP, hQ]) hR2
  have h4 : R ^ 2 * E ≤ R ^ 2 * (128 * w ^ 22) := mul_le_mul_of_nonneg_left hE hR2
  have h5 : R ^ 2 * s ≤ R ^ 2 * (2 * w ^ 16) := mul_le_mul_of_nonneg_left hs hR2
  have hXR : R ^ 2 * X ≤ R ^ 2 * (8 * b ^ 2 * J * s / (w ^ 12) ^ 2) +
      R ^ 2 * (b * L * (1 + 300 * J + 8 * w ^ 12)) + R ^ 2 * (48 * P + 100 * Q) := by
    have := mul_le_mul_of_nonneg_left hX hR2
    linarith only [this]
  have key : R ^ 2 * (2 * X + 2 * E + s) ≤
      1536 * w ^ 28 + 8 * R * (w ^ 18 + 3600 * w ^ 22 + 8 * w ^ 30) +
        R ^ 2 * (7680 * w ^ 25 + 6656 * w ^ 22 + 2 * w ^ 16) := by
    linear_combination 2 * hXR + 2 * h1 + 2 * h2 + 2 * h3 + 2 * h4 + h5
  have hlhs : (R / w ^ 16) ^ 2 * (2 * X + 2 * E + s) = R ^ 2 * (2 * X + 2 * E + s) / w ^ 32 := by
    field_simp
  have hrhs : 1536 / w ^ 4 + 8 * R * (1 / w ^ 14 + 3600 / w ^ 10 + 8 / w ^ 2) +
        R ^ 2 * (7680 / w ^ 7 + 6656 / w ^ 10 + 2 / w ^ 16) =
      (1536 * w ^ 28 + 8 * R * (w ^ 18 + 3600 * w ^ 22 + 8 * w ^ 30) +
        R ^ 2 * (7680 * w ^ 25 + 6656 * w ^ 22 + 2 * w ^ 16)) / w ^ 32 := by
    field_simp
  rw [hlhs, hrhs]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- W2. Substitute the final census and H = w¹² into (1) and (5). -/
theorem packed_upper (hc : Census) (hr : LocalReps) (hp : MappedPacking)
    (hb : TransferBudget) : PackedUpper := by
  intro M hm C hC hcard P hP S hSP hind hS B hBP R hR hB
  obtain ⟨hcut, hscale⟩ := scale_facts hm
  obtain ⟨hL12, hL2, hL16⟩ := lastLevel_bounds hm
  obtain ⟨hsub, hdeg, hquad, hprog⟩ := hc hC hcard hL12 hL16 P hP
  have hw : (2 : ℝ) ≤ w M := (by norm_num : (2 : ℝ) ≤ 2 ^ 14).trans hcut
  have hw0 : 0 < w M := by linarith only [hw]
  have hR1 : 1 ≤ R := hR.1
  have hR0 : 0 < R := by linarith only [hR1]
  have hm16 : m M = w M ^ 16 := hscale.symm
  have hL0 : (0 : ℝ) ≤ lastLevel M := Nat.cast_nonneg _
  have hJ : 3 * (lastLevel M : ℝ) ^ 2 ≤ 12 * w M ^ 4 := by
    have := pow_le_pow_left₀ hL0 hL2 2
    nlinarith only [this]
  have hBR : (B.card : ℝ) * R ≤ 2 * w M ^ 16 := by
    rw [← hm16]
    exact (le_div_iff₀ hR0).mp hB
  have hB2 : (B.card : ℝ) ≤ 2 * w M ^ 16 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith only [hBR, hR1, hB0]
  have hH : (1 : ℝ) ≤ w M ^ 12 := one_le_pow₀ (by linarith only [hw])
  have hsep : 2 * (B.card : ℝ) * (3 * (lastLevel M : ℝ) ^ 2) ≤ (w M ^ 12) ^ 2 := by
    have h48 : (48 : ℝ) ≤ w M ^ 4 := by
      calc (48 : ℝ) ≤ (2 ^ 14) ^ 4 := by norm_num
        _ ≤ w M ^ 4 := pow_le_pow_left₀ (by norm_num) hcut 4
    calc 2 * (B.card : ℝ) * (3 * (lastLevel M : ℝ) ^ 2)
        ≤ 2 * (2 * w M ^ 16) * (12 * w M ^ 4) := by gcongr
      _ = 48 * w M ^ 20 := by ring
      _ ≤ w M ^ 4 * w M ^ 20 := by gcongr
      _ = (w M ^ 12) ^ 2 := by ring
  obtain ⟨A, g, hmatch, hloss⟩ :=
    hp hSP hind hBP (hr hL12 P hP S hSP hind) hdeg hH hsep
  refine ⟨g, ?_⟩
  have hShost : S ⊆ host M := hSP.trans (subset_union_right.trans (hsub.trans hC))
  have hBhost : B ⊆ host M :=
    hBP.trans (sdiff_subset.trans (subset_union_right.trans (hsub.trans hC)))
  have hdisj : Disjoint B S := sdiff_disjoint.mono_left hBP
  have hM0 : 0 < M := by
    by_contra h
    have hM : M = 0 := by omega
    have : m M = 0 := by simp [m, hM]
    linarith only [hm16, this, pow_pos hw0 16]
  refine (hb hM0 hR0 hShost hBhost hdisj hmatch).trans ?_
  -- the census bounds
  have hQ : ((edgeFreeQuadruples P.graph P.live).card : ℝ) ≤ 32 * w M ^ 22 := by
    calc _ ≤ 4 * m M * (lastLevel M : ℝ) ^ 3 := hquad
      _ ≤ 4 * w M ^ 16 * (2 * w M ^ 2) ^ 3 := by rw [hm16]; gcongr
      _ = 32 * w M ^ 22 := by ring
  have hPc : (progCount P.live : ℝ) ≤ 80 * w M ^ 25 := by
    apply le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity)
    calc (progCount P.live : ℝ) ^ 2 ≤ 39 * (4 * m M) ^ 3 * lastLevel M := hprog
      _ ≤ 39 * (4 * w M ^ 16) ^ 3 * (2 * w M ^ 2) := by rw [hm16]; gcongr
      _ = 4992 * w M ^ 50 := by ring
      _ ≤ 6400 * w M ^ 50 := by gcongr; norm_num
      _ = (80 * w M ^ 25) ^ 2 := by ring
  have hS2 : (S.card : ℝ) ≤ 2 * w M ^ 16 := hm16 ▸ hS
  have hE : excessBound M S ≤ 128 * w M ^ 22 := by
    have hq : ((additiveQuadruples S).card : ℝ) ≤ (edgeFreeQuadruples P.graph P.live).card := by
      exact_mod_cast Erdos530Gap96.card_additiveQuadruples_le hSP hind
    have h16 : w M ^ 16 ≤ w M ^ 22 := pow_le_pow_right₀ (by linarith only [hw]) (by norm_num)
    linarith only [excessBound_le M S, hq, hQ, hS2, h16]
  have hW0 : 0 ≤ W 0 := by norm_num [W, Erdos530Gap96.tent]
  have harith := packed_arith hw hR0.le (Nat.cast_nonneg _) hBR (Nat.cast_nonneg _) hS2 hL0 hL2
    (by positivity) hJ hPc hQ hE (hloss.trans_eq (by unfold loss; ring))
  rw [hm16]
  unfold incidenceError
  rw [mul_comm ((R / w M ^ 16) ^ 2) (W 0), mul_assoc]
  gcongr

end

end ErdosSwarm.Erdos530Gap94
