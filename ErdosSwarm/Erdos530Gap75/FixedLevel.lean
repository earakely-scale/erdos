import ErdosSwarm.Erdos530Gap103.Assembly
import ErdosSwarm.Erdos530Gap75.Data
import ErdosSwarm.Erdos530Gap75.HeavyPacking

/-!
# A fixed-level refinement for the 74/75 bound in Erdős #530

This file proves F1, F3 and F4 of
`experiments/erdos530/upper-fixed-level/NOTES.md`. The initial fingerprint family comes
from the construction of Phal and Gemini, *An Upper Bound Below sqrt(N) for Guaranteed
Sidon Subsets of N-Element Sets*, §4, via `Erdos530Gap103.Assembly`. A single refinement
at level `2^48` gives a cover conditional on `OutsiderBound48`. The outsider estimate
itself (F2), `Cover75At512` and `visible_gap_75` remain open at this stage.
-/

namespace ErdosSwarm.Erdos530Gap75.FixedLevel

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (tau iso adjacentPairs edgeFreeQuadruples hits_mono discard
  initialFamily exceptional_card_32 leaf_census fixed_card_le_of_level leaf_count_of_level leaves)

set_option exponentiation.threshold 1024

/-- At threshold `1000·√m`, all but at most `m/4000000` points of the outsider pool
have at most one listed isometry. The discard bound holds for every subset of those points. -/
theorem incidence_sqrt {M : ℕ} {U S B₀ : Finset ℕ} {G : SimpleGraph ℕ} (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ))
    (hle : (S.card : ℝ) ≤ Real.sqrt M)
    (hB₀ : B₀ ⊆ U \ S) (hb₀ : (B₀.card : ℝ) ≤ Real.sqrt M / 3) :
    ∃ Z ⊆ B₀, (Z.card : ℝ) ≤ Real.sqrt M / 4000000 ∧
      ∀ B ⊆ B₀ \ Z, ∃ (P : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), P ⊆ B ×ˢ S ∧
        (((B ×ˢ S) \ P).card : ℝ) ≤
          (13 / 2 + 2000 * Real.sqrt (Real.sqrt M)) * (adjacentPairs G U).card +
            48 * (edgeFreeQuadruples G U).card +
            2 * (Real.sqrt M * Real.sqrt (Real.sqrt M)) + 2 / 3 * Real.sqrt M ∧
        (∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
        ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
          ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
            (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1 := by
  set m := Real.sqrt (M : ℝ)
  by_cases hempty : B₀ = ∅
  · subst B₀
    refine ⟨∅, Subset.rfl, by simp; positivity, ?_⟩
    intro B hB
    have : B = ∅ := subset_empty.mp (hB.trans sdiff_subset)
    subst B
    refine ⟨∅, fun _ => (false, 0), empty_subset _, ?_, by simp, by simp⟩
    simp only [empty_product, empty_sdiff, card_empty, Nat.cast_zero]
    positivity
  have hm : 0 < m := by
    have hpos : (0 : ℝ) < B₀.card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hempty)
    linarith only [hpos, hb₀]
  obtain ⟨Λ, Z, hZ, hsize, hinv, hlight, huniq⟩ :=
    packed_heavy_list_sqrt (B := B₀) hsid (β := 1/3) (h := 1000) hm (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [hb₀])
  refine ⟨Z, hZ, hsize.trans (by linarith only [hm]), ?_⟩
  intro B hB
  have hBB₀ : B ⊆ B₀ := hB.trans sdiff_subset
  obtain ⟨P, g, hP, hdisc, hmiss, hrepeat⟩ := discard hSU hsid hind (hBB₀.trans hB₀) hinv
    (fun g hg => (Nat.cast_le.mpr (card_le_card (hits_mono hBB₀ g))).trans_lt (hlight g hg))
    (fun x hx g hg g' hg' h1 h2 => huniq x (hB hx) g hg g' hg'
      (hits_mono hBB₀ g h1) (hits_mono hBB₀ g' h2))
  refine ⟨P, g, hP, hdisc.trans ?_, hmiss, hrepeat⟩
  have hb : (B.card : ℝ) ≤ m / 3 := (Nat.cast_le.mpr (card_le_card hBB₀)).trans hb₀
  have hroot₁ : √(2 * (B.card : ℝ)) ≤ √m := Real.sqrt_le_sqrt (by linarith only [hb, hm])
  have hroot₂ : √((S.card : ℝ) + B.card) ≤ 2 * √m := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hm.le]
    linarith only [hle, hb, hm]
  linarith only [mul_le_mul hle hroot₁ (Real.sqrt_nonneg _) hm.le,
    mul_le_mul hb hroot₂ (Real.sqrt_nonneg _) (by positivity : 0 ≤ m / 3),
    hb, mul_nonneg hm.le (Real.sqrt_nonneg m)]

/-- The outsider estimate on the live set of a level-`2^48` refinement of a container with
at most `5m` points. -/
def OutsiderBound48 (M : ℕ) (b : ℝ) : Prop :=
  ∀ {U S : Finset ℕ} {G : SimpleGraph ℕ}, U ⊆ host M → S ⊆ U →
    IsSidon (S : Set ℕ) → G.IsIndepSet (S : Set ℕ) →
    ((adjacentPairs G U).card : ℝ) ≤ 5 * 2 ^ 48 * Real.sqrt M →
    ((edgeFreeQuadruples G U).card : ℝ) ≤ 5 / 4 * (2 ^ 144 + 8 * 2 ^ 96) * Real.sqrt M →
    (S.card : ℝ) ≤ Real.sqrt M →
    (1 - tau - 90 / 2 ^ 48) * Real.sqrt M ≤ S.card →
    ((U \ S).card : ℝ) < b

open ErdosSwarm.Erdos530Gap.Refinement (follow)

/-- For a Sidon set following this leaf, complete the recorded set to the seed size
with independent live points. The remaining live points are exactly the outsiders. -/
private theorem fixed_leaf_size {M : ℕ} {C S : Finset ℕ} {b width : ℝ}
    (outsiders : OutsiderBound48 M b) (hwidth : (1 - tau) * Real.sqrt M + 1 + b ≤ width)
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hC : C ⊆ host M)
    (hn : (C.card : ℝ) ≤ 5 * Real.sqrt M) (hSC : S ⊆ C) (hsid : IsSidon (S : Set ℕ))
    (hk : seedSize M tau ≤ S.card) :
    let L := (follow C (2 ^ 48) S).1.leaf
    S ⊆ L.fixed ∪ L.live ∧ L.fixed ∪ L.live ⊆ C ∧ ((L.fixed ∪ L.live).card : ℝ) ≤ width := by
  classical
  let l : ℕ := 2 ^ 48
  let F := (follow C l S).1.fixed
  let U := (follow C l S).1.live
  let G := (follow C l S).1.leaf.graph
  have hl : 3 ≤ l := by norm_num [l]
  obtain ⟨_, _, ⟨hcov, hind⟩, hinside, hdisj, _⟩ := refinement_path C S l hl hSC hsid
  refine ⟨hcov, hinside, ?_⟩
  change ((F ∪ U).card : ℝ) ≤ width
  have hF : (F.card : ℝ) ≤ 90 / 2 ^ 48 * Real.sqrt M := calc
    _ ≤ 18 / 2 ^ 48 * (C.card : ℝ) := fixed_card_le_of_level hl (by norm_num [l]) hSC hsid
    _ ≤ 18 / 2 ^ 48 * (5 * Real.sqrt M) := by gcongr
    _ = _ := by ring
  have hkle : (1 - tau) * Real.sqrt M ≤ (seedSize M tau : ℝ) := Nat.le_ceil _
  have hklt : (seedSize M tau : ℝ) < (1 - tau) * Real.sqrt M + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num [tau]) (Real.sqrt_nonneg _))
  have hFk : F.card ≤ seedSize M tau := by
    have hcoef : (90 : ℝ) / 2 ^ 48 ≤ 1 - tau := by norm_num [tau]
    exact_mod_cast (hF.trans (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _))).trans hkle
  have hcap : S.card ≤ F.card + (S ∩ U).card := by
    have hsub : S ⊆ F ∪ (S ∩ U) := by
      rw [union_inter_distrib_left]
      exact subset_inter subset_union_right hcov
    exact (card_le_card hsub).trans (card_union_le _ _)
  obtain ⟨S', hS', hcard⟩ :=
    exists_subset_card_eq (show seedSize M tau - F.card ≤ (S ∩ U).card by omega)
  have hS'U : S' ⊆ U := hS'.trans inter_subset_right
  have hsize : (S'.card : ℝ) = (seedSize M tau : ℝ) - F.card := by
    rw [hcard, Nat.cast_sub hFk]
  obtain ⟨hedges, hquads⟩ := leaf_census C S l hl hSC hsid
  have he : ((adjacentPairs G U).card : ℝ) ≤ C.card * (l : ℝ) := by exact_mod_cast hedges
  have hq : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      C.card * ((l : ℝ) ^ 3 + 8 * (l : ℝ) ^ 2) := by
    exact_mod_cast hquads
  have hlreal : (l : ℝ) = 2 ^ 48 := by norm_num [l]
  rw [hlreal] at he hq
  have hout := outsiders (U := U) (S := S') (G := G)
    ((subset_union_right.trans hinside).trans hC) hS'U
    (Set.IsSidon.subset hsid (hS'.trans inter_subset_left)) (hind.mono (coe_subset.mpr hS'))
    (by linarith only [he, hn]) (by norm_num1 at hq ⊢; linarith only [hq, hn])
    (by
      have hround : 1 ≤ tau * Real.sqrt M := by norm_num [tau]; linarith only [hm]
      linarith only [hsize, hklt, hround, Nat.cast_nonneg (α := ℝ) F.card])
    (by linarith only [hsize, hkle, hF])
  have hsplit : (F ∪ U).card = seedSize M tau + (U \ S').card := by
    have hunion : (F ∪ U).card = F.card + U.card := card_union_of_disjoint hdisj
    have hrest := card_sdiff_add_card_eq_card hS'U
    omega
  rw [hsplit, Nat.cast_add]
  linarith only [hout, hklt, hwidth]

open private initial_count initial_cover from ErdosSwarm.Erdos530Gap103.Assembly in
/-- Refine each initial container once at level `2^48`. The outsider estimate controls
the width, while the recorded fraction `18/2^48` controls the number of leaves. -/
theorem cover_of_outsider_bound48 {M : ℕ} {b width : ℝ} (outsiders : OutsiderBound48 M b)
    (hwidth : (1 - tau) * Real.sqrt M + 1 + b ≤ width)
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau +
        18 / 2 ^ 48 * (5 * Real.sqrt M) * (1 - Real.log (18 / 2 ^ 48))) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ width) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C := by
  classical
  let ρ : ℝ := 18 / 2 ^ 48
  let cost := ρ * (5 * Real.sqrt M) * (1 - Real.log ρ)
  let out (T : Finset ℕ) : Finset (Finset ℕ) :=
    (leaves (extension M T) (2 ^ 48)).image fun L => L.fixed ∪ L.live
  let 𝒞 := ((initialFamily M).biUnion out).filter fun C =>
    C ⊆ host M ∧ (C.card : ℝ) ≤ width
  have hρ : 0 < ρ := by norm_num [ρ]
  have hρ₁ : ρ ≤ 1 := by norm_num [ρ]
  have hcount (T) (hT : T ∈ initialFamily M) : ((out T).card : ℝ) ≤ Real.exp cost := by
    refine (Nat.cast_le.mpr card_image_le).trans ((leaf_count_of_level (extension M T)
      (l := 2 ^ 48) (by norm_num) hρ hρ₁ (by norm_num [ρ])).trans (Real.exp_le_exp.mpr ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mem_filter.mp hT).2.2 hρ.le)
      (by linarith only [Real.log_nonpos hρ.le hρ₁])
  have hM : 2 ≤ M := by
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)
    exact_mod_cast (show (2 : ℝ) ≤ M by nlinarith only [hm, hsq])
  refine ⟨𝒞, ?_, fun C hC => (mem_filter.mp hC).2, ?_⟩
  · calc (𝒞.card : ℝ) ≤ (((initialFamily M).biUnion out).card : ℝ) :=
          Nat.cast_le.mpr (card_filter_le _ _)
      _ ≤ ∑ T ∈ initialFamily M, ((out T).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ _T ∈ initialFamily M, Real.exp cost := sum_le_sum hcount
      _ = (initialFamily M).card * Real.exp cost := by simp
      _ ≤ Real.exp (coverLog M tau) * Real.exp cost :=
          mul_le_mul_of_nonneg_right (initial_count hM) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  · intro S hS hsid hk
    obtain ⟨S₀, h₀, hk₀⟩ := exists_subset_card_eq hk
    have hscale : 10 ^ 14 / tau ^ 2 ≤ Real.sqrt M := le_trans (by norm_num [tau]) hm
    obtain ⟨T, hT, hT₀⟩ :=
      initial_cover (@exceptional_card_32) hscale (h₀.trans hS) (Set.IsSidon.subset hsid h₀) hk₀
    have hSC : S ⊆ extension M T := fun x hx =>
      mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx (hT₀.trans h₀))⟩
    obtain ⟨hcovers, hinside, hwidth'⟩ := fixed_leaf_size outsiders hwidth hm
      (filter_subset _ _) (mem_filter.mp hT).2.2 hSC hsid hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨T, hT, mem_image.mpr
      ⟨_, mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSC, hsid⟩, rfl⟩, rfl⟩⟩,
      hinside.trans (filter_subset _ _), hwidth'⟩, hcovers⟩

/-- Put `y = m^(1/32) ≥ 256`. Then `log M ≤ 64y` and cubing the fingerprint
rate gives `q ≤ 296/y^10`. The resulting cost per point decreases with `y`. -/
private theorem fingerprint_cost {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    coverLog M tau ≤ (37888 / 256 ^ 9 + 64 / 256 ^ 31) * Real.sqrt M := by
  let y := Real.sqrt M ^ (1 / 32 : ℝ)
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have hy₀ : 0 < y := Real.rpow_pos_of_pos hm₀ _
  have hy32 : y ^ 32 = Real.sqrt M := by
    dsimp only [y]
    rw [← Real.rpow_mul_natCast hm₀.le]
    norm_num
  have hy : 256 ≤ y := by
    apply le_of_pow_le_pow_left₀ (n := 32) (by decide) hy₀.le
    rw [hy32]
    exact le_trans (by norm_num) hm
  have hlog : Real.log M ≤ 64 * y := by
    have hM : (y ^ 32) ^ 2 = (M : ℝ) := by rw [hy32, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← hM, Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [Real.log_le_sub_one_of_pos hy₀]
  have hrate : fingerprintRate M tau ≤ 296 / y ^ 10 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hbase : 0 ≤ 3240000 * Real.log M / (tau * Real.sqrt M) := by unfold tau; positivity
    calc
      fingerprintRate M tau ^ 3 = 3240000 * Real.log M / (tau * y ^ 32) := by
        unfold fingerprintRate
        rw [← Real.rpow_mul_natCast hbase, hy32]
        norm_num
      _ ≤ 3240000 * (64 * y) / (tau * y ^ 32) := by unfold tau; gcongr
      _ = (6635520000 / y) / y ^ 30 := by unfold tau; field_simp; ring
      _ ≤ 296 ^ 3 / y ^ 30 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply (div_le_iff₀ hy₀).mpr
        linarith only [hy]
      _ = (296 / y ^ 10) ^ 3 := by rw [div_pow, ← pow_mul]
  calc
    coverLog M tau ≤ (2 * (296 / y ^ 10) * y ^ 32 + 1) * (64 * y) := by
      unfold coverLog
      rw [← hy32]
      gcongr
    _ = (37888 / y ^ 9 + 64 / y ^ 31) * y ^ 32 := by field_simp; ring
    _ ≤ _ := by rw [← hy32]; gcongr

/-- At `√M ≥ 2^256` the initial fingerprints and the recorded sets together fit in
the logarithmic budget `outerRate · √M`. -/
theorem fixed_count_le {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    coverLog M tau + 18 / 2 ^ 48 * (5 * Real.sqrt M) * (1 - Real.log (18 / 2 ^ 48)) ≤
      outerRate * Real.sqrt M := by
  have h18 : 4 * Real.log 2 ≤ Real.log 18 := calc
    _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log 18 := Real.log_le_log (by norm_num) (by norm_num)
  have hlog : 1 - Real.log (18 / 2 ^ 48) ≤ 1 + 44 * (7 / 10 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    have h2 : Real.log 2 ≤ 7 / 10 := Real.log_two_lt_d9.le.trans (by norm_num)
    linarith only [h18, h2]
  calc
    _ ≤ (37888 / 256 ^ 9 + 64 / 256 ^ 31 + 18 / 2 ^ 48 * 5 * (1 + 44 * (7 / 10))) *
          Real.sqrt M := by
      linarith only [fingerprint_cost hm, mul_le_mul_of_nonneg_left hlog
        (by positivity : 0 ≤ 18 / 2 ^ 48 * (5 * Real.sqrt M))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [outerRate]) (Real.sqrt_nonneg _)

end ErdosSwarm.Erdos530Gap75.FixedLevel
