import ErdosSwarm.Erdos530Gap94.OuterCover

/-!
# Narrow first-level leaves for the 47/50 bound in Erdős #530

Brief C1 of `PLAN.md`: `outer_leaf_size (Census) (MappedPacking) : OuterLeafSize`.
Refine a first container `C` (cap `6 w^18`) at `firstLevel M = ⌈3 w^4 / 2⌉`, following
a Sidon target `I` of size at least `⌈4m/5⌉`. The record has at most
`(12 / w^4) |C| ≤ 72 w^14 ≤ m / 20` points, so the live target has at least `3m/4`.
If the leaf output `F ∪ U` had `4m` points, take `|S| = ⌈3m/4⌉` live target points and
`|B| = ⌈3m⌉` outsiders in `U \ S`. Distance packing with `J = 2` (the target is Sidon)
and `H = w^10` keeps all but `D < m^2/4` incidences of `B × S`. The kept distances lie in
`[1, M - 1]` and each occurs at most twice, so `|B||S| ≤ 2(M - 1) + D < 9M/4 ≤ |B||S|`.
Source: `experiments/erdos530/upper-slope/NOTES.md` §1, (1)–(3), finite row.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap.Refinement (follow)
open ErdosSwarm.Erdos530Gap103 (edgeFreeQuadruples leaves iso)
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount)
open scoped Classical

noncomputable section

/-- A Sidon set has at most one representation of each positive difference and
at most two ordered representations of each sum. -/
theorem repBound_two_of_sidon {S : Finset ℕ} (hs : IsSidon (S : Set ℕ)) : RepBound S 2 := by
  constructor
  · intro d hd
    have h1 : diffCount S d ≤ 1 := by
      unfold diffCount
      rw [card_le_one]
      intro p hp r hr
      simp only [mem_filter, mem_product] at hp hr
      rcases hs p.1 (mem_coe.2 hp.1.1) r.1 (mem_coe.2 hr.1.1) r.2 (mem_coe.2 hr.1.2)
        p.2 (mem_coe.2 hp.1.2) (by omega) with h | h
      · exact Prod.ext h.1 h.2.symm
      · omega
    exact_mod_cast h1.trans (by norm_num)
  · intro j
    have h2 : sumCount S j ≤ 2 := by
      unfold sumCount
      rcases (filter (fun p : ℕ × ℕ => p.1 + p.2 = j) (S ×ˢ S)).eq_empty_or_nonempty with
        he | ⟨p, hp⟩
      · rw [he]; simp
      · calc _ ≤ ({p, p.swap} : Finset (ℕ × ℕ)).card := by
              apply card_le_card
              intro r hr
              simp only [mem_filter, mem_product] at hp hr
              simp only [mem_insert, mem_singleton]
              rcases hs r.1 (mem_coe.2 hr.1.1) p.1 (mem_coe.2 hp.1.1) r.2 (mem_coe.2 hr.1.2)
                p.2 (mem_coe.2 hp.1.2) (by omega) with h | h
              · exact Or.inl (Prod.ext h.1 h.2)
              · exact Or.inr (Prod.ext h.1 h.2)
          _ ≤ 2 := card_le_two
    exact_mod_cast h2

/-- Matched incidences between distinct points of the host occupy the `M - 1` positive
distances at most twice each. -/
theorem card_matched_le {M : ℕ} {S B : Finset ℕ} {A : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hS : S ⊆ host M) (hB : B ⊆ host M) (hBS : Disjoint B S) (hm : Matched S B A g) :
    A.card ≤ 2 * (M - 1) := by
  obtain ⟨hA, -, hpair⟩ := hm
  let f : ℕ × ℕ → ℕ := fun p => ((p.1 : ℤ) - p.2).natAbs
  have himage : A.image f ⊆ Icc 1 (M - 1) := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨h1, h2⟩ := mem_product.mp (hA hp)
    have hb := mem_Icc.mp (hB h1)
    have hs := mem_Icc.mp (hS h2)
    have hne : p.1 ≠ p.2 := fun h => disjoint_left.mp hBS h1 (h ▸ h2)
    simp only [f, mem_Icc]
    omega
  calc A.card ≤ 2 * (A.image f).card := by
        apply card_le_mul_card_image
        intro d _
        rcases (A.filter fun x => f x = d).eq_empty_or_nonempty with he | ⟨p, hp⟩
        · rw [he]; simp
        · obtain ⟨hpA, hpd⟩ := mem_filter.mp hp
          let r0 : ℕ × ℕ := ((iso (g p.1) p.2).toNat, (iso (g p.1) p.1).toNat)
          calc _ ≤ ({p, r0} : Finset (ℕ × ℕ)).card := by
                apply card_le_card
                intro r hr
                obtain ⟨hrA, hrd⟩ := mem_filter.mp hr
                simp only [mem_insert, mem_singleton]
                by_cases hrp : p = r
                · exact Or.inl hrp.symm
                · obtain ⟨e1, e2⟩ := hpair p hpA r hrA hrp (hpd.trans hrd.symm)
                  right
                  ext <;> simp only [r0] <;> omega
            _ ≤ 2 := card_le_two
    _ ≤ 2 * (M - 1) := by
        have := card_le_card himage
        simp only [Nat.card_Icc] at this
        omega

/-- C1. First refinement of a seed container. Only targets of size at least
`outerSize M` need a narrow output. -/
theorem outer_leaf_size (_hc : Census) (_hp : MappedPacking) : OuterLeafSize := by
  intro M hm C I hC hCcard hIC hsid hI P
  obtain ⟨hw, hwm⟩ := scale_facts hm
  set x := w M with hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hw
  have hx0 : (0 : ℝ) < x := by linarith
  have hx2 : (2 : ℝ) ^ 28 ≤ x ^ 2 := by
    calc (2 : ℝ) ^ 28 = ((2 : ℝ) ^ 14) ^ 2 := by norm_num
      _ ≤ x ^ 2 := by gcongr
  have hx4 : (2 : ℝ) ^ 56 ≤ x ^ 4 := by
    calc (2 : ℝ) ^ 56 = ((2 : ℝ) ^ 28) ^ 2 := by norm_num
      _ ≤ (x ^ 2) ^ 2 := by gcongr
      _ = x ^ 4 := by ring
  have hmx : m M = x ^ 16 := hwm.symm
  have hMx : (M : ℝ) = x ^ 32 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg M)]
    change m M ^ 2 = _
    rw [hmx]; ring
  -- The first level `L = ⌈3 x^4 / 2⌉`.
  set L := firstLevel M with hLdef
  have hLlo : 3 * x ^ 4 / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hLhi : (L : ℝ) ≤ 2 * x ^ 4 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 3 * x ^ 4 / 2 by positivity)
    change (L : ℝ) < _ at this
    linarith
  have hL12 : 12 ≤ L := by
    have : (12 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have h3 : 3 ≤ L := by omega
  -- The census at cap `6 x^18`.
  have hscale : 16 * (L : ℝ) ^ 2 ≤ 6 * x ^ 18 := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h11 : (11 : ℝ) ≤ x ^ 10 :=
      le_trans (by norm_num) (le_trans hw (le_self_pow₀ hx1 (by norm_num)))
    have h8 := mul_le_mul_of_nonneg_left h11 (show (0 : ℝ) ≤ x ^ 8 by positivity)
    calc 16 * (L : ℝ) ^ 2 ≤ 16 * (2 * x ^ 4) ^ 2 := by gcongr
      _ = 64 * x ^ 8 := by ring
      _ ≤ 6 * (x ^ 8 * x ^ 10) := by linarith [show (0 : ℝ) ≤ x ^ 8 by positivity]
      _ = 6 * x ^ 18 := by ring
  have hPmem : P ∈ leaves C L := by
    simp only [leaves, mem_image, mem_filter, mem_powerset]
    exact ⟨I, ⟨hIC, hsid⟩, rfl⟩
  obtain ⟨hsub, hdeg, hQ, hPc⟩ := _hc hC hCcard hL12 hscale P hPmem
  obtain ⟨-, -, hfol, -, -, -⟩ := refinement_path C I L h3 hIC hsid
  replace hfol : P.follows I := hfol
  -- The record has at most `72 x^14 ≤ m / 20` points.
  have hF : (P.fixed.card : ℝ) ≤ x ^ 16 / 20 := by
    have hu : (12 : ℝ) ≤ x ^ 4 := le_trans (by norm_num) hx4
    have hr : 0 < 12 / x ^ 4 := by positivity
    have h18 : 18 ≤ (12 / x ^ 4) * level (x ^ 4) := by
      have hceil : 3 * x ^ 4 / 2 ≤ (level (x ^ 4) : ℝ) := Nat.le_ceil _
      calc (18 : ℝ) = (12 / x ^ 4) * (3 * x ^ 4 / 2) := by field_simp; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left hceil hr.le
    have hfix := Erdos530Gap103.fixed_card_le_of_level h3 h18 hIC hsid
    change (P.fixed.card : ℝ) ≤ _ at hfix
    calc (P.fixed.card : ℝ) ≤ (12 / x ^ 4) * C.card := hfix
      _ ≤ (12 / x ^ 4) * (6 * x ^ 18) := by gcongr
      _ = 72 * x ^ 14 := by field_simp; ring
      _ ≤ x ^ 16 / 20 := by
        nlinarith [mul_le_mul_of_nonneg_left hx2 (show (0 : ℝ) ≤ x ^ 14 by positivity)]
  clear_value P
  clear_value L x
  -- The live part of the target.
  set Y := I ∩ P.live with hY
  have hYind : P.graph.IsIndepSet (Y : Set ℕ) := hfol.2
  have hIY : (I.card : ℝ) ≤ P.fixed.card + Y.card := by
    have hsubIY : I ⊆ P.fixed ∪ Y := by
      intro a ha
      rcases mem_union.mp (hfol.1 ha) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨ha, h⟩)
    exact_mod_cast (card_le_card hsubIY).trans (card_union_le _ _)
  have hIlo : (4 / 5 : ℝ) * x ^ 16 ≤ I.card := by
    have h1 : (4 / 5 : ℝ) * m M ≤ outerSize M := Nat.le_ceil _
    rw [hmx] at h1
    exact h1.trans (by exact_mod_cast hI)
  have hYlo : (3 / 4 : ℝ) * x ^ 16 ≤ Y.card := by linarith
  obtain ⟨S, hSY, hScard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hYlo)
  have hSlo : (3 / 4 : ℝ) * x ^ 16 ≤ S.card := by rw [hScard]; exact Nat.le_ceil _
  have hShi : (S.card : ℝ) < (3 / 4 : ℝ) * x ^ 16 + 1 := by
    rw [hScard]; exact Nat.ceil_lt_add_one (by positivity)
  have hx16 : (2 : ℝ) ^ 8 ≤ x ^ 16 := by
    calc (2 : ℝ) ^ 8 ≤ 2 ^ 14 := by norm_num
      _ ≤ x := hw
      _ ≤ x ^ 16 := le_self_pow₀ hx1 (by norm_num)
  have hSU : S ⊆ P.live := hSY.trans inter_subset_right
  -- Suppose the leaf output has at least `4 m` points.
  by_contra hbig
  replace hbig := not_lt.mp hbig
  rw [hmx] at hbig
  have hlive : 4 * x ^ 16 - x ^ 16 / 20 ≤ P.live.card := by
    have : ((P.fixed ∪ P.live).card : ℝ) ≤ P.fixed.card + P.live.card := by
      exact_mod_cast card_union_le _ _
    linarith
  have hout : 3 * x ^ 16 ≤ (P.live \ S).card := by
    have : (P.live.card : ℝ) ≤ (P.live \ S).card + S.card := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith
  obtain ⟨B, hBU, hBcard⟩ := exists_subset_card_eq (Nat.ceil_le.mpr hout)
  have hBlo : 3 * x ^ 16 ≤ (B.card : ℝ) := by rw [hBcard]; exact Nat.le_ceil _
  have hBhi : (B.card : ℝ) ≤ 4 * x ^ 16 := by
    have : (B.card : ℝ) < 3 * x ^ 16 + 1 := by
      rw [hBcard]; exact Nat.ceil_lt_add_one (by positivity)
    linarith
  -- Distance packing with `J = 2` and `H = x^10`.
  have hH : (1 : ℝ) ≤ x ^ 10 := one_le_pow₀ hx1
  have hsep : 2 * (B.card : ℝ) * 2 ≤ (x ^ 10) ^ 2 := by
    have : (x ^ 10) ^ 2 = x ^ 16 * x ^ 4 := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hx4 (show (0 : ℝ) ≤ x ^ 16 by positivity)]
  have hSind : P.graph.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSY) hYind
  have hSsid : IsSidon (S : Set ℕ) :=
    Set.IsSidon.subset hsid (coe_subset.mpr (hSY.trans inter_subset_left))
  obtain ⟨A, g, hmat, hloss⟩ := _hp hSU hSind hBU (repBound_two_of_sidon hSsid) hdeg hH hsep
  have hLC : P.live ⊆ host M := subset_union_right.trans (hsub.trans hC)
  have hAcard := card_matched_le (hSU.trans hLC) ((hBU.trans sdiff_subset).trans hLC)
    (disjoint_of_subset_left hBU sdiff_disjoint) hmat
  have hA2 : (A.card : ℝ) ≤ 2 * x ^ 32 := by
    rw [← hMx]
    exact_mod_cast hAcard.trans (by omega)
  have hsplit : ((B.card : ℝ) * S.card) = ((B ×ˢ S) \ A).card + A.card := by
    have := card_sdiff_add_card_eq_card hmat.1
    rw [card_product] at this
    exact_mod_cast this.symm
  -- The loss (3) is below `M / 4`.
  set Pc := (progCount P.live : ℝ) with hPcdef
  set Qc := ((edgeFreeQuadruples P.graph P.live).card : ℝ) with hQcdef
  have hPc0 : 0 ≤ Pc := Nat.cast_nonneg _
  have hPcle : Pc ≤ 160 * x ^ 29 := by
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h1 : Pc ^ 2 ≤ 39 * (6 * x ^ 18) ^ 3 * (2 * x ^ 4) := by
      calc Pc ^ 2 ≤ 39 * (6 * x ^ 18) ^ 3 * L := hPc
        _ ≤ _ := by gcongr
    have h2 : 39 * (6 * x ^ 18) ^ 3 * (2 * x ^ 4) ≤ (160 * x ^ 29) ^ 2 := by
      have : (0 : ℝ) ≤ x ^ 58 := by positivity
      nlinarith
    exact (pow_le_pow_iff_left₀ hPc0 (by positivity) (by norm_num)).mp (h1.trans h2)
  have hQcle : Qc ≤ 48 * x ^ 30 := by
    calc Qc ≤ 6 * x ^ 18 * (L : ℝ) ^ 3 := hQ
      _ ≤ 6 * x ^ 18 * (2 * x ^ 4) ^ 3 := by gcongr
      _ = 48 * x ^ 30 := by ring
  have hS1 : (S.card : ℝ) ≤ x ^ 16 := by linarith
  have hlossle : loss B S L 2 (x ^ 10) Pc Qc < x ^ 32 / 4 := by
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have ht1 : 8 * (B.card : ℝ) ^ 2 * 2 * S.card / (x ^ 10) ^ 2 ≤ 256 * x ^ 28 := by
      rw [div_le_iff₀ (by positivity)]
      have hB2 : (B.card : ℝ) ^ 2 ≤ (4 * x ^ 16) ^ 2 := pow_le_pow_left₀ hB0 hBhi 2
      have := mul_le_mul hB2 hS1 hS0 (by positivity)
      linarith
    have ht2 : (B.card : ℝ) * L * (1 + 300 * 2 + 8 * x ^ 10) ≤ 4808 * x ^ 20 + 64 * x ^ 30 := by
      have h1 := mul_le_mul hBhi hLhi hL0 (by positivity)
      have h2 :=
        mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 + 300 * 2 + 8 * x ^ 10 by positivity)
      linarith
    have hx2' : (268435456 : ℝ) ≤ x ^ 2 := by norm_num at hx2; exact hx2
    have hx10 : (16384 : ℝ) ≤ x ^ 10 := by
      have := le_trans hw (le_self_pow₀ hx1 (show 10 ≠ 0 by norm_num)); norm_num at this; exact this
    have hw' : (16384 : ℝ) ≤ x := by norm_num at hw; exact hw
    have e28 : 256 * x ^ 28 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hx2' (show (0 : ℝ) ≤ x ^ 28 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 28 := by positivity
      linarith
    have e20 : 4808 * x ^ 20 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hx10 (show (0 : ℝ) ≤ x ^ 20 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 20 := by positivity
      linarith
    have e29 : 7680 * x ^ 29 ≤ x ^ 30 := by
      have := mul_le_mul_of_nonneg_left hw' (show (0 : ℝ) ≤ x ^ 29 by positivity)
      have h0 : (0 : ℝ) ≤ x ^ 29 := by positivity
      linarith
    have e32 : 4 * 9929 * x ^ 30 < x ^ 32 := by
      have h0 : (0 : ℝ) < x ^ 30 := by positivity
      have := mul_le_mul_of_nonneg_left hx2' h0.le
      linarith
    unfold loss
    linarith
  have hprod := mul_le_mul hBlo hSlo (by positivity) (Nat.cast_nonneg _)
  have h32 : 3 * x ^ 16 * (3 / 4 * x ^ 16) = 9 / 4 * x ^ 32 := by ring
  linarith

end

end ErdosSwarm.Erdos530Gap94
