import ErdosSwarm.Erdos530Gap78.SignedCount
import ErdosSwarm.Erdos530Gap78.Assembly

/-!
# From the signed count and the window transfer to `graph_size_96` (Erdős #530, brief B3e)

The last step of Theorem 5 (7) of `experiments/erdos530/upper-deletion-constant/NOTES.md` §4
(the three paragraphs after (12)): the selection of `B`, the contradiction with (11), and the
reflection `a ↦ M + 1 − a` for the right half.

* Input (11) is the accepted `signed_collision_le_18000` (brief B3c, `SignedCount.lean`).
* Input (12), the uniform window transfer (brief B3d), is **not proved yet**. It enters as
  the hypothesis `WindowTransfer`, with every hypothesis that `graph_size_96` and the seed
  provide, so the statement below is conditional on it and on nothing else.

`graph_size_96_of_transfer : WindowTransfer → GraphSize96` is Lean-checked.

One difference from the note. The note selects `B` at random with mean size `b₀ = sλm` and
uses `E b(b − 1) ≤ b₀²`. Here `B` is any subset of the left half of exactly `⌈b₀⌉` points
when `Q₀ ≥ 0`, and of exactly `⌊b₀⌋` points when `Q₀ < 0`
(`card_lt_of_signed_collision`). The sign matters because `Q₀` is a signed count: the
term `|B|·Q₀/b₀` must be at least `Q₀`. The slack of (12), `r g_* λ m` per point, pays for
the error `18000 m^(29/16)` of (11) in both cases (`error_le`: it is at most half of
`b₀ · r g_* λ m`, with `g_* = Row.peak = 491/25`, `r = 1/100`, `s = 48`).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (adjacentPairs edgeFreeQuadruples)

noncomputable section

/-- **(12), the statement of brief B3d.** For an independent seed `S ⊆ U` of size
`⌈(1 − λ)m⌉` in a refined graph (the hypotheses of `graph_size_96`) and every point
`x ∈ U ∖ S` of the left half: `F_x − Q₀/b₀ > (s + r g_*) λ m` with `s = 48`, `r = 1/100`,
`g_* = Row.peak`, `b₀ = 48 λ m`, `F_x = Row.score M λ S x` and `Q₀ = signedMissing M λ S`. -/
def WindowTransfer : Prop :=
  ∀ {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ} {lam : ℝ} {x : ℕ}
    (_hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (_hU : U ⊆ host M)
    (_hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (_hedges : ((adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (_hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (_hlam0 : 4 / 10 ^ 6 ≤ lam) (_hlam1 : lam ≤ 1 / 100)
    (_hSU : S ⊆ U) (_hind : G.IsIndepSet (S : Set ℕ)) (_hk : S.card = seedSize M lam)
    (_hx : x ∈ U \ S) (_hleft : 2 * x ≤ M + 1),
    (48 + Row.peak / 100) * (lam * Real.sqrt M) <
      Row.score M lam S x - signedMissing M lam S / (48 * lam * Real.sqrt M)

/- ## The selection -/

/-- The selection step with a signed `Q` and an error term. If every point of `E` has local
score above `b + ρ + Q/b`, every `B ⊆ E` has total score at most `|B|(|B| − 1) + Q + Err`,
and `Err ≤ (b/2)ρ`, then `|E| < b`. Take `⌈b⌉` points when `Q ≥ 0` and `⌊b⌋` points when
`Q < 0`. -/
theorem card_lt_of_signed_collision {E : Finset ℕ} {b ρ Q Err : ℝ} {F : ℕ → ℝ}
    (hb : 2 ≤ b) (hρ : 0 ≤ ρ) (herr : Err ≤ b / 2 * ρ)
    (hlocal : ∀ x ∈ E, b + ρ + Q / b < F x)
    (hcount : ∀ B ⊆ E, ∑ x ∈ B, F x ≤ (B.card : ℝ) * ((B.card : ℝ) - 1) + Q + Err) :
    (E.card : ℝ) < b := by
  by_contra! h
  have hb0 : 0 < b := by linarith
  rcases le_or_gt 0 Q with hQ | hQ
  · obtain ⟨B, hBE, hB⟩ := exists_subset_card_eq (Nat.ceil_le.mpr h)
    have hbB : b ≤ (B.card : ℝ) := hB ▸ Nat.le_ceil b
    have hBpos : 0 < (B.card : ℝ) := hb0.trans_le hbB
    have hprev : (B.card : ℝ) - 1 < b := by
      rw [hB]
      linarith [Nat.ceil_lt_add_one hb0.le]
    have hprod : (B.card : ℝ) * ((B.card : ℝ) - 1) < B.card * b :=
      mul_lt_mul_of_pos_left hprev hBpos
    have hQ' : Q ≤ (B.card : ℝ) * (Q / b) := by
      calc Q = b * (Q / b) := by field_simp
        _ ≤ B.card * (Q / b) := mul_le_mul_of_nonneg_right hbB (div_nonneg hQ hb0.le)
    have hρ' : b / 2 * ρ ≤ (B.card : ℝ) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hρ
    have hsum := sum_le_sum (fun x (hx : x ∈ B) => (hlocal x (hBE hx)).le)
    simp only [sum_const, nsmul_eq_mul] at hsum
    linarith only [hprod, hQ', hρ', hsum, hcount B hBE, herr]
  · have hfl : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0.le
    have hle : ⌊b⌋₊ ≤ E.card := by exact_mod_cast hfl.trans h
    obtain ⟨B, hBE, hB⟩ := exists_subset_card_eq hle
    have hBb : (B.card : ℝ) ≤ b := hB ▸ hfl
    have hprev : b - 1 < (B.card : ℝ) := by
      rw [hB]
      linarith [Nat.lt_floor_add_one b]
    have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hprod : (B.card : ℝ) * ((B.card : ℝ) - 1) ≤ B.card * (b - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hB0
    have hQ' : Q ≤ (B.card : ℝ) * (Q / b) := by
      calc Q = b * (Q / b) := by field_simp
        _ ≤ B.card * (Q / b) :=
          mul_le_mul_of_nonpos_right hBb (div_nonpos_of_nonpos_of_nonneg hQ.le hb0.le)
    have hρ' : b / 2 * ρ ≤ (B.card : ℝ) * ρ :=
      mul_le_mul_of_nonneg_right (by linarith) hρ
    have hsum := sum_le_sum (fun x (hx : x ∈ B) => (hlocal x (hBE hx)).le)
    simp only [sum_const, nsmul_eq_mul] at hsum
    linarith only [hprod, hQ', hρ', hsum, hcount B hBE, herr, hprev, hb]

/-- The error of (11) against the slack of (12):
`18000 m^(29/16) ≤ (b₀/2) · r g_* λ m` for `m ≥ 2^256` and `λ ≥ 4·10⁻⁶`. With `m = t^32`
this is `18000 ≤ (2946/625) λ² t^6`, and `(2946/625)·(4·10⁻⁶)²·2^48 > 21228`. -/
theorem error_le {m lam : ℝ} (hm : (2 : ℝ) ^ 256 ≤ m) (hlam0 : 4 / 10 ^ 6 ≤ lam) :
    18000 * m ^ (29 / 16 : ℝ) ≤ 48 * lam * m / 2 * (Row.peak / 100 * (lam * m)) := by
  obtain ⟨ht, h32, -, -, h58, -⟩ := root_facts hm
  set t := m ^ (1 / 32 : ℝ)
  rw [h58, h32]
  have hpk : Row.peak = 491 / 25 := rfl
  rw [hpk]
  have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht
  have h1 : ((4 : ℝ) / 10 ^ 6) ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ (by norm_num) hlam0 2
  have h2 : ((2 : ℝ) ^ 8) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by norm_num) ht 6
  have h3 : ((4 : ℝ) / 10 ^ 6) ^ 2 * ((2 : ℝ) ^ 8) ^ 6 ≤ lam ^ 2 * t ^ 6 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : (18000 : ℝ) ≤ 2946 / 625 * (lam ^ 2 * t ^ 6) := by
    have : (18000 : ℝ) ≤ 2946 / 625 * (((4 : ℝ) / 10 ^ 6) ^ 2 * ((2 : ℝ) ^ 8) ^ 6) := by
      norm_num
    linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ t ^ 58 by positivity)
  have e : 48 * lam * t ^ 32 / 2 * (491 / 25 / 100 * (lam * t ^ 32)) =
      2946 / 625 * (lam ^ 2 * t ^ 6) * t ^ 58 := by ring
  rw [e]
  exact h5

/-- **The left half.** Fewer than `b₀ = 48 λ m` points of `U ∖ S` lie in the left half
`2x ≤ M + 1`, from (11) and (12). -/
theorem left_card_lt (transfer : WindowTransfer) {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    {lam : ℝ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((adjacentPairs G U).card : ℝ) ≤ 2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (hlam0 : 4 / 10 ^ 6 ≤ lam) (hlam1 : lam ≤ 1 / 100)
    (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hk : S.card = seedSize M lam) :
    ((((U \ S).filter fun x => 2 * x ≤ M + 1).card : ℝ)) < 48 * lam * Real.sqrt M := by
  have hlam : 0 < lam := lt_of_lt_of_le (by norm_num) hlam0
  have hm0 : (0 : ℝ) ≤ Real.sqrt M := Real.sqrt_nonneg _
  refine card_lt_of_signed_collision (F := fun x => Row.score M lam S x)
    (ρ := Row.peak / 100 * (lam * Real.sqrt M)) (Q := signedMissing M lam S)
    (Err := 18000 * Real.sqrt M ^ (29 / 16 : ℝ)) ?_ ?_ (error_le hm hlam0) ?_ ?_
  · have h1 : 48 * ((4 : ℝ) / 10 ^ 6) * 2 ^ 256 ≤ 48 * lam * Real.sqrt M := by gcongr
    have h2 : (2 : ℝ) ≤ 48 * ((4 : ℝ) / 10 ^ 6) * 2 ^ 256 := by norm_num
    linarith
  · have hpk : Row.peak = 491 / 25 := rfl
    rw [hpk]
    positivity
  · intro x hx
    obtain ⟨hxE, hleft⟩ := mem_filter.mp hx
    have h := transfer hm hU hn hedges hquads hlam0 hlam1 hSU hind hk hxE hleft
    linarith only [h]
  · intro B hB
    exact signed_collision_le_18000 hm hU hn hedges hquads hlam hSU hind
      (hB.trans (filter_subset _ _))

/- ## The reflection `a ↦ M + 1 − a` -/

private def reflect (M x : ℕ) : ℕ := M + 1 - x

private lemma reflect_mem {M x : ℕ} (hx : x ∈ host M) : reflect M x ∈ host M := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hx
  apply mem_Icc.mpr
  unfold reflect
  omega

private lemma reflect_reflect {M x : ℕ} (hx : x ∈ host M) : reflect M (reflect M x) = x := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hx
  unfold reflect
  omega

private lemma reflect_inj (M : ℕ) : Set.InjOn (reflect M) (host M : Set ℕ) := by
  intro a ha b hb hab
  obtain ⟨_, ha'⟩ := mem_Icc.mp ha
  obtain ⟨_, hb'⟩ := mem_Icc.mp hb
  unfold reflect at hab
  omega

private lemma image_reflect_subset {M : ℕ} {U : Finset ℕ} (hU : U ⊆ host M) :
    U.image (reflect M) ⊆ host M :=
  image_subset_iff.mpr fun _ hx => reflect_mem (hU hx)

private lemma reflect_mem_of_image {M x : ℕ} {U : Finset ℕ} (hU : U ⊆ host M)
    (hx : x ∈ U.image (reflect M)) : reflect M x ∈ U := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  rwa [reflect_reflect (hU ha)]

private lemma mem_adjacentPairs {G : SimpleGraph ℕ} {U : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ adjacentPairs G U ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ G.Adj p.1 p.2 := by
  simp [adjacentPairs]

private lemma mem_edgeFreeQuadruples {G : SimpleGraph ℕ} {U : Finset ℕ} {q : ℕ × ℕ × ℕ × ℕ} :
    q ∈ edgeFreeQuadruples G U ↔ q ∈ additiveQuadruples U ∧
      G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ) := by
  simp [edgeFreeQuadruples]

private lemma indep_image_reflect {M : ℕ} {G : SimpleGraph ℕ} {s : Set ℕ}
    (h : (G.comap (reflect M)).IsIndepSet s) : G.IsIndepSet (reflect M '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  exact h hx hy (fun e => hne (congrArg _ e))

/-- The reflected graph has at most as many adjacent pairs on the reflected set. -/
private lemma card_adjacentPairs_reflect_le {M : ℕ} {U : Finset ℕ} (G : SimpleGraph ℕ)
    (hU : U ⊆ host M) :
    (adjacentPairs (G.comap (reflect M)) (U.image (reflect M))).card ≤
      (adjacentPairs G U).card := by
  have hU' := image_reflect_subset hU
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (reflect M p.1, reflect M p.2))
  · intro p hp
    obtain ⟨⟨h1, h2⟩, hadj⟩ := mem_adjacentPairs.mp (mem_coe.mp hp)
    exact mem_coe.mpr (mem_adjacentPairs.mpr
      ⟨⟨reflect_mem_of_image hU h1, reflect_mem_of_image hU h2⟩, hadj⟩)
  · intro p hp q hq hpq
    obtain ⟨⟨hp1, hp2⟩, -⟩ := mem_adjacentPairs.mp (mem_coe.mp hp)
    obtain ⟨⟨hq1, hq2⟩, -⟩ := mem_adjacentPairs.mp (mem_coe.mp hq)
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (reflect_inj M (hU' hp1) (hU' hq1) hpq.1)
      (reflect_inj M (hU' hp2) (hU' hq2) hpq.2)

/-- The reflected graph has at most as many edge-free additive quadruples on the reflected
set: `(a, b, c, f) ↦ (f', c', b', a')`. -/
private lemma card_edgeFreeQuadruples_reflect_le {M : ℕ} {U : Finset ℕ} (G : SimpleGraph ℕ)
    (hU : U ⊆ host M) :
    (edgeFreeQuadruples (G.comap (reflect M)) (U.image (reflect M))).card ≤
      (edgeFreeQuadruples G U).card := by
  have hU' := image_reflect_subset hU
  apply card_le_card_of_injOn (fun q : ℕ × ℕ × ℕ × ℕ =>
    (reflect M q.2.2.2, reflect M q.2.2.1, reflect M q.2.1, reflect M q.1))
  · rintro ⟨a, b, c, f⟩ hq
    obtain ⟨hquad, hindq⟩ := mem_edgeFreeQuadruples.mp (mem_coe.mp hq)
    obtain ⟨ha, hb, hc, hf, hab, hbc, hcf, hsum⟩ := mem_additiveQuadruples.mp hquad
    have ha' := mem_Icc.mp (hU' ha)
    have hb' := mem_Icc.mp (hU' hb)
    have hc' := mem_Icc.mp (hU' hc)
    have hf' := mem_Icc.mp (hU' hf)
    refine mem_coe.mpr (mem_edgeFreeQuadruples.mpr ⟨mem_additiveQuadruples.mpr
      ⟨reflect_mem_of_image hU hf, reflect_mem_of_image hU hc, reflect_mem_of_image hU hb,
        reflect_mem_of_image hU ha, ?_, ?_, ?_, ?_⟩, ?_⟩)
    · show reflect M f < reflect M c
      unfold reflect; omega
    · show reflect M c < reflect M b
      unfold reflect; omega
    · show reflect M b < reflect M a
      unfold reflect; omega
    · show reflect M f + reflect M a = reflect M c + reflect M b
      unfold reflect; omega
    · refine Set.Pairwise.mono ?_ (indep_image_reflect hindq)
      intro x hx
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨_, by simp, rfl⟩
  · rintro ⟨a, b, c, f⟩ hq ⟨a', b', c', f'⟩ hq' heq
    obtain ⟨hquad, -⟩ := mem_edgeFreeQuadruples.mp (mem_coe.mp hq)
    obtain ⟨hquad', -⟩ := mem_edgeFreeQuadruples.mp (mem_coe.mp hq')
    obtain ⟨ha, hb, hc, hf, -⟩ := mem_additiveQuadruples.mp hquad
    obtain ⟨ha', hb', hc', hf', -⟩ := mem_additiveQuadruples.mp hquad'
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨reflect_inj M (hU' ha) (hU' ha') heq.2.2.2, reflect_inj M (hU' hb) (hU' hb') heq.2.2.1,
      reflect_inj M (hU' hc) (hU' hc') heq.2.1, reflect_inj M (hU' hf) (hU' hf') heq.1⟩

/- ## Theorem 5 (7) -/

/-- **Brief B3e: `graph_size_96` from (11) and (12).** Theorem 5 (7) of
`upper-deletion-constant/NOTES.md` §4, conditional on the window transfer (12) only: an
independent set of size at least `(1 − λ)m` forces `|U| < (1 + 96λ)m`. The seed is a
subset of exactly `⌈(1 − λ)m⌉` points of a maximum independent set; the left half of
`U ∖ S` has fewer than `48 λ m` points by `left_card_lt`, and so has the right half by
reflecting `U`, `S` and the graph. -/
theorem graph_size_96_of_transfer (transfer : WindowTransfer) : GraphSize96 := by
  classical
  intro M U G hm hU hn hedges hquads lam hlam0 hlam1 hα
  have hlam : 0 < lam := lt_of_lt_of_le (by norm_num) hlam0
  have hm0 : (0 : ℝ) ≤ Real.sqrt M := Real.sqrt_nonneg _
  -- the seed
  obtain ⟨J, hJU, hJind, hJcard⟩ := exists_indep_card_eq G U
  have hkJ : seedSize M lam ≤ J.card := by
    rw [hJcard]
    exact Nat.ceil_le.mpr hα
  obtain ⟨S, hSJ, hk⟩ := exists_subset_card_eq hkJ
  have hSU : S ⊆ U := hSJ.trans hJU
  have hind : G.IsIndepSet (S : Set ℕ) := Set.Pairwise.mono (coe_subset.mpr hSJ) hJind
  -- the left half
  have hL := left_card_lt transfer hm hU hn hedges hquads hlam0 hlam1 hSU hind hk
  -- the right half, reflected
  have hU' := image_reflect_subset hU
  have hUc : (U.image (reflect M)).card = U.card :=
    card_image_of_injOn ((reflect_inj M).mono hU)
  have hSc : (S.image (reflect M)).card = seedSize M lam :=
    (card_image_of_injOn ((reflect_inj M).mono (hSU.trans hU))).trans hk
  have hind' : (G.comap (reflect M)).IsIndepSet ((S.image (reflect M) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, rfl⟩ := mem_image.mp (mem_coe.mp hy)
    rw [SimpleGraph.comap_adj, reflect_reflect (hU (hSU ha)), reflect_reflect (hU (hSU hb))]
    exact hind ha hb (fun e => hne (congrArg _ e))
  have hn' : ((U.image (reflect M)).card : ℝ) ≤ 2 * Real.sqrt M := by rwa [hUc]
  have hedges' : ((adjacentPairs (G.comap (reflect M)) (U.image (reflect M))).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M) :=
    (Nat.cast_le.mpr (card_adjacentPairs_reflect_le G hU)).trans hedges
  have hquads' :
      4 * ((edgeFreeQuadruples (G.comap (reflect M)) (U.image (reflect M))).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2) := by
    have h : ((edgeFreeQuadruples (G.comap (reflect M)) (U.image (reflect M))).card : ℝ) ≤
        (edgeFreeQuadruples G U).card :=
      Nat.cast_le.mpr (card_edgeFreeQuadruples_reflect_le G hU)
    linarith only [h, hquads]
  have hR := left_card_lt transfer hm hU' hn' hedges' hquads' hlam0 hlam1
    (image_subset_image hSU) hind' hSc
  have hRle : ((U \ S).filter fun x => ¬ 2 * x ≤ M + 1).card ≤
      ((U.image (reflect M) \ S.image (reflect M)).filter fun x => 2 * x ≤ M + 1).card := by
    apply card_le_card_of_injOn (reflect M)
    · intro x hx
      obtain ⟨hxE, hxR⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hxU, hxS⟩ := mem_sdiff.mp hxE
      have hxH := hU hxU
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image_of_mem _ hxU, ?_⟩, ?_⟩)
      · intro h
        obtain ⟨y, hy, he⟩ := mem_image.mp h
        exact hxS ((reflect_inj M (hU (hSU hy)) hxH he) ▸ hy)
      · have := (mem_Icc.mp hxH).2
        unfold reflect
        omega
    · exact (reflect_inj M).mono fun x hx => hU (mem_sdiff.mp (mem_filter.mp hx).1).1
  -- count
  have hparts := card_filter_add_card_filter_not (s := U \ S) (fun x => 2 * x ≤ M + 1)
  have hsplit : (U \ S).card + S.card = U.card := card_sdiff_add_card_eq_card hSU
  have hparts' : (((U \ S).filter fun x => 2 * x ≤ M + 1).card : ℝ) +
      ((U \ S).filter fun x => ¬ 2 * x ≤ M + 1).card + S.card = U.card := by
    exact_mod_cast (by omega : ((U \ S).filter fun x => 2 * x ≤ M + 1).card +
      ((U \ S).filter fun x => ¬ 2 * x ≤ M + 1).card + S.card = U.card)
  have hRle' : (((U \ S).filter fun x => ¬ 2 * x ≤ M + 1).card : ℝ) ≤
      ((U.image (reflect M) \ S.image (reflect M)).filter fun x => 2 * x ≤ M + 1).card :=
    Nat.cast_le.mpr hRle
  -- `k = ⌈(1 − λ)m⌉ ≤ m`, since `λ m ≥ 1`
  have hlm : 1 ≤ lam * Real.sqrt M := by
    have h1 : ((4 : ℝ) / 10 ^ 6) * 2 ^ 256 ≤ lam * Real.sqrt M := by gcongr
    have h2 : (1 : ℝ) ≤ ((4 : ℝ) / 10 ^ 6) * 2 ^ 256 := by norm_num
    linarith
  have hkm : (S.card : ℝ) < (1 - lam) * Real.sqrt M + 1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm0)
  linarith only [hparts', hRle', hL, hR, hlm, hkm]

end

end ErdosSwarm.Erdos530Gap78
