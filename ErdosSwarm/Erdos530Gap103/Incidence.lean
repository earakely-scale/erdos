import ErdosSwarm.Erdos530Gap103.IncidenceDiscard

/-!
# The incidence lemma of §2 for the 102/103 upper bound in Erdős #530

Lemma 4 of the list in `ErdosSwarm/Erdos530Gap103/Assembly.lean` (§2 of
`experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`, `J = 4/3`, `H₀ = 18 m^(3/4)`):
the list of heavy isometries and the set-aside vertices come from `heavy_list`, the discard
count from `discard`, and the constants are compared here with `u = m^(1/8) ≥ 2^30`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap

/-- The comparison of constants in §2: with `u = m^(1/8) ≥ 2^30` the discard count of
`discard` at `H = 18 u⁶` is below `183 u¹⁵`. -/
private lemma discard_bound {u E Q s b r1 r2 : ℝ} (hu : (2 : ℝ) ^ 30 ≤ u) (hE0 : 0 ≤ E)
    (hE : E ≤ 101 / 20 * u ^ 9) (hQ : Q ≤ 5 * (101 / 100) ^ 3 * u ^ 11)
    (hs : s ≤ u ^ 8) (hb : b ≤ u ^ 8 / 3) (h1 : r1 ≤ u ^ 4) (h1' : 0 ≤ r1)
    (h2 : r2 ≤ 2 * u ^ 4) (h2' : 0 ≤ r2) :
    (13 / 2 + 2 * (18 * u ^ 6)) * E + 48 * Q + s * r1 + b * r2 + 2 * b ≤ 183 * u ^ 15 := by
  have hu₀ : (0 : ℝ) < u := lt_of_lt_of_le (by norm_num) hu
  have h1u : (1 : ℝ) ≤ u := le_trans (by norm_num) hu
  have t1 : s * r1 ≤ u ^ 8 * u ^ 4 := mul_le_mul hs h1 h1' (by positivity)
  have t2 : b * r2 ≤ u ^ 8 / 3 * (2 * u ^ 4) := mul_le_mul hb h2 h2' (by positivity)
  have t3 : (13 / 2 + 2 * (18 * u ^ 6)) * E ≤
      (13 / 2 + 2 * (18 * u ^ 6)) * (101 / 20 * u ^ 9) :=
    mul_le_mul_of_nonneg_left hE (by positivity)
  have e3 : (13 / 2 + 2 * (18 * u ^ 6)) * (101 / 20 * u ^ 9) =
      1313 / 40 * u ^ 9 + 909 / 5 * u ^ 15 := by ring
  have e1 : u ^ 8 * u ^ 4 = u ^ 12 := by ring
  have e2 : u ^ 8 / 3 * (2 * u ^ 4) = 2 / 3 * u ^ 12 := by ring
  have p9 : u ^ 9 ≤ u ^ 12 := pow_le_pow_right₀ h1u (by norm_num)
  have p11 : u ^ 11 ≤ u ^ 12 := pow_le_pow_right₀ h1u (by norm_num)
  have p8 : u ^ 8 ≤ u ^ 12 := pow_le_pow_right₀ h1u (by norm_num)
  have p15 : 2 ^ 90 * u ^ 12 ≤ u ^ 15 := by
    have hu3 : ((2 : ℝ) ^ 30) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu 3
    have e : u ^ 15 = u ^ 3 * u ^ 12 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hu3) (by positivity)
  have p12 : (0 : ℝ) ≤ u ^ 12 := by positivity
  linarith

/-- **The incidence lemma of §2**, row `R = 32`. -/
theorem incidence {M : ℕ} {U S B₀ : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) (hU : U ⊆ host M) (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ))
    (hedges : ((adjacentPairs G U).card : ℝ) ≤ 101 / 20 * Real.sqrt M ^ (9 / 8 : ℝ))
    (hquads : ((edgeFreeQuadruples G U).card : ℝ) ≤
      5 * (101 / 100) ^ 3 * Real.sqrt M ^ (11 / 8 : ℝ))
    (hle : (S.card : ℝ) ≤ Real.sqrt M)
    (hB₀ : B₀ ⊆ U \ S) (hb₀ : (B₀.card : ℝ) ≤ Real.sqrt M / 3) :
    ∃ Z ⊆ B₀, (Z.card : ℝ) ≤ 16 / 9 / 18 ^ 4 * Real.sqrt M ∧
      ∀ B ⊆ B₀ \ Z, ∃ (P : Finset (ℕ × ℕ)) (g : ℕ → Bool × ℤ), P ⊆ B ×ˢ S ∧
        (((B ×ˢ S) \ P).card : ℝ) ≤ 183 * Real.sqrt M ^ (15 / 8 : ℝ) ∧
        (∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs) ∧
        ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
          ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
            (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1 := by
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have _hU := hU
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt M ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ Real.rpow_pos_of_pos hm₀ _
  have hu8 : Real.sqrt M = u ^ 8 := by rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h98 : Real.sqrt M ^ (9 / 8 : ℝ) = u ^ 9 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h118 : Real.sqrt M ^ (11 / 8 : ℝ) = u ^ 11 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h158 : Real.sqrt M ^ (15 / 8 : ℝ) = u ^ 15 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hlarge : (2 ^ 30 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [← hu8]
    exact le_trans (by norm_num) hm
  rw [h98] at hedges
  rw [h118] at hquads
  rw [h158]
  rw [hu8] at hle hb₀ ⊢
  have hH : (0 : ℝ) < 18 * u ^ 6 := by positivity
  have hs0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  obtain ⟨Λ, Z, hZ, hZc, hinv, hlight, huniq⟩ := heavy_list (S := S) (B₀ := B₀) hsid hH
  refine ⟨Z, hZ, ?_, ?_⟩
  · refine hZc.trans ?_
    have hb0 : (0 : ℝ) ≤ B₀.card := Nat.cast_nonneg _
    have h1 : 3 * (B₀.card : ℝ) * (S.card + B₀.card) / (18 * u ^ 6) ^ 2 ≤
        4 / 3 / 18 ^ 2 * u ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 3 * (B₀.card : ℝ) ≤ u ^ 8 := by linarith
      calc 3 * (B₀.card : ℝ) * (S.card + B₀.card) ≤ u ^ 8 * (u ^ 8 + u ^ 8 / 3) :=
            mul_le_mul h3 (by linarith) (add_nonneg hs0 hb0) (pow_pos hu₀ 8).le
        _ = 4 / 3 / 18 ^ 2 * u ^ 4 * (18 * u ^ 6) ^ 2 := by ring
    calc (3 * (B₀.card : ℝ) * (S.card + B₀.card) / (18 * u ^ 6) ^ 2) ^ 2
        ≤ (4 / 3 / 18 ^ 2 * u ^ 4) ^ 2 := pow_le_pow_left₀
          (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb0) (add_nonneg hs0 hb0))
            (sq_nonneg _)) h1 2
      _ = 16 / 9 / 18 ^ 4 * u ^ 8 := by ring
  · intro B hBsub
    have hBB₀ : B ⊆ B₀ := fun x hx => (mem_sdiff.mp (hBsub hx)).1
    obtain ⟨P, g, hP, hcard, hD, hpart⟩ := discard (U := U) (G := G) hSU hsid hind
      (hBB₀.trans hB₀) hinv
      (fun g hg => lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (hits_mono hBB₀ g)))
        (hlight g hg))
      (fun x hx g hg g' hg' h1 h2 => huniq x (hBsub hx) g hg g' hg'
        (hits_mono hBB₀ g h1) (hits_mono hBB₀ g' h2))
    refine ⟨P, g, hP, hcard.trans ?_, hD, hpart⟩
    have hb0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
    have hb : (B.card : ℝ) ≤ u ^ 8 / 3 := (Nat.cast_le.mpr (card_le_card hBB₀)).trans hb₀
    have hr1 : √(2 * (B.card : ℝ)) ≤ u ^ 4 := by
      rw [← Real.sqrt_sq (pow_pos hu₀ 4).le]
      exact Real.sqrt_le_sqrt (by nlinarith [pow_pos hu₀ 8])
    have hr2 : √((S.card : ℝ) + B.card) ≤ 2 * u ^ 4 := by
      rw [← Real.sqrt_sq (mul_pos two_pos (pow_pos hu₀ 4)).le]
      exact Real.sqrt_le_sqrt (by nlinarith [pow_pos hu₀ 8])
    exact discard_bound hlarge (Nat.cast_nonneg _) hedges hquads hle hb hr1
      (Real.sqrt_nonneg _) hr2 (Real.sqrt_nonneg _)

end ErdosSwarm.Erdos530Gap103
