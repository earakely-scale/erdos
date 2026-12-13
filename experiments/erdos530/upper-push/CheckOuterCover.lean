import ErdosSwarm

/-! Check brief K (`outer_cover_of_host`) of the Erdős #530 marginal plan through the root. -/

open Finset ErdosSwarm.Erdos530Gap ErdosSwarm.Erdos530Marginal
open ErdosSwarm.Erdos530Gap94 (Cover)
open scoped Classical

noncomputable section

-- The row constants of `Row.lean` that `Plan.lean` states against, copied verbatim.
private def kappa' : ℝ := 1024 / 10000
private abbrev m' (M : ℕ) : ℝ := Real.sqrt M
private def LargeHost' (M : ℕ) : Prop := (2 : ℝ) ^ 512 ≤ m' M
private def target' (M : ℕ) : ℕ := seedSize M (1 - kappa')
private def outerCost' (M : ℕ) : ℝ := m' M ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
  Real.log (m' M))

-- Plan's `outer_cover`, statement verbatim, from the root export.
example {M : ℕ} (_hm : LargeHost' M) : Cover M (target' M) (24 * m' M) (outerCost' M) :=
  outer_cover_of_host _hm

-- The same statement against the root's `Row.lean` constants, and the copies agree with them.
example {M : ℕ} (_hm : ErdosSwarm.Erdos530Marginal.LargeHost M) :
    Cover M (ErdosSwarm.Erdos530Marginal.target M) (24 * ErdosSwarm.Erdos530Marginal.m M)
      (ErdosSwarm.Erdos530Marginal.outerCost M) :=
  outer_cover_of_host _hm

example : kappa' = ErdosSwarm.Erdos530Marginal.kappa := rfl
example : target' = ErdosSwarm.Erdos530Marginal.target := rfl
example : outerCost' = ErdosSwarm.Erdos530Marginal.outerCost := rfl
example : LargeHost' = ErdosSwarm.Erdos530Marginal.LargeHost := rfl

-- The three steps: K1 at the target size, K2 (leaf outputs below `24 m`), K3's log count.
example {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) :
    Cover M (target' M) (6 * ErdosSwarm.Erdos530Gap94.w M ^ 18)
      (ErdosSwarm.Erdos530Gap94.firstCost M) :=
  first_cover_ge (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hm)
    (first_size_le_target (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hm))

example {M : ℕ} (hm : (2 : ℝ) ^ 512 ≤ Real.sqrt M) {C I : Finset ℕ} (hC : C ⊆ host M)
    (hCcard : (C.card : ℝ) ≤ 6 * ErdosSwarm.Erdos530Gap94.w M ^ 18) (hIC : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) (hI : target' M ≤ I.card) :
    let P := (ErdosSwarm.Erdos530Gap.Refinement.follow C
      (ErdosSwarm.Erdos530Gap94.firstLevel M) I).1.leaf
    ((P.fixed ∪ P.live).card : ℝ) < 24 * m' M :=
  outer_leaf_size_24 hm hC hCcard hIC hsid hI

-- An instance at the smallest host of the plan's threshold scale, `M = 2^1024` (`m = 2^512`):
-- at most `exp(2^448 (362 + (225/4) log 2^512))` containers of at most `24·2^512` sites
-- cover every Sidon subset of `[1, 2^1024]` with at least `⌈(1024/10000)·2^512⌉` elements.
example : Cover (2 ^ 1024) (seedSize (2 ^ 1024) (1 - 1024 / 10000)) (24 * 2 ^ 512)
    ((2 ^ 512 : ℝ) ^ (7 / 8 : ℝ) * (74 + 12 * 24 + (81 / 4 + 3 * 24 / 2) *
      Real.log (2 ^ 512))) := by
  have hs : Real.sqrt ((2 ^ 1024 : ℕ) : ℝ) = 2 ^ 512 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ) ^ 1024 = (2 ^ 512) ^ 2 from pow_mul 2 512 2,
      Real.sqrt_sq (by positivity)]
  have h := outer_cover_of_host (M := 2 ^ 1024) hs.ge
  rwa [hs] at h

-- The exponent: `m^(7/8) = 2^448` at `m = 2^512`.
example : (2 ^ 512 : ℝ) ^ (7 / 8 : ℝ) = 2 ^ 448 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- info: 'ErdosSwarm.Erdos530Marginal.outer_cover_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.outer_cover_of_host

/-- info: 'ErdosSwarm.Erdos530Marginal.outer_leaf_size_24' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.outer_leaf_size_24

/-- info: 'ErdosSwarm.Erdos530Marginal.first_cover_ge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ErdosSwarm.Erdos530Marginal.first_cover_ge

end
