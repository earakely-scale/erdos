import ErdosSwarm.Erdos530Gap103.Main

/-!
# Proof plan for the 77/78 upper bound in Erdős #530

Target: `visible_gap_78 : ∀ N, 2 ^ 720 ≤ N → ℓ(N) < (77/78)·√N`, against the Formal
Conjectures function `Erdos530FC.ell` (the same function as `visible_gap_103`).

Source: `experiments/erdos530/upper-smaller-k2/NOTES.md` (Theorems 1–2, the `R = 32` row),
which uses the cover machinery of `upper-new-cover/` and the graph estimates of
`upper-deletion-constant/` (Lemma 3, Theorem 5). The tail is taken from the graph
exponential moment of `upper-threshold/NOTES.md` §5 (Lemma 2), the statement of the
claimed task t-74d6da052f, instead of the martingale Lemma 4; see `PLAN.md` for the check
that the `77/78` row closes with it.

**Nothing here is an unconditional result.** Every declaration whose proof is `sorry` is an
outstanding proof task, listed with its brief, source and estimate in `PLAN.md`. The
library root does not import this file (the axiom check rejects `sorry`).

* Stage 1 (`K = 7` cover): `score`, `second_occurrence`, `missing_energy`, `rounding`,
  `grid_lower`, `seed_lower`, then `few_outsiders_of_inputs`, `cover_7_of_inputs`. With
  the accepted canonical `container_tail` and the accepted `entropy_and_error_103` this
  already gives `visible_gap_89_of_inputs` (`88/89` at `2^720`).
* Stage 2 (`77/78`): `indep_tail`, `refined_count`, `refined_leaf`, `graph_size_96`,
  `pair_tail_78`, then `visible_gap_78_of_inputs`.

Reused unchanged (accepted, imported): `Erdos530Gap103.incidence`, `exceptional_card_32`,
`leaf_census`, `leaf_count`, `initialFamily`, `entropy_and_error_103`, `tau`, `coord`,
`iso`, `isoR`, `adjacentPairs`, `edgeFreeQuadruples`, `leaves`, `recordLog`, and from
`Erdos530Gap`: `container_tail`, `bernoulli_card_hoeffding`, `trim_survivors`,
`ell_lt_of_host`, `deletionLaw`, `deleted`, `containsSidon`, `seedSize`, `coverLog`,
`additiveQuadruples`, `card_le_of_few_additiveQuadruples`.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset MeasureTheory ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

/- ## Constants and definitions of `upper-smaller-k2/NOTES.md` §1 -/

/-- The deficit `τ = 1/32` (shared with the 102/103 row). -/
abbrev tau : ℝ := Erdos530Gap103.tau

/-- The covering coefficient of Theorem 1 of the note. -/
def K : ℝ := 7

/-- The exceptional coefficient `s = 7999/1000` of §1. -/
def sCoef : ℝ := 7999 / 1000

/-- The allowance `ε = 1/1250` of §1 (as in the 102/103 row). -/
def eps : ℝ := 1 / 1250

/-- The kernel `W` of §1 (`q = 24`, `H = 5`, `β = 3/10`): a tent of width `5` and area
`7/10` plus a tent of width `1/24` and area `3/10`. -/
def kernel (y : ℝ) : ℝ :=
  7 / 10 / 5 * max 0 (1 - |y| / 5) + 3 / 10 * 24 * max 0 (1 - 24 * |y|)

/-- Heights (in thousandths) of the left endpoint profile at `j/2`, `j = 0, …, 8`. -/
def profileHeights : List ℝ := [1000, 650, 463, 330, 228, 146, 77, 16, 0]

/-- The left endpoint profile: linear interpolation of `profileHeights`, zero from `4` on
and left of `0`. -/
def profile (y : ℝ) : ℝ :=
  if y < 0 ∨ 4 ≤ y then 0
  else
    (profileHeights.getD ⌊2 * y⌋₊ 0 * (1 - (2 * y - ⌊2 * y⌋₊)) +
      profileHeights.getD (⌊2 * y⌋₊ + 1) 0 * (2 * y - ⌊2 * y⌋₊)) / 1000

/-- `ψ` on `[0, 32]`: the profile and its reflection; zero outside. -/
def psi (y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ 32 then profile y + profile (32 - y) else 0

/-- The score (1) of an incidence of the outsider at `t` with the seed point at `y`, whose
transported seed point is `gy`: complementary endpoint weights when `gy` is in the host,
the full kernel weight otherwise. -/
def score (t y gy : ℝ) : ℝ :=
  if 0 ≤ gy ∧ gy ≤ 32 then kernel (y - t) / 2 * (1 + psi t - psi gy) else kernel (y - t)

/-- `Q` of §1 for the new kernel: the weight of the positive integers that are not
differences of `S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

/- ## Stage 1, lemma 1: charging (§1, equation (1) and the sum before (2)) -/

/-- **Brief A1.** The scores of all incidences of `B × S` are paid by the missing weight
and the discarded incidences. A repeated distance `|x − a|` occurs exactly twice in `P`,
at `(x, a)` and its partner `(g_x a, g_x x)`; the two scores add to `W`, since the profile
differences cancel. Analogue of `Erdos530Gap103.second_occurrence` with no charge term. -/
theorem second_occurrence {M : ℕ} {S B : Finset ℕ} {P : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hS : S ⊆ host M) (hB : B ⊆ host M \ S) (hP : P ⊆ B ×ˢ S)
    (hD : ∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
    (hg : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
        (p'.1 : ℤ) = Erdos530Gap103.iso (g p.1) p.2 ∧
          (p'.2 : ℤ) = Erdos530Gap103.iso (g p.1) p.1) :
    ∑ x ∈ B, ∑ a ∈ S, score (Erdos530Gap103.coord M x) (Erdos530Gap103.coord M a)
        (Erdos530Gap103.coord M (Erdos530Gap103.iso (g x) a)) ≤
      missingWeight M S + kernel 0 * ((B ×ˢ S) \ P).card := by
  sorry

/- ## Stage 1, lemma 2: the missing energy (§1, the display before (2)) -/

/-- **Brief A2.** Each positive difference of the Sidon set occurs once; the right-endpoint
sum of the decreasing kernel over all positive integers is at most `M/64`. Same proof as
`Erdos530Gap103.missing_energy` for the new kernel (generalise that proof over the kernel
rather than copying it). -/
theorem missing_energy {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missingWeight M S +
        ∑ a ∈ S, ∑ a' ∈ S, kernel (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0 := by
  sorry

/- ## Stage 1, lemma 3: the lower bound at every centre (§2) -/

/-- The kernel at the grid difference `n` (mesh `1/24`). -/
def gridWeight (n : ℤ) : ℝ := kernel ((n : ℝ) / 24)

/-- `f_i`: the least value of `ψ` at the host nodes `i − 1, i, i + 1`. -/
def fLow (i : ℤ) : ℝ :=
  min (if 1 ≤ i then psi (((i - 1 : ℤ) : ℝ) / 24) else 1)
    (min (psi ((i : ℝ) / 24)) (if i + 1 ≤ 768 then psi (((i + 1 : ℤ) : ℝ) / 24) else 1))

/-- `e_r`: the left profile at `max(0, r − 2)/24`. -/
def eProf (r : ℤ) : ℝ := profile (((max 0 (r - 2) : ℤ) : ℝ) / 24)

/-- The node score of §2 at node `j` for the centre `i` and the peak `peak`: `none` is the
row with zero profile; `some (right, k)` is a profile at the rounded endpoint `k`, extending
rightward (`right`) or leftward. Exterior nodes (`r < 0`) get the full weight. -/
def nodeScore (i : ℤ) (peak : Option (Bool × ℤ)) (j : ℤ) : ℝ :=
  match peak with
  | none => gridWeight (j - i) * (1 + fLow i) / 2
  | some (right, k) =>
    let r := if right then j - k else k - j
    if r < 0 then gridWeight (j - i) else gridWeight (j - i) * (1 + fLow i - eProf r) / 2

/-- The peaks allowed by `g(t) ∈ [0, 32]`: `k ≤ i` rightward, `k ≥ i` leftward. -/
def Admissible (i : ℤ) : Option (Bool × ℤ) → Prop
  | none => True
  | some (right, k) => if right then k ≤ i else i ≤ k

/-- **Brief A3a (rounding).** The common rounding `j = ⌊24 y + V⌋` with one uniform `V`
keeps the expected grid energy and lowers the expected score; some `V` does at least as
well as the mean. Analogue of `Erdos530Gap103.rounding`. -/
theorem rounding {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32)
    (neg : Bool) (r : ℝ) (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    ∃ (J : ι → ℤ) (i : ℤ) (peak : Option (Bool × ℤ)),
      (∀ a ∈ S, J a ∈ Icc (0 : ℤ) 768) ∧ i ∈ Icc (0 : ℤ) 768 ∧ Admissible i peak ∧
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') +
          2 * sCoef * w * ∑ a ∈ S, nodeScore i peak (J a) ≤
        w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
          2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a)) := by
  sorry

/-- **Brief A3b (grid certificate).** For every centre, every admissible peak (all
translates and both orientations, and the zero-profile row), every nonnegative grid mass of
total at least `31 − 10⁻⁵` has `uᵀGu + 2 s Zᵀu ≥ 32 + 15/1000`: inequality (3) with the
block charges of `upper-smaller-k2/check.py` (14,550 blocks), checked by the kernel. -/
theorem grid_lower (u : ℤ → ℝ) (hu : ∀ j ∈ Icc (0 : ℤ) 768, 0 ≤ u j)
    (hmass : 31 - 1 / 10 ^ 5 ≤ ∑ j ∈ Icc (0 : ℤ) 768, u j)
    {i : ℤ} (hi : i ∈ Icc (0 : ℤ) 768) {peak : Option (Bool × ℤ)} (hpeak : Admissible i peak) :
    32 + 15 / 1000 ≤
      ∑ j ∈ Icc (0 : ℤ) 768, ∑ k ∈ Icc (0 : ℤ) 768, u j * u k * gridWeight (j - k) +
        2 * sCoef * ∑ j ∈ Icc (0 : ℤ) 768, u j * nodeScore i peak j := by
  sorry

/-- **Brief A3c.** §2: the reverse strict inequality of (2) at every centre, from
`rounding` and `grid_lower` (as `Erdos530Gap103.seed_lower` from its two parts). -/
theorem seed_lower {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ)
    (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    32 + 14 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a)) := by
  sorry

/- ## Stage 1: the `K = 7` cover (Theorem 1 of the note) -/

/-- The new inputs of the outsider bound; `Erdos530Gap103.incidence` is reused. -/
structure OutsiderInputs : Prop where
  charging : type_of% @second_occurrence
  energy : type_of% @missing_energy
  lower : type_of% @seed_lower.{0}

/-- **Brief A4.** §1–2 for `R = 32`: fewer than `(s + ε) τ m` outsiders. As
`Erdos530Gap103.few_outsiders_of_inputs`, with `Erdos530Gap103.incidence`; for `x` in no
repeated pair replace `g x` by the identity, so `g_x(x)` is in the host (needed by
`seed_lower`); the arithmetic is (2) with `R + 14/1000`. -/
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
  sorry

/-- The inputs of the cover. -/
structure CoverInputs : Prop extends OutsiderInputs

/-- **Brief A4 (continued).** Theorem 1 of the note at `τ = 1/32`, `K = 7`, for
`√M ≥ 2^240`: as `Erdos530Gap103.cover_35_4_of_inputs` (same initial family, level and
count), with `few_outsiders_of_inputs` above. -/
theorem cover_7_of_inputs (inputs : CoverInputs) {M : ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) :
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤
        Real.exp (coverLog M tau + Erdos530Gap103.recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C := by
  sorry

/- ## Stage 1 milestone: `88/89` with the canonical deletion -/

/-- **Brief A5.** With the `K = 7` cover, the accepted canonical `container_tail` and the
accepted `entropy_and_error_103` (same `gap`, `tail`, `reserve`), at
`δ = (τ + g)/(1 − 7τ) = 31263/781250`, `η = 10⁻⁹`, `M = ⌊N/(1 − δ − η)⌋`:
`(31/32)² < (1 − δ − η)(88/89)²`. A copy of the host part of
`Erdos530Gap103.visible_gap_103_of_inputs` with `K = 7`. -/
theorem visible_gap_89_of_inputs (inputs : CoverInputs) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (88 / 89) * Real.sqrt N := by
  sorry

/- ## Stage 2: the doubled deletion (`upper-deletion-constant/` Lemma 3 and Theorem 5) -/

/-- **Brief B1.** The tail of the independence number of the retained graph, from the graph
exponential moment (t-74d6da052f, `upper-threshold/NOTES.md` §5 Lemma 2) and Markov's
inequality, transferred from the sum over subsets to `deletionLaw` (deletion probability
`p`, retention `q = 1 − p`). -/
theorem indep_tail {Ω U : Finset ℕ} (hU : U ⊆ Ω) (G : SimpleGraph ℕ) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {y : ℝ} (hy : 1 < y) (t : ℝ) :
    let q := 1 - (p : ℝ)
    let A := 1 - q + q * y
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * y
    (deletionLaw Ω p).real
        {ω | t ≤ ((G.induce ((U \ deleted Ω ω : Finset ℕ) : Set ℕ)).indepNum : ℝ)} ≤
      y ^ (-t) * (A ^ 2 / B) ^ (G.induce (U : Set ℕ)).indepNum * (B / A) ^ U.card := by
  sorry

/-- The refinement level `L = ⌈m^(5/32)⌉` of Theorem 5. -/
def level532 (m : ℝ) : ℕ := ⌈m ^ (5 / 32 : ℝ)⌉₊

/-- The log count (6) of the refined pairs in one container. -/
def refinedLog (m : ℝ) : ℝ := 24 * m ^ (27 / 32 : ℝ) * (1 + 5 / 16 * Real.log m)

open ErdosSwarm.Erdos530Gap.Refinement in
/-- **Brief B2.** The count (6) of Theorem 5: at most `24 m^(27/32)(1 + (5/16) log m)` in
log, by the positive-answer and query bounds at level `L` (as `leaf_count`, which does the
level `⌈m^(1/8)⌉`). -/
theorem refined_count {M : ℕ} {C : Finset ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) :
    ((Erdos530Gap103.leaves C (level532 (Real.sqrt M))).card : ℝ) ≤
      Real.exp (refinedLog (Real.sqrt M)) := by
  sorry

open ErdosSwarm.Erdos530Gap.Refinement in
/-- **Brief B2 (continued).** The record bound `|F| ≤ 64 m^(27/32)` of (6), and that every
Sidon subset of `C` follows its leaf. -/
theorem refined_leaf {M : ℕ} {C I : Finset ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let L := (follow C (level532 (Real.sqrt M)) I).1.leaf
    L ∈ Erdos530Gap103.leaves C (level532 (Real.sqrt M)) ∧ L.follows I ∧
      L.fixed ∪ L.live ⊆ C ∧ Disjoint L.fixed L.live ∧
      (L.fixed.card : ℝ) ≤ 64 * Real.sqrt M ^ (27 / 32 : ℝ) := by
  sorry

/-- **Brief B3.** Theorem 5 (7) of `upper-deletion-constant/NOTES.md`: a large independent
set forces a small vertex set. The hypotheses are the conclusions of the accepted
`leaf_census` at level `L = ⌈m^(5/32)⌉` for a container of size at most `2m`. Split into
B3a–B3e in `PLAN.md` ((8)–(10), the signed count (11), the uniform window transfer (12),
the random selection and reflection). -/
theorem graph_size_96 {M : ℕ} {U : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    {lam : ℝ} (hlam0 : 4 / 10 ^ 6 ≤ lam) (hlam1 : lam ≤ 1 / 100)
    (hα : (1 - lam) * Real.sqrt M ≤ (G.induce (U : Set ℕ)).indepNum) :
    (U.card : ℝ) < (1 + 96 * lam) * Real.sqrt M := by
  sorry

/- ## Stage 2: constants and the final estimate (`upper-smaller-k2/NOTES.md` §3) -/

/-- `δ = 0.036925` (table of §3, row `R = 32`, `N ≥ 2^720`). -/
def delta : unitInterval := ⟨36925 / 10 ^ 6, by constructor <;> norm_num⟩

/-- `η = 10⁻⁹`: the slack of the host size, as in the 102/103 row. -/
def eta : ℝ := 1 / 10 ^ 9

/-- `M = ⌊N/(1 − δ − η)⌋`. -/
def host78 (N : ℕ) : ℕ := ⌊(N : ℝ) / (1 - (delta : ℝ) - eta)⌋₊

/-- The tilt `y = 1.0003` of the exponential moment. -/
def tilt : ℝ := 10003 / 10000

/-- **Brief B4.** The finite estimate at `m ≥ 2^360`: for every admissible pair (independence
number `α`, vertex count `n`) the union over all cover members and refined pairs of the
tail of `α(G_q) ≥ k − 64 m^(27/32)` is below `1/4`. Admissibility is the interval bound,
the outer width `1 + 7τ`, and (7). Affine in `λ` after taking logs, so the two endpoints
`λ₀ = 4·10⁻⁶` and `λ* = 7/(96·32)` suffice; see `PLAN.md`. -/
theorem pair_tail_78 {M : ℕ} (hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) {α n : ℕ}
    (hα : (α : ℝ) ≤ (1 + 52 * Real.sqrt M ^ (-(1 / 8 : ℝ))) * Real.sqrt M)
    (hn : (n : ℝ) ≤ (1 + K * tau) * Real.sqrt M)
    (hsize : ∀ lam : ℝ, 4 / 10 ^ 6 ≤ lam → lam ≤ 1 / 100 →
      (1 - lam) * Real.sqrt M ≤ α → (n : ℝ) < (1 + 96 * lam) * Real.sqrt M) :
    let q := 1 - (delta : ℝ)
    let A := 1 - q + q * tilt
    let B := (1 - q) ^ 2 + (1 - (1 - q) ^ 2) * tilt
    Real.exp (coverLog M tau + Erdos530Gap103.recordLog (Real.sqrt M) +
        refinedLog (Real.sqrt M)) *
      (tilt ^ (-((seedSize M tau : ℝ) - 64 * Real.sqrt M ^ (27 / 32 : ℝ))) *
        (A ^ 2 / B) ^ α * (B / A) ^ n) < 1 / 4 := by
  sorry

/-- The new inputs of the 77/78 bound. -/
structure Inputs : Prop extends CoverInputs where
  tail : type_of% @indep_tail
  count : type_of% @refined_count
  leaf : type_of% @refined_leaf
  size : type_of% @graph_size_96
  estimate : type_of% @pair_tail_78

/-- **Brief B5.** The assembly: cover by `cover_7_of_inputs`; inside each member refine at
level `⌈m^(5/32)⌉` (`refined_leaf`, `refined_count`, `leaf_census`); `α(G)` by
`card_le_of_few_additiveQuadruples` (edge-free quadruples `≤ 16 m^(47/32)`); `|U|` by
`graph_size_96`; tails by `indep_tail` at `y = tilt`; the union by `pair_tail_78`; the
short host by `bernoulli_card_hoeffding` as in the 102/103 row; then `trim_survivors`,
`ell_lt_of_host` and `(31/32)² < (1 − δ − η)(77/78)²`. -/
theorem visible_gap_78_of_inputs (inputs : Inputs) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N := by
  sorry

/-- The new lemmas above, collected (no further `sorry`: this is the wiring of `Main.lean`). -/
theorem inputs : Inputs where
  charging := @second_occurrence
  energy := @missing_energy
  lower := @seed_lower
  tail := @indep_tail
  count := @refined_count
  leaf := @refined_leaf
  size := @graph_size_96
  estimate := @pair_tail_78

/-- **The target.** ℓ(N) < (77/78)·√N for every N ≥ 2^720, against the Formal Conjectures
`ℓ` (the function of `visible_gap_103`). Its only `sorry`s are those of the lemmas above. -/
theorem visible_gap_78 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (77 / 78) * Real.sqrt N :=
  visible_gap_78_of_inputs inputs

/-- The stage-1 milestone from the cover inputs alone. -/
theorem visible_gap_89 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (88 / 89) * Real.sqrt N :=
  visible_gap_89_of_inputs inputs.toCoverInputs

end

end ErdosSwarm.Erdos530Gap78
