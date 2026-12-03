import ErdosSwarm.Erdos530Gap.Row
import ErdosSwarm.Erdos530Gap.Queries
import ErdosSwarm.Erdos530Gap.Kernel
import ErdosSwarm.Erdos530Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Data.Nat.Choose.Bounds

/-!
# A Lean proof plan for the finite upper bound in Erdős #530

The target at the end is the `2^512` corollary of the paper in
`experiments/erdos530/paper/gap.tex`. The appendix proves the one-step
covering with coefficient 96. The graph refinement, interval estimate,
deletion and constants are also in `experiments/erdos530/upper-canonical-deletion/NOTES.md`,
§§1–4. Here the event is the existence of a Sidon set of *exactly* the
ceiling size. This is enough for trimming and avoids rounding a strict bound.

`Data`, `Row` and `Queries` contain the shared definitions. The eight
proof obligations give their destination files in the docstrings. Their
proved versions belong in the parent `ErdosSwarm.Erdos530Gap` namespace.
`visible_gap_of_inputs` proves the implication from exactly these eight
statements, including the floors, constants and both finite union bounds.
It can be axiom-checked independently of the admitted target `visible_gap`.
This planning module is excluded from the library's root imports.

| Task | Lean declaration |
| --- | --- |
| t-114cbd9733 | `signed_collision_le` |
| t-0909382841 | `window_comparison` |
| t-7847963d1c | `row_margin` |
| t-b279020f96 | `exists_fingerprint_of_few_exceptions` |
| t-57b9bc2c34 | `refinement_path` |
| t-bd59e09971 | `refinement_accounting` |
| t-b02c908735 | `exists_deletion_kernel` |
| t-2e2421004f | `bernoulli_card_hoeffding` |

Phal and Gemini's offline `Erdos530.lean` (commit 42a01f6, Formal Conjectures
PR #8984) uses integer intervals and private declarations. The displayed
interfaces use natural intervals, so additive equalities take the form
`a + b = x + c`. Their `container_covering` supplies the support packing
and sampling argument. Its exceptional-point estimate uses different
constants, and its `single_container_percolation` uses a different deletion
argument. The five-window estimate and the graph refinement come from the
swarm paper. Park's Theorem 1 and Bailleul–Riblet §2 concern the lower bound.
[Phal and Gemini, Lean source](https://github.com/shubhamphal/erdos-530/blob/42a01f6/Erdos530.lean) ·
[Park](https://doi.org/10.5281/zenodo.24528338) ·
[Bailleul and Riblet](https://arxiv.org/abs/2605.03181)
-/

namespace ErdosSwarm.Erdos530Gap.Plan

open Finset MeasureTheory ProbabilityTheory

noncomputable section

set_option exponentiation.threshold 1024

/- The one-step covering. -/

/-- `SignedCount.lean`. A signed displacement represented by the seed gives an
ordered triple at `x`. For the other displacements, each ordered pair of distinct
points of `B` collides at most once across both signs. -/
theorem signed_collision_le {M : ℕ} {τ : ℝ} {S B : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M τ S) :
    ∑ x ∈ B, (Row.score M τ S x - Row.peak * (τ * Real.sqrt M / 10000)) ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + Row.missing M τ S := by
  sorry

/-- `WindowComparison.lean`. The appendix's inequality (certificate).
Use the diagonal plus the two orders of each positive difference in the window
energy. Expand the square against the two endpoint ramps. Smooth by a uniform
shift of width `10⁻¹⁰τ` and rescale to the unit interval. The squared density
error is at most `(2 - τ + 1/1000)τ`. Cauchy–Schwarz gives the square root
in `Row.lowerScore`. Phal–Gemini's `sum_winCount_sq` and
`missing_diff_weighted_le` give discrete models for the overlap calculation. -/
theorem window_comparison {M x : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ)
    (hx : x ∈ exceptional M τ S) (hleft : 2 * x ≤ M + 1) :
    Row.lowerScore τ (S.card / Real.sqrt M) (Row.position M x) ≤
      (Row.score M τ S x - Row.missing M τ S / (48 * τ * Real.sqrt M)) /
        (τ * Real.sqrt M) := by
  sorry

/-- `WindowCertificate.lean`. Exact sign test for the five rational windows.
Use the 55 bounded cells in the appendix and the last cell `z/τ ≥ 50`.
Split the two envelopes at widths and at `w = j(j+1)`, then integrate the
degree-at-most-four pieces. The smallest tabulated floor of 1000 times the
squared margin is 1165. The independent checker
`upper-large-deficit/verify_independent.py 100` evaluates the row by exact piecewise integration. -/
theorem row_margin {τ κ z : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hκ : 1 - τ ≤ κ) (hκ' : κ ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1 / 2) :
    48 + Row.peak / 10000 < Row.lowerScore τ κ z := by
  sorry

/-- Analytic and combinatorial statements from the covering appendix. -/
structure WindowBounds : Prop where
  collisions : type_of% @signed_collision_le
  comparison : type_of% @window_comparison
  margin : type_of% @row_margin

/-- If a whole half qualifies, take exactly `⌈b⌉` of its points. Then
`|B|-1 < b ≤ |B|` also for nonintegral `b`. -/
theorem card_lt_of_collision {E : Finset ℕ} {b Q : ℝ} {F : ℕ → ℝ}
    (hb : 0 < b) (hQ : 0 ≤ Q)
    (hlocal : ∀ x ∈ E, b + Q / b < F x)
    (hcount : ∀ B ⊆ E, ∑ x ∈ B, F x ≤ (B.card : ℝ) * (B.card - 1 : ℝ) + Q) :
    (E.card : ℝ) < b := by
  by_contra! h
  obtain ⟨B, hBE, hB⟩ := exists_subset_card_eq (Nat.ceil_le.mpr h)
  have hbB : b ≤ (B.card : ℝ) := hB ▸ Nat.le_ceil b
  have hBpos : 0 < (B.card : ℝ) := hb.trans_le hbB
  have hprev : (B.card : ℝ) - 1 < b := by
    rw [hB]
    linarith [Nat.ceil_lt_add_one hb.le]
  have hprod : (B.card : ℝ) * (B.card - 1 : ℝ) < B.card * b :=
    mul_lt_mul_of_pos_left hprev hBpos
  have hQ' : Q ≤ (B.card : ℝ) * (Q / b) := by
    calc Q = b * (Q / b) := by field_simp
         _ ≤ B.card * (Q / b) := mul_le_mul_of_nonneg_right hbB (div_nonneg hQ hb.le)
  have hsum := sum_le_sum (fun x (hx : x ∈ B) => (hlocal x (hBE hx)).le)
  simp only [sum_const, nsmul_eq_mul] at hsum
  linarith only [hprod, hQ', hsum, hcount B hBE]

private def reflect (M x : ℕ) : ℕ := M + 1 - x

private theorem reflect_mem {M x : ℕ} (hx : x ∈ host M) : reflect M x ∈ host M := by
  obtain ⟨h₁, h₂⟩ := mem_Icc.mp hx
  apply mem_Icc.mpr
  unfold reflect
  omega

private theorem reflect_inj (M : ℕ) : Set.InjOn (reflect M) (host M : Set ℕ) := by
  intro a ha b hb hab
  obtain ⟨_, ha'⟩ := mem_Icc.mp ha
  obtain ⟨_, hb'⟩ := mem_Icc.mp hb
  unfold reflect at hab
  omega

private theorem reflect_sum {M a b c d : ℕ} (ha : a ∈ host M) (hb : b ∈ host M)
    (hc : c ∈ host M) (hd : d ∈ host M) :
    reflect M a + reflect M b = reflect M c + reflect M d ↔ a + b = c + d := by
  simp only [host, mem_Icc] at ha hb hc hd
  unfold reflect
  omega

private theorem reflect_sidon {M : ℕ} {S : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) : IsSidon (S.image (reflect M) : Set ℕ) := by
  intro a ha b hb c hc d hd hab
  obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
  obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
  obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
  obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
  rcases hsid a' ha' b' hb' c' hc' d' hd'
    ((reflect_sum (hS ha') (hS hc') (hS hb') (hS hd')).mp hab) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private theorem reflect_triples {M x : ℕ} {S : Finset ℕ} (hS : S ⊆ host M) (hx : x ∈ host M) :
    tripleCount S x = tripleCount (S.image (reflect M)) (reflect M x) := by
  let f := reflect M
  unfold tripleCount
  apply card_bij (fun t _ => (f t.1, f t.2.1, f t.2.2))
  · rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product] at h ⊢
    obtain ⟨⟨ha, hb, hc⟩, he⟩ := h
    exact ⟨⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb, mem_image_of_mem _ hc⟩,
      (reflect_sum (hS ha) (hS hb) hx (hS hc)).mpr he⟩
  · rintro ⟨a, b, c⟩ h ⟨d, e, g⟩ h' heq
    simp only [mem_filter, mem_product] at h h'
    simp only [Prod.mk.injEq] at heq ⊢
    exact ⟨reflect_inj M (hS h.1.1) (hS h'.1.1) heq.1,
      reflect_inj M (hS h.1.2.1) (hS h'.1.2.1) heq.2.1,
      reflect_inj M (hS h.1.2.2) (hS h'.1.2.2) heq.2.2⟩
  · rintro ⟨a, b, c⟩ h
    simp only [mem_filter, mem_product] at h
    obtain ⟨⟨ha, hb, hc⟩, he⟩ := h
    obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
    obtain ⟨c', hc', rfl⟩ := mem_image.mp hc
    exact ⟨(a', b', c'), mem_filter.mpr ⟨mem_product.mpr ⟨ha', mem_product.mpr ⟨hb', hc'⟩⟩,
      (reflect_sum (hS ha') (hS hb') hx (hS hc')).mp he⟩, rfl⟩

private theorem left_half_bound (windows : WindowBounds) {M : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ) :
    (((exceptional M τ S).filter (fun x => 2 * x ≤ M + 1)).card : ℝ) <
      48 * τ * Real.sqrt M := by
  let m := Real.sqrt M
  have hm₀ : 0 < m := (div_pos (by norm_num : (0 : ℝ) < 10^14) (sq_pos_of_pos hτ)).trans_le hm
  have hM₀ : (0 : ℝ) < M := Real.sqrt_pos.mp hm₀
  have hτm : 1 ≤ τ * m := by
    have hscale := (div_le_iff₀ (sq_pos_of_pos hτ)).mp hm
    have hsq : τ ^ 2 ≤ τ := by nlinarith only [mul_nonneg hτ.le (show 0 ≤ 1 - τ by linarith)]
    linarith only [hscale, mul_le_mul_of_nonneg_left hsq hm₀.le]
  have hκ : 1 - τ ≤ S.card / m := (le_div_iff₀ hm₀).mpr (hk ▸ Nat.le_ceil _)
  have hκ' : S.card / m ≤ 1 := by
    have hc : (S.card : ℝ) < (1 - τ) * m + 1 := hk ▸
      Nat.ceil_lt_add_one (mul_nonneg (by linarith) hm₀.le)
    exact (div_le_iff₀ hm₀).mpr (by linarith only [hc, hτm])
  have hQ : 0 ≤ Row.missing M τ S := by
    apply sum_nonneg
    intro d _
    unfold Row.weight Row.beta Row.windows
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    positivity
  refine card_lt_of_collision (F := fun x => Row.score M τ S x - Row.peak * (τ * m / 10000))
    (Q := Row.missing M τ S) (by positivity) hQ ?_ ?_
  · intro x hx
    obtain ⟨hxE, hleft⟩ := mem_filter.mp hx
    have hxH := (mem_sdiff.mp (mem_filter.mp hxE).1).1
    have hx₁ := (mem_Icc.mp hxH).1
    have hz₀ : 0 ≤ Row.position M x := by
      apply div_nonneg _ hM₀.le
      have : (1 : ℝ) ≤ x := by exact_mod_cast hx₁
      linarith
    have hz : Row.position M x ≤ 1 / 2 := by
      have : 2 * (x : ℝ) ≤ M + 1 := by exact_mod_cast hleft
      exact (div_le_iff₀ hM₀).mpr (by linarith)
    have h := (windows.margin hτ hτ' hκ hκ' hz₀ hz).trans_le
      (windows.comparison hτ hτ' hm hS hsid hk hxE hleft)
    have hh := (lt_div_iff₀ (mul_pos hτ hm₀)).mp h
    change (48 + Row.peak / 10000) * (τ * m) <
      Row.score M τ S x - Row.missing M τ S / (48 * τ * m) at hh
    linarith only [hh]
  · intro B hB
    exact windows.collisions hτ hτ' hS hsid (hB.trans (filter_subset _ _))

/-- Apply the preceding three estimates on `2*x ≤ M+1`. For the other half
use `x ↦ M+1-x` on both the seed and the points. A central point is counted
at most twice, which preserves the upper bound. -/
theorem exceptional_card_lt (windows : WindowBounds) {M : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ) :
    ((exceptional M τ S).card : ℝ) < 96 * τ * Real.sqrt M := by
  let E := exceptional M τ S
  let S' := S.image (reflect M)
  have hS' : S' ⊆ host M := image_subset_iff.mpr fun _ hx => reflect_mem (hS hx)
  have hcard : S'.card = S.card := card_image_of_injOn ((reflect_inj M).mono hS)
  have hL := left_half_bound windows hτ hτ' hm hS hsid hk
  have hL' := left_half_bound windows hτ hτ' hm hS' (reflect_sidon hS hsid) (hcard.trans hk)
  let right := E.filter fun x => ¬ 2 * x ≤ M + 1
  have hR : right.card ≤ ((exceptional M τ S').filter fun x => 2 * x ≤ M + 1).card := by
    have hRH : right ⊆ host M := fun x hx =>
      (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    apply card_le_card_of_injOn (reflect M) _ ((reflect_inj M).mono hRH)
    intro x hx
    have hxH := hRH hx
    obtain ⟨hxE, hxR⟩ := mem_filter.mp hx
    obtain ⟨hxS, hxcount⟩ := mem_filter.mp hxE
    have hnot : reflect M x ∉ S' := by
      intro h
      obtain ⟨y, hy, he⟩ := mem_image.mp h
      exact (mem_sdiff.mp hxS).2 ((reflect_inj M (hS hy) hxH he) ▸ hy)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨reflect_mem hxH, hnot⟩, ?_⟩, ?_⟩
    · rwa [← reflect_triples hS hxH]
    · unfold reflect
      have := (mem_Icc.mp hxH).2
      omega
  have hparts := card_filter_add_card_filter_not (s := E) (fun x => 2 * x ≤ M + 1)
  change _ + right.card = E.card at hparts
  have hR' : (right.card : ℝ) ≤ ((exceptional M τ S').filter fun x => 2 * x ≤ M + 1).card := by
    exact_mod_cast hR
  have hparts' := congrArg (Nat.cast (R := ℝ)) hparts
  push_cast at hparts'
  change (E.card : ℝ) < 96 * τ * Real.sqrt M
  change (((E.filter fun x => 2*x ≤ M+1).card : ℝ)) < 48 * τ * Real.sqrt M at hL
  linarith only [hparts', hR', hL, hL']

/-- `Fingerprint.lean`. Phal–Gemini's `container_covering`, after their
`badSet_card_lt` input. Each support accounts for at most 27 triples and
meets at most six supports. If the rate is below one, disjoint supports
bound the miss probability by `M⁻²`, and Markov bounds the probability of
an oversized fingerprint by one half. For rate at least one take the seed. -/
theorem exists_fingerprint_of_few_exceptions {M : ℕ} {τ : ℝ} {S : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M τ)
    (hE : ((exceptional M τ S).card : ℝ) ≤ 96 * τ * Real.sqrt M) :
    ∃ T ∈ fingerprints M τ, T ⊆ S ∧ S ⊆ extension M T := by
  sorry

private theorem small_family_card {A : Finset (Finset ℕ)} {B : Finset ℕ} {k : ℕ}
    (h : ∀ T ∈ A, T ⊆ B ∧ T.card ≤ k) :
    A.card ≤ ∑ i ∈ range (k + 1), B.card ^ i := by
  calc A.card ≤ ((range (k + 1)).biUnion fun i => B.powersetCard i).card := by
         apply card_le_card
         intro T hT
         obtain ⟨hTB, hk⟩ := h T hT
         exact mem_biUnion.mpr ⟨T.card, mem_range.mpr (by omega), mem_powersetCard.mpr ⟨hTB, rfl⟩⟩
       _ ≤ ∑ i ∈ range (k + 1), (B.powersetCard i).card := card_biUnion_le
       _ ≤ _ := sum_le_sum fun i _ => by rw [card_powersetCard]; exact Nat.choose_le_pow _ _

private theorem geom_sum_le {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∑ i ∈ range (k + 1), n ^ i ≤ n ^ (k + 1) := by
  induction k with
  | zero => simpa using (show 1 ≤ n by omega)
  | succ k ih =>
    rw [sum_range_succ, pow_succ n (k + 1)]
    nlinarith only [ih, Nat.mul_le_mul_left (n ^ (k + 1)) hn]

/-- The integer fingerprint count and its exponential form, including the log loss. -/
theorem fingerprint_count {M : ℕ} {τ : ℝ} (hM : 2 ≤ M) (hτ : 0 < τ) :
    (fingerprints M τ).card ≤ M ^ (⌊2 * fingerprintRate M τ * Real.sqrt M⌋₊ + 1) ∧
      ((fingerprints M τ).card : ℝ) ≤ Real.exp (coverLog M τ) := by
  let x := 2 * fingerprintRate M τ * Real.sqrt M
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog := Real.log_nonneg hM'
  have hx : 0 ≤ x := by unfold x fingerprintRate; positivity
  have hnum : (fingerprints M τ).card ≤ M ^ (⌊x⌋₊ + 1) := by
    refine (small_family_card (B := host M) (k := ⌊x⌋₊) (fun T hT => ?_)).trans ?_
    · have ht := mem_filter.mp hT
      exact ⟨mem_powerset.mp ht.1, Nat.le_floor ht.2.1⟩
    · simpa [host] using geom_sum_le hM ⌊x⌋₊
  refine ⟨hnum, ?_⟩
  calc ((fingerprints M τ).card : ℝ) ≤ (M : ℝ) ^ (⌊x⌋₊ + 1) := by exact_mod_cast hnum
       _ = Real.exp (((⌊x⌋₊ + 1 : ℕ) : ℝ) * Real.log M) := by
         rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < (M : ℝ))]
       _ ≤ Real.exp (coverLog M τ) := by
         apply Real.exp_le_exp.mpr
         unfold coverLog
         push_cast
         exact mul_le_mul_of_nonneg_right (by change (⌊x⌋₊ : ℝ) + 1 ≤ x + 1; linarith [Nat.floor_le hx]) hlog

/-- Proposition 1.2 of the paper, indexed by actual fingerprints. -/
theorem covering96 (windows : WindowBounds) (sampling : type_of% @exists_fingerprint_of_few_exceptions)
    {M : ℕ} {τ : ℝ} (hM : 2 ≤ M)
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hm : 10 ^ 14 / τ ^ 2 ≤ Real.sqrt M) :
    ((fingerprints M τ).card : ℝ) ≤ Real.exp (coverLog M τ) ∧
    (∀ T ∈ fingerprints M τ, extension M T ⊆ host M ∧
      ((extension M T).card : ℝ) ≤ (1 + 96 * τ) * Real.sqrt M) ∧
    ∀ S ⊆ host M, IsSidon (S : Set ℕ) → S.card = seedSize M τ →
      ∃ T ∈ fingerprints M τ, T ⊆ S ∧ S ⊆ extension M T := by
  refine ⟨(fingerprint_count hM hτ).2, ?_, ?_⟩
  · intro T hT
    exact ⟨filter_subset _ _, (mem_filter.mp hT).2.2⟩
  · intro S hS hsid hk
    exact sampling hτ hτ' hm hS hsid hk (exceptional_card_lt windows hτ hτ' hm hS hsid hk).le

/- Refinement, interval estimate and kernel. -/

open Refinement

/-- `RefinementPath.lean`. Induct on the common decoder in `Queries.lean`.
On a no answer a queried pair becomes forbidden. On a yes answer the
complementary faces of its pre-query link cannot lie in the target. -/
theorem refinement_path (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let r := follow C l I
    r.2 ⊆ range (steps C) ∧ decode C l r.2 = r.1.leaf ∧ r.1.leaf.follows I ∧
      r.1.fixed ∪ r.1.live ⊆ C ∧ Disjoint r.1.fixed r.1.live ∧
      r.1.fixed.card ≤ 2 * r.2.card := by
  sorry

/-- `RefinementCounts.lean`. Charge each vanished edge to a removed endpoint
and each vanished triple to a removed vertex or to a newly inserted edge.
The insertion budgets are `2*n*l` and `6*n*l^2`. Every effective query
removes a vertex or inserts a fresh edge, so `steps C` suffices. Terminal
active quadruples have vertex degree below `l^3`, and each stored triple
has at most three completions. -/
theorem refinement_accounting (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l)
    (hI : I ⊆ C) (hsid : IsSidon (I : Set ℕ)) :
    let r := follow C l I
    l * r.2.card ≤ 16 * C.card ∧
      ∀ J ⊆ r.1.live, r.1.leaf.graph.IsIndepSet (J : Set ℕ) →
        4 * (additiveQuadruples J).card ≤ C.card * (l ^ 3 + 8 * l ^ 2) := by
  sorry

/-- The two assertions about the common five-rule decoder. -/
structure RefinementBounds : Prop where
  path : type_of% @refinement_path
  accounting : type_of% @refinement_accounting

/-- Decode all yes-index sets of size at most `⌊16 |C| / l⌋` and retain valid
leaves. Pad with a distinguished unused symbol to bound their number by
`(1 + steps C)^⌊16 |C| / l⌋`. For `m ≥ 81` the base is at most `m³`,
and `m^(1/4) ≤ l ≤ 2m^(1/4)`. -/
theorem graph_refinement (queries : RefinementBounds) {M : ℕ} {C : Finset ℕ}
    (hm : 81 ≤ Real.sqrt M) (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M) :
    ∃ A : Finset Leaf, (A.card : ℝ) ≤ Real.exp (refinementLog (Real.sqrt M)) ∧
      (∀ L ∈ A, L.valid C (Real.sqrt M)) ∧
      ∀ I ⊆ C, IsSidon (I : Set ℕ) → ∃ L ∈ A, L.follows I := by
  classical
  let m := Real.sqrt M
  let l := level m
  let u := m ^ (1 / 4 : ℝ)
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := Real.rpow_pos_of_pos hm₀ _
  have hu4 : u ^ 4 = m := by
    unfold u
    rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hu3 : (3 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide) hu₀.le
    rw [hu4]
    norm_num
    exact hm
  have hlu : u ≤ (l : ℝ) := Nat.le_ceil u
  have hl3 : 3 ≤ l := by exact_mod_cast hu3.trans hlu
  have hl₀ : (0 : ℝ) < l := hu₀.trans_le hlu
  have hlupper : (l : ℝ) ≤ 2 * u := by
    have hceil : (l : ℝ) < u + 1 := Nat.ceil_lt_add_one hu₀.le
    linarith only [hu3, hceil]
  let k := ⌊16 * (C.card : ℝ) / l⌋₊
  let codes := (range (steps C)).powerset.filter fun Y => Y.card ≤ k
  let A := (codes.image (decode C l)).filter fun L => L.valid C m
  have hcap : (k : ℝ) ≤ 32 * m ^ (3 / 4 : ℝ) := by
    refine (Nat.floor_le (by positivity)).trans ((div_le_iff₀ hl₀).mpr ?_)
    calc 16 * (C.card : ℝ) ≤ 32 * m := by change (C.card : ℝ) ≤ 2 * m at hn; linarith
         _ = (32 * m ^ (3/4 : ℝ)) * u := by
           rw [mul_assoc, show m ^ (3/4 : ℝ) * u = m by
             unfold u; rw [← Real.rpow_add hm₀]; norm_num]
         _ ≤ _ := mul_le_mul_of_nonneg_left hlu (by positivity)
  have hsize : A.card ≤ (steps C + 1) ^ k := by
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    refine (small_family_card (A := codes) (B := range (steps C)) (k := k)
      (fun Y hY => ⟨mem_powerset.mp (mem_filter.mp hY).1, (mem_filter.mp hY).2⟩)).trans ?_
    rw [card_range, add_pow]
    apply sum_le_sum
    intro i hi
    simp only [one_pow, mul_one]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by simpa using hi))
  have hbase : (steps C : ℝ) + 1 ≤ m ^ 3 := by
    have hc : ((C.card.choose 2 : ℕ) : ℝ) ≤ (C.card : ℝ) ^ 2 := by
      exact_mod_cast Nat.choose_le_pow C.card 2
    have hn' : (C.card : ℝ) ≤ 2 * m := hn
    have hs := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) C.card) hn' 2
    unfold steps
    push_cast
    nlinarith only [hn', hc, hs, mul_nonneg (show 0 ≤ m - 7 by change 81 ≤ m at hm; linarith)
      (sq_nonneg m), sq_nonneg (m - 1), hm₀]
  refine ⟨A, ?_, fun L hL => (mem_filter.mp hL).2, ?_⟩
  · calc (A.card : ℝ) ≤ ((steps C : ℝ) + 1) ^ k := by exact_mod_cast hsize
         _ ≤ (m ^ 3) ^ k := pow_le_pow_left₀ (by positivity) hbase k
         _ = Real.exp ((k : ℝ) * (3 * Real.log m)) := by
           rw [Real.exp_nat_mul, show 3 * Real.log m = Real.log (m ^ 3) by
             rw [Real.log_pow]; norm_num, Real.exp_log (by positivity : 0 < m ^ 3)]
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have hlog := Real.log_nonneg (show 1 ≤ m by change 81 ≤ m at hm; linarith)
           unfold refinementLog
           change (k : ℝ) * (3 * Real.log m) ≤ 96 * m ^ (3 / 4 : ℝ) * Real.log m
           linarith only [mul_le_mul_of_nonneg_right hcap hlog]
  · intro I hI hsid
    let r := follow C l I
    obtain ⟨hY, hreplay, hfollow, hsub, hdis, hfixed⟩ := queries.path C I l hl3 hI hsid
    obtain ⟨hcharge, hquad⟩ := queries.accounting C I l hl3 hI hsid
    have hYk : r.2.card ≤ k := by
      apply Nat.le_floor
      apply (le_div_iff₀ hl₀).mpr
      rw [mul_comm]
      exact_mod_cast hcharge
    have hmem : r.1.leaf ∈ codes.image (decode C l) :=
      mem_image.mpr ⟨r.2, mem_filter.mpr ⟨mem_powerset.mpr hY, hYk⟩, hreplay⟩
    refine ⟨r.1.leaf, mem_filter.mpr ⟨hmem, hsub, hdis, ?_, ?_⟩, hfollow⟩
    · have hf : r.1.fixed.card ≤ 2 * k := hfixed.trans (Nat.mul_le_mul_left _ hYk)
      have hf' : (r.1.fixed.card : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hf
      change (r.1.fixed.card : ℝ) ≤ 64 * m ^ (3 / 4 : ℝ)
      linarith
    · intro J hJ hind
      have hq : 4 * ((additiveQuadruples J).card : ℝ) ≤
          C.card * ((l : ℝ)^3 + 8 * l^2) := by exact_mod_cast hquad J hJ hind
      have hcub : (l : ℝ)^3 + 8 * l^2 ≤ 4 * (l : ℝ)^3 := by
        nlinarith only [mul_nonneg (sq_nonneg (l : ℝ)) (show 0 ≤ (l : ℝ) - 3 by linarith)]
      have hn' : (C.card : ℝ) ≤ 2 * m := hn
      calc ((additiveQuadruples J).card : ℝ) ≤ C.card * (l : ℝ)^3 := by
             linarith only [hq, mul_le_mul_of_nonneg_left hcub (Nat.cast_nonneg (α := ℝ) C.card)]
           _ ≤ (2 * m) * (2 * u)^3 := by gcongr
           _ = 16 * m ^ (7 / 4 : ℝ) := by
             have hu : m * u ^ 3 = m ^ (7 / 4 : ℝ) := by
               unfold u
               rw [← Real.rpow_mul_natCast hm₀.le, mul_comm m, ← Real.rpow_add_one hm₀.ne']
               norm_num
             rw [← hu]; ring

/-- The accepted interval lemma `card_le_of_few_additiveQuadruples`
(t-f0ecc49a25) applies to every independent set, including a maximum one.
The hypotheses give `j + 3e ≤ 2m + 48m^(7/4) ≤ 50m^(7/4)`. -/
theorem leaf_indepNum_le {M : ℕ} {C : Finset ℕ} {L : Leaf}
    (hC : C ⊆ host M) (hm : 81 ≤ Real.sqrt M) (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M)
    (hL : L.valid C (Real.sqrt M)) :
    ((L.graph.induce (L.live : Set ℕ)).indepNum : ℝ) ≤
      (1 + 52 * (Real.sqrt M) ^ (-(1 / 8 : ℝ))) * Real.sqrt M := by
  let G := L.graph.induce (L.live : Set ℕ)
  obtain ⟨K, hind, hcard⟩ := G.exists_isNIndepSet_indepNum
  let f : L.live ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  let J := K.map f
  have hJU : J ⊆ L.live := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := mem_map.mp ha
    exact v.prop
  have hJ : L.graph.IsIndepSet (J : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨v, hv, rfl⟩ := mem_map.mp ha
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hb
    exact hind hv hw (fun h => hab (congrArg f h))
  have hJC : J ⊆ C := hJU.trans (subset_union_right.trans hL.1)
  have hj : (J.card : ℝ) ≤ 2 * Real.sqrt M :=
    (show (J.card : ℝ) ≤ C.card by exact_mod_cast card_le_card hJC).trans hn
  have hp : Real.sqrt M ≤ (Real.sqrt M) ^ (7 / 4 : ℝ) := by
    calc Real.sqrt M = (Real.sqrt M) ^ (1 : ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have bound := card_le_of_few_additiveQuadruples (hJC.trans hC)
    (by linarith only [hj, hp, hL.2.2.2 J hJU hJ])
  simpa only [J, card_map, hcard, G] using bound

/-- `DeletionKernel.lean`. Use the accepted `exists_vertexCover_kernel`
(t-8322999326) on the subtype `U` and take the image of its witness.
The complement of `J ∩ W` in `W` covers the induced graph there. -/
theorem exists_deletion_kernel (G : SimpleGraph ℕ) (U : Finset ℕ) :
    ∃ W ⊆ U, W.card ≤ 2 * (U.card - (G.induce (U : Set ℕ)).indepNum) ∧
      ∀ D J : Finset ℕ, J ⊆ U \ D → G.IsIndepSet (J : Set ℕ) →
        J.card + (D ∩ (U \ W)).card ≤ (G.induce (U : Set ℕ)).indepNum := by
  sorry

/- One probability space for all containers and the host. -/

/-- `Hoeffding.lean`. Each centered coordinate and its negative have
sub-Gaussian parameter `1/4`. Use `iIndepFun_pi`,
`hasSubgaussianMGF_of_mem_Icc` and
`HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`. Treat the empty
index set first. The finite powerset calculation in Phal–Gemini
(`finProb_inter`, `sum_finWeight_variance`) gives another realization
of the same law. Their `finProb_lower_tail` has a weaker exponent. -/
theorem bernoulli_card_hoeffding {Ω B : Finset ℕ} (hB : B ⊆ Ω) (p : unitInterval)
    {m s : ℝ} (hm : 0 < m) (hs : 0 < s) (hn : (B.card : ℝ) ≤ 2 * m) :
    let μ := deletionLaw Ω p
    let X := fun ω => ((deleted Ω ω ∩ B).card : ℝ)
    μ.real {ω | X ω + s * m ≤ (p : ℝ) * B.card} ≤ Real.exp (-(s ^ 2) * m) ∧
    μ.real {ω | (p : ℝ) * B.card + s * m ≤ X ω} ≤ Real.exp (-(s ^ 2) * m) := by
  sorry

/-- Exactly eight pending statements. The fields copy only their types. -/
structure Inputs : Prop extends WindowBounds, RefinementBounds where
  sampling : type_of% @exists_fingerprint_of_few_exceptions
  kernel : type_of% @exists_deletion_kernel
  concentration : type_of% @bernoulli_card_hoeffding

/-- Probability of a covered event, allowing overlaps and an empty family. -/
theorem finite_union_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : Finset ι) (bad : ι → Set Ω) (E : Set Ω) (b : ℝ)
    (hcover : E ⊆ ⋃ i ∈ A, bad i) (hbad : ∀ i ∈ A, μ.real (bad i) ≤ b) :
    μ.real E ≤ A.card * b := by
  calc μ.real E ≤ μ.real (⋃ i ∈ A, bad i) := measureReal_mono hcover (measure_ne_top μ _)
       _ ≤ ∑ i ∈ A, μ.real (bad i) := measureReal_biUnion_finset_le A bad
       _ ≤ ∑ _i ∈ A, b := sum_le_sum hbad
       _ = _ := by simp

/-- Equation (1) specialized to an exact cardinality above the tail threshold.
For each leaf choose its fixed kernel *before* observing the deletion.
Write `α` for its independence number, `V = live \\ W`. The deterministic
bound is `|I| + |D ∩ V| ≤ |fixed| + α`. Its mean threshold is bounded
using `|fixed| + α - p|V| ≤ |fixed| + (1-2p)α + p|live|`.
Use the lower Hoeffding tail and sum over the leaves. -/
theorem container_tail (queries : RefinementBounds) (kernel : type_of% @exists_deletion_kernel)
    (concentration : type_of% @bernoulli_card_hoeffding)
    {M k : ℕ} {C : Finset ℕ} (hC : C ⊆ host M)
    (hm : 81 ≤ Real.sqrt M) (hn : (C.card : ℝ) ≤ 2 * Real.sqrt M)
    (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) {s : ℝ} (hs : 0 < s)
    (hk : (1 - 2 * (p : ℝ)) * Real.sqrt M + (p : ℝ) * C.card +
      (intervalError (Real.sqrt M) + s) * Real.sqrt M ≤ k) :
    (deletionLaw (host M) p).real {ω | containsSidon (C \ deleted (host M) ω) k} ≤
      Real.exp (refinementLog (Real.sqrt M) - s ^ 2 * Real.sqrt M) := by
  classical
  let m := Real.sqrt M
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  obtain ⟨A, hcount, hvalid, hpaths⟩ := graph_refinement queries hm hn
  choose W hWU hWsize hWloss using fun L : Leaf => kernel L.graph L.live
  let V := fun L : Leaf => L.live \ W L
  let α := fun L : Leaf => (L.graph.induce (L.live : Set ℕ)).indepNum
  let bad (L : Leaf) : Set (Mask (host M)) :=
    {ω | ((deleted (host M) ω ∩ V L).card : ℝ) + s * m ≤ (p : ℝ) * (V L).card}
  have live_sub (L) (hL : L ∈ A) : L.live ⊆ C :=
    subset_union_right.trans (hvalid L hL).1
  have htail (L) (hL : L ∈ A) :
      (deletionLaw (host M) p).real (bad L) ≤ Real.exp (-(s ^ 2) * m) := by
    have hVC : V L ⊆ C := sdiff_subset.trans (live_sub L hL)
    have hc : ((V L).card : ℝ) ≤ C.card := by exact_mod_cast card_le_card hVC
    exact (concentration (hVC.trans hC) p hm₀ hs (hc.trans hn)).1
  have hcov : {ω | containsSidon (C \ deleted (host M) ω) k} ⊆ ⋃ L ∈ A, bad L := by
    rintro ω ⟨I, hI, hsid, hIk⟩
    let D := deleted (host M) ω
    obtain ⟨L, hLA, hfollow⟩ := hpaths I (hI.trans sdiff_subset) hsid
    refine Set.mem_iUnion.mpr ⟨L, Set.mem_iUnion.mpr ⟨hLA, ?_⟩⟩
    let J := I ∩ L.live
    have hJ : J ⊆ L.live \ D := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (hI (mem_inter.mp hx).1)).2⟩
    have hloss := hWloss L D J hJ hfollow.2
    have hsplit : I ⊆ L.fixed ∪ J := by
      intro x hx
      exact mem_union.mpr ((mem_union.mp (hfollow.1 hx)).imp_right (fun h => mem_inter.mpr ⟨hx, h⟩))
    have htotal : k + (D ∩ V L).card ≤ L.fixed.card + α L := by
      have hcard := (card_le_card hsplit).trans (card_union_le _ _)
      change J.card + (D ∩ V L).card ≤ α L at hloss
      omega
    obtain ⟨K, _, hK⟩ := (L.graph.induce (L.live : Set ℕ)).exists_isNIndepSet_indepNum
    have hαU : α L ≤ L.live.card := by
      calc α L = K.card := hK.symm
           _ ≤ Fintype.card (L.live : Set ℕ) := card_le_univ K
           _ = L.live.card := Fintype.card_coe _
    have hVW : (V L).card + (W L).card = L.live.card := card_sdiff_add_card_eq_card (hWU L)
    have hw := hWsize L
    change (W L).card ≤ 2 * (L.live.card - α L) at hw
    have hcoverSize : 2 * α L ≤ L.live.card + (V L).card := by omega
    have hw' : (p : ℝ) * (2 * (α L : ℝ)) ≤ p * ((L.live.card : ℝ) + (V L).card) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hcoverSize) p.2.1
    have hUs : (p : ℝ) * L.live.card ≤ p * (C.card : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (live_sub L hLA)) p.2.1
    have hf := (hvalid L hLA).2.2.1
    have hpow : m ^ (-(1 / 4 : ℝ)) * m = m ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add_one hm₀.ne']; norm_num
    have hf' : (L.fixed.card : ℝ) ≤ 64 * (m ^ (-(1 / 4 : ℝ)) * m) := hpow ▸ hf
    have hα := mul_le_mul_of_nonneg_left (leaf_indepNum_le hC hm hn (hvalid L hLA))
      (show 0 ≤ 1 - 2 * (p : ℝ) by linarith)
    change (1 - 2 * (p : ℝ)) * (α L : ℝ) ≤ (1 - 2 * (p : ℝ)) *
      ((1 + 52 * m ^ (-(1 / 8 : ℝ))) * m) at hα
    have hcorr : 0 ≤ (p : ℝ) * (m ^ (-(1 / 8 : ℝ)) * m) :=
      mul_nonneg p.2.1 (mul_nonneg (Real.rpow_nonneg hm₀.le _) hm₀.le)
    have htotal' : (k : ℝ) + (D ∩ V L).card ≤ L.fixed.card + (α L : ℝ) := by
      exact_mod_cast htotal
    change (1 - 2 * (p : ℝ)) * m + p * C.card + (intervalError m + s) * m ≤ k at hk
    change ((D ∩ V L).card : ℝ) + s * m ≤ (p : ℝ) * (V L).card
    unfold intervalError at hk
    linarith only [hk, htotal', hw', hUs, hf', hα, hcorr]
  calc _ ≤ (A.card : ℝ) * Real.exp (-(s ^ 2) * m) :=
         finite_union_bound _ A bad _ _ hcov htail
       _ ≤ Real.exp (refinementLog m) * Real.exp (-(s ^ 2) * m) :=
         mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
       _ = _ := by rw [← Real.exp_add]; congr 1; ring

/- Host construction and strict trimming. -/

/-- For `t = m^(1/16) ≥ 2^16`, the three entropy terms divided by `m` are
at most `262144/t^4`, `32/t^15` and `1536/t^3`. This avoids a
monotonicity argument for products of powers and logarithms. -/
private theorem entropy_and_error {M : ℕ} (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) :
    intervalError (Real.sqrt M) ≤ slack / 2 ∧
    coverLog M deficit + refinementLog (Real.sqrt M) ≤ slack ^ 2 * Real.sqrt M / 8 := by
  let m := Real.sqrt M
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hm₁ : 1 ≤ m := le_trans (by norm_num) hm
  let t := m ^ (1 / 16 : ℝ)
  have ht₀ : 0 < t := Real.rpow_pos_of_pos hm₀ _
  have ht : t ^ 16 = m := by
    change (m ^ (1 / 16 : ℝ)) ^ 16 = m
    rw [← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hlarge : (65536 : ℝ) ≤ t := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) ht₀.le
    rw [ht]
    exact le_trans (by norm_num) hm
  have hpower (a : ℝ) : m ^ a = t ^ (16 * a) := by
    rw [← ht, ← Real.rpow_natCast_mul ht₀.le]; norm_num
  have hM : m ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
  have hlogm : Real.log m ≤ 16 * t := by
    have h := Real.log_le_rpow_div hm₀.le (by norm_num : 0 < (1 / 16 : ℝ))
    change Real.log m ≤ t / (1 / 16) at h
    linarith
  have hlog : Real.log M ≤ 32 * t := by
    rw [← hM, Real.log_pow]
    norm_num
    linarith only [hlogm]
  have hlog₀ : 0 ≤ Real.log M := Real.log_nonneg (by rw [← hM]; nlinarith)
  have hq₀ : 0 ≤ fingerprintRate M deficit := by
    unfold fingerprintRate deficit; positivity
  have hq : fingerprintRate M deficit ≤ 4096 / t ^ 5 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hd : 0 < deficit := by norm_num [deficit]
    have hv : 0 ≤ 3240000 * Real.log M / (deficit * m) := by positivity
    calc (fingerprintRate M deficit) ^ 3 = 3240000 * Real.log M / (deficit * m) := by
           unfold fingerprintRate
           rw [← Real.rpow_mul_natCast hv]; norm_num
         _ ≤ 3240000 * (32 * t) / (deficit * m) := by gcongr
         _ = 35251200000 / t ^ 15 := by rw [← ht]; unfold deficit; field_simp; ring
         _ ≤ 4096 ^ 3 / t ^ 15 := by gcongr; norm_num
         _ = (4096 / t ^ 5) ^ 3 := by rw [div_pow, ← pow_mul]
  have herror : intervalError m = 52 / t ^ 2 + 64 / t ^ 4 := by
    unfold intervalError
    rw [Real.rpow_neg hm₀.le, Real.rpow_neg hm₀.le, hpower (1/8), hpower (1/4)]
    norm_num [div_eq_mul_inv]
  constructor
  · rw [herror]
    calc 52 / t ^ 2 + 64 / t ^ 4 ≤ 52 / (65536 : ℝ) ^ 2 + 64 / 65536 ^ 4 := by gcongr
         _ ≤ slack / 2 := by norm_num [slack]
  · have hcover : coverLog M deficit / m ≤ 262144 / t ^ 4 + 32 / t ^ 15 := by
      calc coverLog M deficit / m =
             (2 * fingerprintRate M deficit + 1 / m) * Real.log M := by
               unfold coverLog; change (2 * _ * m + 1) * _ / m = _; field_simp
           _ ≤ (2 * (4096 / t ^ 5) + 1 / m) * (32 * t) := by gcongr
           _ = _ := by rw [← ht]; field_simp; ring
    have href : refinementLog m / m ≤ 1536 / t ^ 3 := by
      unfold refinementLog
      rw [hpower (3/4)]
      norm_num
      calc _ ≤ 96 * t ^ 12 * (16 * t) / m := by gcongr
           _ = _ := by rw [← ht]; field_simp; ring
    have h : (coverLog M deficit + refinementLog m) / m ≤ slack ^ 2 / 8 := by
      rw [add_div]
      calc _ ≤ (262144 / t ^ 4 + 32 / t ^ 15) + 1536 / t ^ 3 := add_le_add hcover href
           _ ≤ (262144 / (65536 : ℝ) ^ 4 + 32 / 65536 ^ 15) + 1536 / 65536 ^ 3 := by gcongr
           _ ≤ _ := by norm_num [slack]
    linarith only [(div_le_iff₀ hm₀).mp h]

private theorem exp_neg_lt_quarter {x : ℝ} (hx : 4 ≤ x) : Real.exp (-x) < 1 / 4 := by
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith [Real.add_one_le_exp x])

/-- §4 at `m₀ = 2^256`. The floor also gives
`N ≤ M ≤ 2N` and `(1-δ)M > N + δ²N - 1`. The last inequality below
allows the same upper Hoeffding tail to handle host size, at excess
`δ²N/2` with scale `N`; the paper uses Chebyshev instead. -/
theorem host_parameters (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    let M := hostSize N
    let m := Real.sqrt M
    let δ : ℝ := deleteProb
    N ≤ M ∧ M ≤ 2 * N ∧ 81 ≤ m ∧ 10 ^ 14 / deficit ^ 2 ≤ m ∧
      intervalError m ≤ slack / 2 ∧
      coverLog M deficit + refinementLog m ≤ slack ^ 2 * m / 8 ∧
      Real.exp (-(slack ^ 2 * m / 8)) < 1 / 4 ∧
      (1 - deficit) * m < (1199 / 1200 : ℝ) * Real.sqrt N ∧
      δ * M + (δ ^ 2 / 2) * N ≤ (M : ℝ) - N ∧
      Real.exp (-((δ ^ 2 / 2) ^ 2) * N) < 1 / 4 := by
  let M := hostSize N
  let δ : ℝ := deleteProb
  let ρ := 1 - δ - δ ^ 2
  have hρ : 0 < ρ := by norm_num [ρ, δ, deleteProb]
  have hfloor : (M : ℝ) ≤ N / ρ := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / ρ < M + 1 := Nat.lt_floor_add_one _
  have hNr : (2 : ℝ) ^ 512 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hNr
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hρ).mpr
    norm_num [ρ, δ, deleteProb]
    linarith
  have hMN : M ≤ 2 * N := by
    have h := (le_div_iff₀ hρ).mp hfloor
    norm_num [ρ, δ, deleteProb] at h
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hNr.trans (by exact_mod_cast hNM)
  obtain ⟨herr, hent⟩ := entropy_and_error hm
  have hMN' := (le_div_iff₀ hρ).mp hfloor
  have hMpos : (0 : ℝ) < M := hN₀.trans_le (by exact_mod_cast hNM)
  refine ⟨hNM, hMN, le_trans (by norm_num) hm, le_trans (by norm_num [deficit]) hm,
    herr, hent, exp_neg_lt_quarter ?_, ?_, ?_, ?_⟩
  · norm_num [slack]; linarith only [hm]
  · have hcoeff : (1 - deficit) ^ 2 < (1199 / 1200 : ℝ) ^ 2 * ρ := by
      norm_num [deficit, ρ, δ, deleteProb]
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [deficit]) (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hMpos.le, Real.sq_sqrt hN₀.le]
    calc _ < ((1199 / 1200 : ℝ) ^ 2 * ρ) * M := mul_lt_mul_of_pos_right hcoeff hMpos
         _ = (1199 / 1200 : ℝ) ^ 2 * (M * ρ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hMN' (by positivity)
  · have hr := (div_lt_iff₀ hρ).mp hright
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    change δ * M + (δ ^ 2 / 2) * N ≤ (M : ℝ) - N
    norm_num [ρ, δ, deleteProb] at hr ⊢
    linarith only [hr, hNM', hNr]
  · rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [δ, deleteProb]
    linarith only [hNr]

/-- Any surviving Sidon `k`-set lies in
one extension. Here `1-deficit - (1-deleteProb+96*deficit*deleteProb) = slack`. -/
theorem global_bad_probability (inputs : Inputs) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    let M := hostSize N
    (deletionLaw (host M) deleteProb).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M deficit)} < 1 / 4 := by
  let M := hostSize N
  let m := Real.sqrt M
  let k := seedSize M deficit
  obtain ⟨hNM, _, hm, hscale, herr, hbudget, hsmall, _, _, _⟩ := host_parameters N hN
  have hM : 2 ≤ M := (show 2 ≤ 2 ^ 512 by decide).trans (hN.trans hNM)
  obtain ⟨hcount, hsize, hcover⟩ := covering96 inputs.toWindowBounds inputs.sampling hM (by norm_num [deficit])
    (by norm_num [deficit]) hscale
  let bad (T : Finset ℕ) : Set (Mask (host M)) :=
    {ω | containsSidon (extension M T \ deleted (host M) ω) k}
  have hcov : {ω | containsSidon (host M \ deleted (host M) ω) k} ⊆
      ⋃ T ∈ fingerprints M deficit, bad T := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨T, hT, _, hSC⟩ := hcover S (hS.trans sdiff_subset) hsid hk
    refine Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨hT, S, ?_, hsid, hk⟩⟩
    exact fun x hx => mem_sdiff.mpr ⟨hSC hx, (mem_sdiff.mp (hS hx)).2⟩
  have hprob (T) (hT : T ∈ fingerprints M deficit) :
      (deletionLaw (host M) deleteProb).real (bad T) ≤
        Real.exp (refinementLog m - (slack / 2) ^ 2 * m) := by
    obtain ⟨hsub, hc⟩ := hsize T hT
    have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
    have hc' : ((extension M T).card : ℝ) ≤ 2 * m :=
      hc.trans (mul_le_mul_of_nonneg_right (by norm_num [deficit]) hm₀)
    refine container_tail inputs.toRefinementBounds inputs.kernel inputs.concentration
      hsub hm hc' _ (by norm_num [deleteProb]) (by norm_num [slack]) ?_
    refine le_trans ?_ (Nat.le_ceil ((1 - deficit) * m))
    have he := mul_le_mul_of_nonneg_right herr hm₀
    change intervalError m * m ≤ slack / 2 * m at he
    change ((extension M T).card : ℝ) ≤ (1 + 96 * deficit) * m at hc
    change (1 - 2 * (deleteProb : ℝ)) * m + (deleteProb : ℝ) * (extension M T).card +
      (intervalError m + slack / 2) * m ≤ (1 - deficit) * m
    norm_num [deficit, deleteProb, slack] at hc he ⊢
    linarith only [hc, he]
  calc _ ≤ ((fingerprints M deficit).card : ℝ) * Real.exp (refinementLog m - (slack / 2) ^ 2 * m) :=
         finite_union_bound _ _ bad _ _ hcov hprob
       _ ≤ Real.exp (coverLog M deficit) * Real.exp (refinementLog m - (slack / 2) ^ 2 * m) :=
         mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
       _ ≤ Real.exp (-(slack ^ 2 * m / 8)) := by
         rw [← Real.exp_add]
         apply Real.exp_le_exp.mpr
         change coverLog M deficit + refinementLog m ≤ slack ^ 2 * m / 8 at hbudget
         linarith only [hbudget]
       _ < _ := hsmall

/-- The upper Hoeffding tail on the entire interval bounds the other bad event. -/
theorem short_host_probability (concentration : type_of% @bernoulli_card_hoeffding)
    (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    let M := hostSize N
    (deletionLaw (host M) deleteProb).real {ω | (host M \ deleted (host M) ω).card < N} <
      1 / 4 := by
  let M := hostSize N
  let Ω := host M
  let δ : ℝ := deleteProb
  obtain ⟨_, hM, _, _, _, _, _, _, hdiff, hsmall⟩ := host_parameters N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have h' : (Ω.card : ℝ) ≤ 2 * (N : ℝ) := by rw [hcard]; exact_mod_cast hM
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2 ^ 512) hN
  have hu := (concentration (Ω := Ω) (B := Ω) Subset.rfl deleteProb hN₀
    (show 0 < δ ^ 2 / 2 by norm_num [δ, deleteProb]) h').2
  refine (measureReal_mono (μ := deletionLaw Ω deleteProb) ?_ (measure_ne_top _ _)).trans_lt
    (hu.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change δ * Ω.card + (δ ^ 2 / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have : M ≤ D.card + N := by omega
  have hh' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast this
  linarith

/-- Choose one deletion outcome outside the two bad events. -/
theorem exists_survivors (inputs : Inputs) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    ∃ A ⊆ host (hostSize N), N ≤ A.card ∧ ¬ containsSidon A (seedSize (hostSize N) deficit) := by
  classical
  let Ω := host (hostSize N)
  let μ := deletionLaw Ω deleteProb
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) (seedSize (hostSize N) deficit)}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge : μ.real large < 1 / 4 := global_bad_probability inputs N hN
  have hshort : μ.real short < 1 / 4 := short_host_probability inputs.concentration N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro h
    have hu := measureReal_union_le (μ := μ) large short
    rw [h] at hu
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hu
    change 1 ≤ μ.real large + μ.real short at hu
    linarith
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  exact ⟨Ω \ deleted Ω ω, sdiff_subset, Nat.le_of_not_gt (fun h => hω (Or.inr h)),
    fun h => hω (Or.inl h)⟩

/-- Trim the host to exactly `N` points and cut a hypothetical oversized
Sidon subset down to the forbidden integer cardinality. -/
theorem trim_survivors {M N : ℕ} {τ c : ℝ} {A : Finset ℕ}
    (hA : A ⊆ host M) (hN : N ≤ A.card) (hM : M ≤ 2 * N)
    (hbad : ¬ containsSidon A (seedSize M τ)) (hc : (1 - τ) * Real.sqrt M ≤ c) :
    ∃ B ⊆ host (2 * N), B.card = N ∧
      ∀ S ⊆ B, IsSidon (S : Set ℕ) → (S.card : ℝ) < c := by
  obtain ⟨B, hBA, hcard⟩ := exists_subset_card_eq hN
  refine ⟨B, (hBA.trans hA).trans (Icc_subset_Icc_right hM), hcard, ?_⟩
  intro S hSB hsid
  by_contra! h
  have hk : seedSize M τ ≤ S.card := Nat.ceil_le.mpr (hc.trans h)
  obtain ⟨T, hTS, hkT⟩ := exists_subset_card_eq hk
  exact hbad ⟨T, hTS.trans (hSB.trans hBA), Set.IsSidon.subset hsid hTS, hkT⟩

/-- Transport a natural obstruction along the additive embedding into the
reals and apply the accepted `uniformSidonSubsetSize_ell`. Compare the
natural-to-real step of Phal–Gemini's `exists_finset_real_max_sidon_lt`. -/
theorem ell_lt_of_host {N : ℕ} {b : ℝ} {A : Finset ℕ} (hA : A.card = N)
    (h : ∀ S ⊆ A, IsSidon (S : Set ℕ) → (S.card : ℝ) < b) :
    (Erdos530FC.ell N : ℝ) < b := by
  classical
  let f : ℕ ↪ ℝ := ⟨Nat.cast, Nat.cast_injective⟩
  obtain ⟨R, hRA, hR, hcard⟩ :=
    ErdosSwarm.Erdos530Real.uniformSidonSubsetSize_ell N (A.map f) (by simpa using hA)
  let S := A.filter fun a => f a ∈ R
  have hSR : S.map f = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ha).2
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp (hRA hx)
      exact mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hx⟩, rfl⟩
  have hs : IsSidon (S : Set ℕ) := by
    intro a ha b hb c hc d hd hab
    have hsum : f a + f c = f b + f d := by change (a : ℝ) + c = b + d; exact_mod_cast hab
    rcases hR _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2
      _ (mem_filter.mp hc).2 _ (mem_filter.mp hd).2 hsum with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨f.injective h₁, f.injective h₂⟩
    · exact Or.inr ⟨f.injective h₁, f.injective h₂⟩
  have heq : S.card = Erdos530FC.ell N := by rw [← card_map f, hSR, hcard]
  simpa only [heq] using h S (filter_subset _ _) hs

/-- The finite gap follows from the eight stated inputs. -/
theorem visible_gap_of_inputs (inputs : Inputs) (N : ℕ) (hN : 2 ^ 512 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (1199 / 1200 : ℝ) * Real.sqrt N := by
  obtain ⟨A, hA, hN', hbad⟩ := exists_survivors inputs N hN
  obtain ⟨_, hM, _, _, _, _, _, hc, _, _⟩ := host_parameters N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors hA hN' hM hbad hc.le
  exact ell_lt_of_host hB h

/-- Planned finite upper bound for the local Formal Conjectures definition of `ℓ`. -/
theorem visible_gap :
    ∀ N : ℕ, 2 ^ 512 ≤ N → (Erdos530FC.ell N : ℝ) < (1199 / 1200 : ℝ) * Real.sqrt N := by
  sorry

example : type_of% @visible_gap :=
  visible_gap_of_inputs
    { collisions := @signed_collision_le
      comparison := @window_comparison
      margin := @row_margin
      path := refinement_path
      accounting := refinement_accounting
      sampling := @exists_fingerprint_of_few_exceptions
      kernel := exists_deletion_kernel
      concentration := @bernoulli_card_hoeffding }

end

end ErdosSwarm.Erdos530Gap.Plan
