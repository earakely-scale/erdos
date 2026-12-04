import ErdosSwarm.Erdos530Gap428.Main
import Batteries.Tactic.OpenPrivate

/-!
# Proof plan for the 102/103 upper bound in Erdős #530

Target: `visible_gap_103 : ∀ N, 2 ^ 720 ≤ N → ℓ(N) < (102/103)·√N`.

Source: the `1/32` row of `experiments/erdos530/upper-new-cover/NOTES.md` (paper proof with
exact certificates, verified twice). **Nothing here is an unconditional result.** The eight
numbered declarations are admitted (`sorry`); they are the outstanding proof tasks. The
library root does not import this file. What Lean checks in this file is the implication
from those eight statements to the target, in three steps with no admission of their own:

* `few_outsiders_of_inputs`: lemmas 4–7 give the outsider bound of §§2–4;
* `cover_35_4_of_inputs`: with lemmas 1–3 this gives Theorem 1 of the note at `τ = 1/32`,
  `K = 35/4`, for `√M ≥ 2^240` (it also serves the `117/118` row at `N ≥ 2^480`);
* `visible_gap_103_of_inputs`: with lemma 8 and the accepted `container_tail`,
  `bernoulli_card_hoeffding`, `trim_survivors`, `ell_lt_of_host` this gives the target.

## Which deletion theorem

The `102/103` row uses the **canonical** deletion theorem, which is the accepted
`ErdosSwarm.Erdos530Gap.container_tail`; see §5 of the note ("The 1/32 row here uses a
smaller container with the original canonical deletion theorem"). Theorem 5 of
`experiments/erdos530/upper-deletion-constant/NOTES.md` (the doubled saving) is *not* an
input: its §5 needs `98 δ < 1` and a deficit `λ ≤ 1/100`, and here `δ ≈ 0.043`.
So no graph bound from that note appears below.

## Constants (§§1, 4, 5 of the note, row `R = 32`, range `N ≥ 2^720`)

`τ = 1/32`, `K = 35/4`, margin `g = 13/10⁶`, tail `z₀ = 12/10⁶`, `η = 10⁻⁹`, reserve `10⁻¹⁴`,
`δ = (τ + g)/(1 − Kτ) = 20842/484375`, `M = ⌊N/(1 − δ − η)⌋`, `m = √M ≥ 2^360`.
Cover: `A₀ = 5`, `b_* = 1/3`, `h₀ = 18`, `D₀ = 183`, `L = ⌈m^(1/8)⌉`, `s = 9749/1000`,
`ε = 1/1250`, `q = 24`, `H = 7`, `β = 8/25`, `c = 13/1000`, mass error `10⁻⁵`,
count error `14/1000`, profile heights `1000, 825, 665, 515, 390, 275, 175, 85, 5, 0`.

## The eight admitted lemmas and their target files (all in `ErdosSwarm/Erdos530Gap103/`)

1. `exceptional_card_32` (`InitialRow.lean`): the fixed `R = 32` row, `s = 62`, of
   `upper-large-deficit`. The accepted `covering96` stops at `τ ≤ 1/100`.
2. `leaf_census` (`Census.lean`): edges and edge-free additive quadruples of a terminal
   graph of the accepted five-rule run at any level `l ≥ 3`.
3. `leaf_count` (`Recorded.lean`): the recorded set determines the leaf; the count of §1.
4. `incidence` (`Incidence.lean`): the incidence lemma of §2 with its translation or
   reflection.
5. `second_occurrence` and 6. `missing_energy` (`Charging.lean`): §3.
7. `seed_lower` (`SeedLower.lean`): §4, the rounding and the `K = 35/4` grid certificate.
8. `entropy_and_error_103` (`Parameters.lean`): §5 at `m₀ = 2^360`.

The definitions shared by these files (`tau` … `missingWeight`) move to `Data.lean` with the
first lemma that lands; the three compositions then move to `Assembly.lean` and the final
theorem to `Main.lean`, as for `Erdos530Gap428`.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset MeasureTheory ErdosSwarm.Erdos530Gap

noncomputable section

set_option exponentiation.threshold 1024

/-! ## Constants -/

/-- The covering deficit `τ = 1/R`, `R = 32`. -/
def tau : ℝ := 1 / 32
/-- The covering coefficient of Theorem 1 of the note. -/
def K : ℝ := 35 / 4
/-- The margin `g` of §5, row `R = 32`, `N ≥ 2^720`. -/
def gap : ℝ := 13 / 10 ^ 6
/-- The tail parameter `z₀` of §5. -/
def tail : ℝ := 12 / 10 ^ 6
def reserve : ℝ := 1 / 10 ^ 14
def eta : ℝ := 1 / 10 ^ 9
/-- `δ = (τ + g)/(1 − Kτ)`. -/
def delta : unitInterval := ⟨20842 / 484375, by constructor <;> norm_num⟩
def keep : ℝ := 1 - (delta : ℝ) - eta
def host103 (N : ℕ) : ℕ := ⌊(N : ℝ) / keep⌋₊

/-- The refinement level `L = ⌈m^(1/8)⌉` of §1 (the accepted `level` is `⌈m^(1/4)⌉`). -/
def level8 (m : ℝ) : ℕ := ⌈m ^ (1 / 8 : ℝ)⌉₊

/-- §1: the logarithm of the number of recorded sets `F` inside one initial container of
size at most `A₀ m`, `A₀ = 5`: `32 A₀ m^(7/8) (1 + (log m)/8 − log 32)`. -/
def recordLog (m : ℝ) : ℝ :=
  160 * m ^ (7 / 8 : ℝ) * (1 + Real.log m / 8 - Real.log 32)

/-! ## Definitions for the cover -/

open Refinement

/-- The exceptional coefficient `s` of §4 and the allowance `ε` of §3. -/
def sCoef : ℝ := 9749 / 1000
def eps : ℝ := 1 / 1250

/-- Ordered adjacent pairs of `U` (twice the edge count `e` of §1). -/
def adjacentPairs (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  open scoped Classical in (U ×ˢ U).filter fun p => G.Adj p.1 p.2

/-- The additive quadruples of `U` containing no edge of `G` (`Q₄` of §1). -/
def edgeFreeQuadruples (G : SimpleGraph ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  open scoped Classical in
  (additiveQuadruples U).filter fun q =>
    G.IsIndepSet (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℕ) : Set ℕ)

/-- The terminal pairs of the accepted five-rule run at level `l` reached by the Sidon
subsets of `C`. -/
def leaves (C : Finset ℕ) (l : ℕ) : Finset Leaf :=
  open scoped Classical in
  (C.powerset.filter fun I : Finset ℕ => IsSidon (I : Set ℕ)).image
    fun I => (follow C l I).1.leaf

/-! ## Lemmas 1–3: the initial cover and the refinement -/

/-- 1. `InitialRow.lean`. The fixed `R = 32` row of
`experiments/erdos530/upper-large-deficit/NOTES.md` (table row `32 | 62`, checked by its
`check.py`): each half of the host has fewer than `62 τ m` exceptional points. Port the
accepted `Erdos530Gap` window modules (`signed_collision_le`, `window_comparison`,
`row_margin`, assembled in `exceptional_card_lt`, all stated for the uniform `R ≥ 100` row
with `s = 48`) to that row. `exceptional` is the accepted definition with the same triple
allowance `τ m / 10000`. -/
theorem exceptional_card_32 {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / tau ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M tau) :
    ((exceptional M tau S).card : ℝ) < 124 * tau * Real.sqrt M := by
  sorry

/-- 2. `Census.lean`. §1 at a general level `l ≥ 3`, for the accepted run `follow C l I`.
At termination rule 1 has no candidate, so every live vertex has fewer than `l` neighbours:
at most `|C|·l` ordered adjacent pairs. An edge-free additive quadruple of the live set is
active or contains a stored triple; rule 5 leaves fewer than `l³` active quadruples at each
vertex and the invariant `tripleDeg` at most `2l²` stored triples at each vertex, each with
at most three completions. This is the count of the accepted `refinement_accounting`, whose
statement is restricted to independent subsets; here it is for the whole live set. -/
theorem leaf_census (C I : Finset ℕ) (l : ℕ) (hl : 3 ≤ l) (hI : I ⊆ C)
    (hsid : IsSidon (I : Set ℕ)) :
    let s := (follow C l I).1
    (adjacentPairs s.leaf.graph s.live).card ≤ C.card * l ∧
      4 * (edgeFreeQuadruples s.leaf.graph s.live).card ≤ C.card * (l ^ 3 + 8 * l ^ 2) := by
  sorry

/-- 3. `Recorded.lean`. §1, "the recorded set alone reproduces the transcript". Along
`follow C l I` every yes answer puts the queried face into `fixed ⊆ I`, and a face answered
no is not contained in `I`, hence not in `fixed`. So replaying with the test `P ⊆ F`
returns the same leaf: the leaf is a function of its `fixed` set, `|fixed| ≤ 32|C|/l`
(accepted `refinement_path`, `refinement_accounting`). With `ρ = 32/l < 1`,
`∑_{j ≤ ρn} C(n,j) ≤ ρ^(−ρn)(1+ρ)^n ≤ exp(ρn(1 + log(l/32)))`, `n ≤ 5m`, and
`(1 + log(v/32))/v` decreases for `v > 32`, with `l ≥ m^(1/8) ≥ 2^30`. -/
theorem leaf_count {M : ℕ} {C : Finset ℕ} (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M)
    (hn : (C.card : ℝ) ≤ 5 * Real.sqrt M) :
    ((leaves C (level8 (Real.sqrt M))).card : ℝ) ≤ Real.exp (recordLog (Real.sqrt M)) := by
  sorry

/-! ## §§2–4: kernel, endpoint weight, isometries -/

/-- The cap `c` of the second-occurrence charge. -/
def cCharge : ℝ := 13 / 1000

/-- The kernel `W` of §4 (`q = 24`, `H = 7`, `β = 8/25`): a tent of width `7` and area
`17/25` plus a tent of width `1/24` and area `8/25`. Even, nonnegative, decreasing on the
positive axis, supported in `[-7, 7]`, of integral one. -/
def kernel (y : ℝ) : ℝ :=
  17 / 25 / 7 * max 0 (1 - |y| / 7) + 8 / 25 * 24 * max 0 (1 - 24 * |y|)

/-- `v(d) = min(W(d)/2, c)`. -/
def vCharge (y : ℝ) : ℝ := min (kernel y / 2) cCharge

/-- `z(d) = W(d)/2 + v(d) = min(W(d), W(d)/2 + c)`. -/
def zScore (y : ℝ) : ℝ := kernel y / 2 + vCharge y

/-- Heights (in thousandths) of the left endpoint profile at the coordinates `j/2`. -/
def profileHeights : List ℝ := [1000, 825, 665, 515, 390, 275, 175, 85, 5, 0]

/-- The left endpoint profile: linear interpolation of `profileHeights`, zero past `9/2`
(and, by convention, left of `0`). -/
def profile (y : ℝ) : ℝ :=
  if y < 0 ∨ 9 / 2 ≤ y then 0
  else
    (profileHeights.getD ⌊2 * y⌋₊ 0 * (1 - (2 * y - ⌊2 * y⌋₊)) +
      profileHeights.getD (⌊2 * y⌋₊ + 1) 0 * (2 * y - ⌊2 * y⌋₊)) / 1000

/-- The endpoint weight `ψ` on `[0, R]`, `R = 32`, extended by zero. -/
def psi (y : ℝ) : ℝ := if 0 ≤ y ∧ y ≤ 32 then profile y + profile (32 - y) else 0

/-- The coordinate `u_z = R (z − 1/2)/M`. -/
def coord (M : ℕ) (z : ℤ) : ℝ := 32 * ((z : ℝ) - 1 / 2) / M

/-- The integer isometry `z ↦ ±z + t` (`true` is the reflection). -/
def iso (g : Bool × ℤ) (z : ℤ) : ℤ := (if g.1 then -z else z) + g.2

/-- The real isometry `y ↦ ±y + r`. -/
def isoR (neg : Bool) (r y : ℝ) : ℝ := (if neg then -y else y) + r

/-- `Q` of §3: the kernel weight of the positive integers that are not differences of `S`. -/
def missingWeight (M : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
    kernel (32 * (d : ℝ) / M)

/-! ## Lemmas 4–7: the inputs of `few_outsiders` -/

/-- 4. `Incidence.lean`. The incidence lemma of §2 for `R = 32`
(`b_* = 1/3`, `J = 3 b_*(1 + b_*) = 4/3`, `h₀ = 18`, `D₀ = 183`).
`Z` is the set of outsiders lying in the images of `S` under two distinct listed
isometries; `P` is what remains of `B × S` after discarding graph edges, distances in the
difference set of `S`, and all incidences in bad comparisons; `g x` is the unique listed
isometry sending `x` into `S`. For two distinct surviving incidences of equal unsigned
length, the second is `(g_x(a), g_x(x))`: this includes the multiplicity bound two. -/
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
  sorry

/-- 5. `Charging.lean`. §3, the second occurrence. No graph and no Sidon hypothesis:
only the two conclusions of the incidence lemma. An incidence outside `P` costs at most
`W(0)`. In `P` a length occurs once (cost `z ≤ W`, paid by `Q`) or twice (cost `W + 2v`:
`W` paid by `Q`, and `v − vψ(u_y) ≤ c(1 − ψ(u_y))` at each of the two incidences, where
`y = g_x(a)` is the partner's outsider). For fixed `x` the partners are distinct points of
`B`, since `g_x` is injective. -/
theorem second_occurrence {M : ℕ} {S B : Finset ℕ} {P : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hM : 0 < M) (hS : S ⊆ host M) (hB : B ⊆ host M \ S) (hP : P ⊆ B ×ˢ S)
    (hD : ∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
    (hg : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
        (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1) :
    ∑ x ∈ B, ∑ a ∈ S, (zScore (coord M a - coord M x) -
        vCharge (coord M a - coord M x) * psi (coord M (iso (g x) a))) ≤
      missingWeight M S + cCharge * B.card * (B.card - ∑ y ∈ B, psi (coord M y)) +
        kernel 0 * ((B ×ˢ S) \ P).card := by
  sorry

/-- 6. `Charging.lean`. §3, the energy bound `2Q/(τ²M) ≤ R − 𝓔_W(ν) + |S| W(0)/(τ²M)`
multiplied by `τ²M = M/1024`. By Sidon uniqueness the double sum is `|S| W(0)` plus twice
the kernel weight of the differences of `S`, and the right-endpoint sum of the decreasing
kernel gives `∑_{d ≥ 1} W(32 d/M) ≤ (M/32)·∫₀^∞ W = M/64`. -/
theorem missing_energy {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missingWeight M S + ∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0 := by
  sorry

/-- 7. `SeedLower.lean` (with `Rounding.lean`, `GridCertificate.lean`). §4 for `R = 32`:
inequality (1) fails strictly at every seed, centre and isometry. The seed is any finite
family of points of `(0, 32)` with common mass `w` and total mass at least
`A = 31 − 10⁻⁵`. Proof in the note: one uniform shift rounds all coordinates to the nodes
`j/24`, `0 ≤ j ≤ 768` (the grid energy has the same mean, `z` is concave in `W` on each
grid interval, `ψ(t)` interpolates linearly, the subtracted term is bounded by the grid
ordinate `V_ij e_{±(j−k)}` at every outcome), so some outcome is no larger than the left
side; on the grid, `G ⪰ βq·Id` and the rational charges of `check.py` (385 centres by
reflection, margin above `4/1000`) give the bound for every translate and orientation of the
envelope. -/
theorem seed_lower {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) (hmass : 31 - 1 / 10 ^ 5 ≤ S.card * w)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32) (neg : Bool) (r : ℝ) :
    32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 <
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
        2 * sCoef * w * ∑ a ∈ S,
          (zScore (y a - t) - vCharge (y a - t) * psi (isoR neg r (y a))) +
        2 * cCharge * sCoef ^ 2 * psi t := by
  sorry

/-- The inputs of `few_outsiders`. -/
structure OutsiderInputs : Prop where
  incidences : type_of% @incidence
  charging : type_of% @second_occurrence
  energy : type_of% @missing_energy
  lower : type_of% @seed_lower.{0}

/-! ## `few_outsiders` from lemmas 4–7 (no admission of its own) -/

private theorem kernel_nonneg (y : ℝ) : 0 ≤ kernel y :=
  add_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
    (mul_nonneg (by norm_num) (le_max_left _ _))

private theorem kernel_zero : kernel 0 = 17 / 175 + 192 / 25 := by
  norm_num [kernel]

private theorem profileHeights_nonneg (j : ℕ) : 0 ≤ profileHeights.getD j 0 := by
  unfold profileHeights
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp

private theorem profile_nonneg (y : ℝ) : 0 ≤ profile y := by
  unfold profile
  split_ifs with h
  · exact le_rfl
  · rw [not_or, not_lt, not_le] at h
    have h0 : 0 ≤ 2 * y - ⌊2 * y⌋₊ := sub_nonneg.mpr (Nat.floor_le (by linarith only [h.1]))
    have h1 : 0 ≤ 1 - (2 * y - ⌊2 * y⌋₊) := by
      have := Nat.lt_floor_add_one (2 * y)
      linarith only [this]
    exact div_nonneg (add_nonneg (mul_nonneg (profileHeights_nonneg _) h1)
      (mul_nonneg (profileHeights_nonneg _) h0)) (by norm_num)

private theorem psi_nonneg (y : ℝ) : 0 ≤ psi y := by
  unfold psi
  split_ifs
  · exact add_nonneg (profile_nonneg _) (profile_nonneg _)
  · exact le_rfl

private theorem coord_iso (M : ℕ) (g : Bool × ℤ) (a : ℤ) :
    isoR g.1 (if g.1 then 32 * ((g.2 : ℝ) - 1) / M else 32 * (g.2 : ℝ) / M) (coord M a) =
      coord M (iso g a) := by
  rcases g with ⟨_ | _, t⟩ <;> simp [isoR, iso, coord] <;> ring

/-- The arithmetic of §3: the summed lower bound (lemma 7) against the charging and energy
bounds (lemmas 5, 6) leaves `0.014 < 32 w W(0) + 2 s c w + 2·1024·183·W(0)/u`. -/
private theorem no_room {u m w bR sR E Q Ψ T W0 D : ℝ}
    (hu : (2 : ℝ) ^ 30 ≤ u) (hmu : m = u ^ 8) (hw : w * m = 32)
    (hW0 : W0 = 17 / 175 + 192 / 25)
    (hb1 : sCoef * m / 32 ≤ bR) (hb2 : bR < sCoef * m / 32 + 1)
    (hS : sR ≤ m) (hQ : 0 ≤ Q) (hΨ : 0 ≤ Ψ) (hD0 : 0 ≤ D) (hD : D ≤ 183 * u ^ 15)
    (hch : T ≤ Q + cCharge * bR * (bR - Ψ) + W0 * D)
    (hen : 2 * Q + E ≤ m ^ 2 / 32 + sR * W0)
    (hlow : bR * (32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000) <
      bR * (w ^ 2 * E) + 2 * sCoef * w * T + 2 * cCharge * sCoef ^ 2 * Ψ) : False := by
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hm0 : 0 < m := by rw [hmu]; positivity
  have hwdef : w = 32 / m := eq_div_of_mul_eq hm0.ne' hw
  have hw0 : 0 < w := by rw [hwdef]; positivity
  have hs0 : (0 : ℝ) < sCoef := by norm_num [sCoef]
  have hc0 : (0 : ℝ) < cCharge := by norm_num [cCharge]
  have hW00 : 0 < W0 := by rw [hW0]; norm_num
  have hb0 : 0 < bR := lt_of_lt_of_le (by positivity) hb1
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = bR * w := ⟨_, rfl⟩
  have hp1 : sCoef ≤ p := by
    have h : sCoef * m / 32 * w = sCoef := by rw [hwdef]; field_simp
    calc sCoef = sCoef * m / 32 * w := h.symm
      _ ≤ bR * w := mul_le_mul_of_nonneg_right hb1 hw0.le
      _ = p := hp.symm
  have hp2 : p ≤ sCoef + w := by
    have h : (sCoef * m / 32 + 1) * w = sCoef + w := by rw [hwdef]; field_simp
    calc p = bR * w := hp
      _ ≤ (sCoef * m / 32 + 1) * w := mul_le_mul_of_nonneg_right hb2.le hw0.le
      _ = _ := h
  have hp0 : 0 < p := hs0.trans_le hp1
  have hA : 2 * sCoef * w * T ≤
      2 * sCoef * w * (Q + cCharge * bR * (bR - Ψ) + W0 * D) :=
    mul_le_mul_of_nonneg_left hch (by positivity)
  have hB : 2 * sCoef * w * Q ≤ p * w * (2 * Q) := by
    have h : 0 ≤ (p - sCoef) * (w * Q) :=
      mul_nonneg (sub_nonneg.mpr hp1) (mul_nonneg hw0.le hQ)
    linarith only [h]
  have hC : p * w * (2 * Q + E) ≤ p * w * (m ^ 2 / 32 + sR * W0) :=
    mul_le_mul_of_nonneg_left hen (by positivity)
  have hC1 : p * w * (m ^ 2 / 32) = 32 * bR := by
    rw [hp, hwdef]; field_simp
  have hC2 : p * w * (sR * W0) ≤ 32 * w * W0 * bR := by
    have h1 : p * w * (sR * W0) ≤ p * w * (m * W0) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hW00.le) (by positivity)
    have h2 : p * w * (m * W0) = 32 * w * W0 * bR := by
      calc p * w * (m * W0) = bR * w * W0 * (w * m) := by rw [hp]; ring
        _ = _ := by rw [hw]; ring
    linarith only [h1, h2]
  have hD1 : 2 * sCoef * w * (cCharge * bR * (bR - Ψ)) + 2 * cCharge * sCoef ^ 2 * Ψ ≤
      2 * cCharge * sCoef ^ 2 * bR + 2 * sCoef * cCharge * w * bR := by
    have e : 2 * sCoef * w * (cCharge * bR * (bR - Ψ)) + 2 * cCharge * sCoef ^ 2 * Ψ =
        2 * sCoef * cCharge * p * bR - 2 * sCoef * cCharge * (p - sCoef) * Ψ := by
      rw [hp]; ring
    have h1 : 0 ≤ 2 * sCoef * cCharge * (p - sCoef) * Ψ :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hp1)) hΨ
    have h2 : 2 * sCoef * cCharge * p * bR ≤ 2 * sCoef * cCharge * (sCoef + w) * bR :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by positivity)) hb0.le
    rw [e]
    linarith only [h1, h2]
  have hE : 2 * sCoef * w * (W0 * D) ≤ bR * (374784 * W0 / u) := by
    have h1 : 2 * sCoef * w * (W0 * D) ≤ 2 * p * w * (W0 * (183 * u ^ 15)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hp1]) hw0.le)
        (mul_le_mul_of_nonneg_left hD hW00.le)
        (mul_nonneg hW00.le hD0) (by positivity)
    have h2 : 2 * p * w * (W0 * (183 * u ^ 15)) = bR * (374784 * W0 / u) := by
      rw [hp, hwdef, hmu]; field_simp; ring
    linarith only [h1, h2]
  have hm240 : (2 : ℝ) ^ 240 ≤ m := by
    rw [hmu]
    calc (2 : ℝ) ^ 240 = (2 ^ 30) ^ 8 := by norm_num
      _ ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hu 8
  have hwsmall : w ≤ 1 / 2 ^ 200 := by
    rw [hwdef, div_le_div_iff₀ hm0 (by positivity)]
    linarith only [hm240]
  have husmall : 374784 * W0 / u ≤ 374784 * W0 / 2 ^ 30 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hu
  have hsmall : 32 * w * W0 + 2 * sCoef * cCharge * w + 374784 * W0 / u ≤ 13 / 1000 := by
    have h1 : (32 * W0 + 2 * sCoef * cCharge) * w ≤
        (32 * W0 + 2 * sCoef * cCharge) * (1 / 2 ^ 200) :=
      mul_le_mul_of_nonneg_left hwsmall (by positivity)
    have h2 : (32 * W0 + 2 * sCoef * cCharge) * (1 / 2 ^ 200) + 374784 * W0 / 2 ^ 30 ≤
        13 / 1000 := by
      rw [hW0]; norm_num [sCoef, cCharge]
    linarith only [h1, h2, husmall]
  have hfin := mul_le_mul_of_nonneg_left hsmall hb0.le
  have hE' : bR * (w ^ 2 * E) = p * w * E := by rw [hp]; ring
  have k1 : 2 * sCoef * w * T ≤ 2 * sCoef * w * Q +
      2 * sCoef * w * (cCharge * bR * (bR - Ψ)) + 2 * sCoef * w * (W0 * D) := by
    calc _ ≤ _ := hA
      _ = _ := by ring
  have k2 : p * w * (2 * Q) + p * w * E ≤ 32 * bR + 32 * w * W0 * bR := by
    have h : p * w * (2 * Q + E) = p * w * (2 * Q) + p * w * E := by ring
    have h' : p * w * (m ^ 2 / 32 + sR * W0) = p * w * (m ^ 2 / 32) + p * w * (sR * W0) := by
      ring
    rw [h, h', hC1] at hC
    exact hC.trans (by linarith only [hC2])
  have k3 : bR * (32 * w * W0 + 2 * sCoef * cCharge * w + 374784 * W0 / u) =
      32 * w * W0 * bR + 2 * sCoef * cCharge * w * bR + bR * (374784 * W0 / u) := by ring
  have k4 : bR * (32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000) =
      32 * bR + 2 * cCharge * sCoef ^ 2 * bR + 14 / 1000 * bR := by ring
  rw [k3] at hfin
  rw [k4, hE'] at hlow
  generalize 2 * sCoef * w * T = x1 at *
  generalize 2 * sCoef * w * Q = x2 at *
  generalize 2 * sCoef * w * (cCharge * bR * (bR - Ψ)) = x3 at *
  generalize 2 * sCoef * w * (W0 * D) = x4 at *
  generalize p * w * (2 * Q) = x5 at *
  generalize p * w * E = x6 at *
  generalize 2 * cCharge * sCoef ^ 2 * Ψ = x7 at *
  generalize 2 * cCharge * sCoef ^ 2 * bR = x8 at *
  generalize 2 * sCoef * cCharge * w * bR = x9 at *
  generalize bR * (374784 * W0 / u) = x10 at *
  generalize 32 * w * W0 * bR = x11 at *
  linarith only [hlow, k1, hB, k2, hD1, hE, hfin, hb0]

/-- §§2–4 of the note for `R = 32` (`A₀ = 5`, `s = 9749/1000`, `ε = 1/1250`): a graph on
`U ⊆ [M]` with few edges and few edge-free additive quadruples, and an independent Sidon
seed `S ⊆ U` of size between `(1 − τ)m − 160 m^(7/8)` and `m`, leave fewer than
`(s + ε) τ m` outsiders. Otherwise take `B₀` of size `⌈(s + ε)τm⌉ ≤ m/3`, remove `Z`
(`16/(9·18⁴) < ετ`), take `B` of size `b = ⌈sτm⌉` and `w = 1/(τm)`; sum lemma 7 over
`x ∈ B` (mass `|S| w ≥ 31 − 5120 m^(-1/8)`) and apply `no_room`. -/
theorem few_outsiders_of_inputs (inputs : OutsiderInputs)
    {M : ℕ} {U S : Finset ℕ} {G : SimpleGraph ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) (hU : U ⊆ host M) (hSU : S ⊆ U)
    (hsid : IsSidon (S : Set ℕ)) (hind : G.IsIndepSet (S : Set ℕ))
    (hedges : ((adjacentPairs G U).card : ℝ) ≤ 101 / 20 * Real.sqrt M ^ (9 / 8 : ℝ))
    (hquads : ((edgeFreeQuadruples G U).card : ℝ) ≤
      5 * (101 / 100) ^ 3 * Real.sqrt M ^ (11 / 8 : ℝ))
    (hle : (S.card : ℝ) ≤ Real.sqrt M)
    (hge : (1 - tau) * Real.sqrt M - 160 * Real.sqrt M ^ (7 / 8 : ℝ) ≤ S.card) :
    ((U \ S).card : ℝ) < (sCoef + eps) * tau * Real.sqrt M := by
  classical
  by_contra hcon
  rw [not_lt] at hcon
  have hm₀ : 0 < Real.sqrt M := lt_of_lt_of_le (by norm_num) hm
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hm₀; simp at hm₀
    · exact h
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt M ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hu₀ : 0 < u := hu ▸ Real.rpow_pos_of_pos hm₀ _
  have hu8 : Real.sqrt M = u ^ 8 := by rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h78 : Real.sqrt M ^ (7 / 8 : ℝ) = u ^ 7 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h158 : Real.sqrt M ^ (15 / 8 : ℝ) = u ^ 15 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hlarge : (2 ^ 30 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [← hu8]
    exact le_trans (by norm_num) hm
  -- the tested outsiders
  have hn₀ : ⌈(sCoef + eps) * tau * Real.sqrt M⌉₊ ≤ (U \ S).card := Nat.ceil_le.mpr hcon
  obtain ⟨B₀, hB₀, hB₀card⟩ := exists_subset_card_eq hn₀
  have hpos₀ : 0 ≤ (sCoef + eps) * tau * Real.sqrt M := by
    have : (0 : ℝ) ≤ (sCoef + eps) * tau := by norm_num [sCoef, eps, tau]
    exact mul_nonneg this hm₀.le
  have hB₀lt : (B₀.card : ℝ) < (sCoef + eps) * tau * Real.sqrt M + 1 := by
    rw [hB₀card]; exact Nat.ceil_lt_add_one hpos₀
  have hB₀ge : (sCoef + eps) * tau * Real.sqrt M ≤ B₀.card := by
    rw [hB₀card]; exact Nat.le_ceil _
  have hb₀ : (B₀.card : ℝ) ≤ Real.sqrt M / 3 := by
    norm_num [sCoef, eps, tau] at hB₀lt ⊢
    linarith only [hB₀lt, hm]
  obtain ⟨Z, hZ, hZcard, hrest⟩ :=
    inputs.incidences hm hU hSU hsid hind hedges hquads hle hB₀ hb₀
  have hpos : 0 ≤ sCoef * tau * Real.sqrt M := by
    have : (0 : ℝ) ≤ sCoef * tau := by norm_num [sCoef, tau]
    exact mul_nonneg this hm₀.le
  have hb : ⌈sCoef * tau * Real.sqrt M⌉₊ ≤ (B₀ \ Z).card := by
    have h1 := card_sdiff_add_card_eq_card hZ
    have h2 : ((B₀ \ Z).card : ℝ) = (B₀.card : ℝ) - Z.card := by
      rw [← h1]; push_cast; ring
    have h3 := Nat.ceil_lt_add_one hpos
    have h4 : ((⌈sCoef * tau * Real.sqrt M⌉₊ : ℕ) : ℝ) < ((B₀ \ Z).card : ℝ) := by
      rw [h2]
      norm_num [sCoef, eps, tau] at h3 hB₀ge hZcard ⊢
      linarith only [h3, hB₀ge, hZcard, hm]
    exact_mod_cast h4.le
  obtain ⟨B, hBsub, hBcard⟩ := exists_subset_card_eq hb
  obtain ⟨P, g, hP, hdisc, hD, hg⟩ := hrest B hBsub
  have hBU : B ⊆ U \ S := (hBsub.trans sdiff_subset).trans hB₀
  have hBhost : B ⊆ host M \ S := fun x hx =>
    mem_sdiff.mpr ⟨hU (mem_sdiff.mp (hBU hx)).1, (mem_sdiff.mp (hBU hx)).2⟩
  have hS : S ⊆ host M := hSU.trans hU
  have hch := inputs.charging hMpos hS hBhost hP hD hg
  have hen := inputs.energy hMpos hS hsid
  have hcoord : ∀ a ∈ host M, coord M (a : ℤ) ∈ Set.Ioo (0 : ℝ) 32 := by
    intro a ha
    obtain ⟨h1, h2⟩ := mem_Icc.mp ha
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ M := by exact_mod_cast h2
    unfold coord
    push_cast
    exact ⟨div_pos (by linarith only [h1']) hMr,
      (div_lt_iff₀ hMr).mpr (by linarith only [h2'])⟩
  have hw₀ : (0 : ℝ) ≤ 32 / Real.sqrt M := by positivity
  have hmass : 31 - 1 / 10 ^ 5 ≤ (S.card : ℝ) * (32 / Real.sqrt M) := by
    rw [← mul_div_assoc, le_div_iff₀ hm₀]
    rw [h78] at hge
    have h1 : 5120 * u ^ 7 ≤ 1 / 10 ^ 5 * Real.sqrt M := by
      rw [hu8]
      have : (5120 : ℝ) * u ^ 7 ≤ 1 / 10 ^ 5 * u * u ^ 7 :=
        mul_le_mul_of_nonneg_right (by linarith only [hlarge]) (pow_pos hu₀ 7).le
      linarith only [this, show (1 : ℝ) / 10 ^ 5 * u * u ^ 7 = 1 / 10 ^ 5 * u ^ 8 by ring]
    norm_num [tau] at hge
    linarith only [hge, h1]
  have hBne : B.Nonempty := by
    apply card_pos.mp
    rw [hBcard]
    apply Nat.ceil_pos.mpr
    have : (0 : ℝ) < sCoef * tau := by norm_num [sCoef, tau]
    exact mul_pos this hm₀
  have hlow : ∀ x ∈ B, (32 + 2 * cCharge * sCoef ^ 2 + 14 / 1000 : ℝ) <
      (32 / Real.sqrt M) ^ 2 * (∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a')) +
        2 * sCoef * (32 / Real.sqrt M) * (∑ a ∈ S,
          (zScore (coord M a - coord M x) -
            vCharge (coord M a - coord M x) * psi (coord M (iso (g x) a)))) +
        2 * cCharge * sCoef ^ 2 * psi (coord M x) := by
    intro x hx
    have h := inputs.lower S (fun a : ℕ => coord M (a : ℤ)) hw₀
      (fun a ha => hcoord a (hS ha)) hmass (hcoord x (mem_sdiff.mp (hBhost hx)).1) (g x).1
      (if (g x).1 then 32 * (((g x).2 : ℝ) - 1) / M else 32 * ((g x).2 : ℝ) / M)
    simp only [coord_iso] at h
    exact h
  have hsum := sum_lt_sum_of_nonempty hBne hlow
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← mul_sum] at hsum
  have hb1 : sCoef * Real.sqrt M / 32 ≤ (B.card : ℝ) := by
    rw [hBcard]
    have := Nat.le_ceil (sCoef * tau * Real.sqrt M)
    norm_num [tau] at this ⊢
    linarith only [this]
  have hb2 : (B.card : ℝ) < sCoef * Real.sqrt M / 32 + 1 := by
    rw [hBcard]
    have := Nat.ceil_lt_add_one hpos
    norm_num [tau] at this ⊢
    linarith only [this]
  rw [h158] at hdisc
  rw [kernel_zero] at hch hen
  refine no_room (W0 := 17 / 175 + 192 / 25) hlarge hu8
    (div_mul_cancel₀ 32 hm₀.ne') rfl hb1 hb2 hle
    (sum_nonneg fun d _ => kernel_nonneg _) (sum_nonneg fun y _ => psi_nonneg _)
    (Nat.cast_nonneg _) hdisc
    hch ?_ hsum
  rw [hsq]
  exact hen

/-- The four inputs of `few_outsiders`. -/
theorem few_outsiders_inputs : OutsiderInputs where
  incidences := @incidence
  charging := @second_occurrence
  energy := @missing_energy
  lower := @seed_lower

/-! ## The cover from lemmas 1–7 (no admission of its own) -/

/-- The seven inputs of the cover. -/
structure CoverInputs : Prop extends OutsiderInputs where
  initial : type_of% @exceptional_card_32
  census : type_of% @leaf_census
  count : type_of% @leaf_count

/-- The initial fingerprints at `τ = 1/32`: extensions of size at most `A₀ m = 5m`. -/
def initialFamily (M : ℕ) : Finset (Finset ℕ) :=
  (host M).powerset.filter fun T =>
    (T.card : ℝ) ≤ 2 * fingerprintRate M tau * Real.sqrt M ∧
    ((extension M T).card : ℝ) ≤ 5 * Real.sqrt M

open private small_family_card geom_sum_le from ErdosSwarm.Erdos530Gap.Assembly in
/-- The count of `fingerprint_count`, which only uses the bound on `|T|`. -/
private theorem initial_count {M : ℕ} (hM : 2 ≤ M) :
    ((initialFamily M).card : ℝ) ≤ Real.exp (coverLog M tau) := by
  let x := 2 * fingerprintRate M tau * Real.sqrt M
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog := Real.log_nonneg hM'
  have hx : 0 ≤ x := by unfold x fingerprintRate tau; positivity
  have hnum : (initialFamily M).card ≤ M ^ (⌊x⌋₊ + 1) := by
    refine (small_family_card (B := host M) (k := ⌊x⌋₊) (fun T hT => ?_)).trans ?_
    · have ht := mem_filter.mp hT
      exact ⟨mem_powerset.mp ht.1, Nat.le_floor ht.2.1⟩
    · simpa [host] using geom_sum_le hM ⌊x⌋₊
  calc ((initialFamily M).card : ℝ) ≤ (M : ℝ) ^ (⌊x⌋₊ + 1) := by exact_mod_cast hnum
       _ = Real.exp (((⌊x⌋₊ + 1 : ℕ) : ℝ) * Real.log M) := by
         rw [Real.exp_nat_mul, Real.exp_log (by positivity : 0 < (M : ℝ))]
       _ ≤ Real.exp (coverLog M tau) := by
         apply Real.exp_le_exp.mpr
         unfold coverLog
         push_cast
         exact mul_le_mul_of_nonneg_right
           (by change (⌊x⌋₊ : ℝ) + 1 ≤ x + 1; linarith [Nat.floor_le hx]) hlog

open private prob_extension_le exists_small_sample triples support supports
  support_properties excludes_extension from ErdosSwarm.Erdos530Gap.Fingerprint in
/-- The accepted sampler, used as in `Erdos530Gap428.Assembly`: it excludes every point
outside `S ∪ E`, so `|C₁(T)| ≤ |S| + |E| < (1 − τ)m + 1 + 124 τ m < 5m`. -/
private theorem initial_cover (inputs : CoverInputs) {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / tau ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M tau) :
    ∃ T ∈ initialFamily M, T ⊆ S := by
  classical
  let m := Real.sqrt M
  let q := fingerprintRate M tau
  let E := exceptional M tau S
  let X := host M \ (S ∪ E)
  change 10 ^ 14 / tau ^ 2 ≤ m at hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num [tau]) hm
  have hM : 2 < (M : ℝ) := by
    have hsq : m ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
    norm_num [tau] at hm
    nlinarith only [hm, hsq, sq_nonneg (m - 2)]
  have hlog := Real.log_pos (by linarith : 1 < (M : ℝ))
  have hceil : (S.card : ℝ) < (1 - tau) * m + 1 :=
    hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by norm_num [tau]) hm₀.le)
  have hsize : (S.card : ℝ) ≤ m := by
    norm_num [tau] at hm hceil
    linarith
  have hxdata {x : ℕ} (hx : x ∈ X) : x ∉ S ∧ tau * m / 10000 ≤ (tripleCount S x : ℝ) := by
    obtain ⟨hxH, hxU⟩ := mem_sdiff.mp hx
    have hxs : x ∉ S := fun h => hxU (mem_union_left _ h)
    exact ⟨hxs, le_of_not_gt fun h =>
      hxU (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH, hxs⟩, h⟩))⟩
  obtain ⟨T, hTS, hTcard, hTX⟩ :
      ∃ T ⊆ S, (T.card : ℝ) ≤ 2 * q * m ∧ ∀ x ∈ X, x ∉ extension M T := by
    by_cases hq : q < 1
    · have hv : 0 < 3240000 * Real.log M / (tau * m) := by unfold tau; positivity
      have hqpos : 0 < q := Real.rpow_pos_of_pos hv _
      let p : unitInterval := ⟨q, hqpos.le, hq.le⟩
      have hcube : q ^ 3 = 3240000 * Real.log M / (tau * m) := by
        change (_ ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = _
        rw [← Real.rpow_mul_natCast hv.le]; norm_num
      apply exists_small_sample p hM hm₀ hqpos hsize (sdiff_subset (s := host M))
      intro x hx
      obtain ⟨hxs, ht⟩ := hxdata hx
      have hexp : 2 * Real.log M ≤ q ^ 3 * (tripleCount S x : ℝ) / 162 := calc
        _ = q ^ 3 * (tau * m / 10000) / 162 := by rw [hcube]; field_simp [tau]; ring
        _ ≤ _ := by gcongr
      calc
        _ ≤ Real.exp (-q ^ 3 * (tripleCount S x : ℝ) / 162) := prob_extension_le p hsid hxs
        _ ≤ Real.exp (-(2 * Real.log M)) := Real.exp_le_exp.mpr (by linarith only [hexp])
        _ = 1 / (M : ℝ) ^ 2 := by
          rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log (by linarith : 0 < (M : ℝ))]
          ring
    · refine ⟨S, Subset.rfl, hsize.trans (le_mul_of_one_le_left hm₀.le (by linarith)), ?_⟩
      intro x hx
      obtain ⟨hxs, ht⟩ := hxdata hx
      have hp : (0 : ℝ) < (tripleCount S x : ℝ) :=
        (div_pos (mul_pos (by norm_num [tau]) hm₀) (by norm_num)).trans_le ht
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (triples S x).card by exact_mod_cast hp)
      have he : support t ∈ supports S x := mem_image_of_mem _ ht
      exact excludes_extension hxs he (support_properties he).2.1
  have hC : extension M T ⊆ S ∪ E := fun x hx => by
    by_contra h
    exact hTX x (mem_sdiff.mpr ⟨(mem_filter.mp hx).1, h⟩) hx
  have hcard : ((extension M T).card : ℝ) ≤ (S.card : ℝ) + E.card := by
    exact_mod_cast (card_le_card hC).trans (card_union_le _ _)
  have hE := inputs.initial hm hS hsid hk
  change (E.card : ℝ) < 124 * tau * m at hE
  have hc : ((extension M T).card : ℝ) ≤ 5 * m := by
    norm_num [tau] at hE hceil hm ⊢
    linarith only [hcard, hceil, hE, hm]
  exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr (hTS.trans hS), hTcard, hc⟩, hTS⟩

/-- One initial container `C` and one Sidon target: the leaf of the level-`⌈m^(1/8)⌉` run
contains the target and has `|F ∪ U| ≤ (1 + Kτ)m`. Choose an independent seed
`S' ⊆ S ∩ U` with `|F| + |S'| = k`; then `|F ∪ U| = k + |U \ S'|` and lemma 4 applies.
The allowance is `(K − s − ε + 1)τ m = m/160000 ≥ 1`. -/
private theorem refined_size (inputs : CoverInputs) {M : ℕ} {C S : Finset ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) (hC : C ⊆ host M)
    (hn : (C.card : ℝ) ≤ 5 * Real.sqrt M) (hSC : S ⊆ C) (hsid : IsSidon (S : Set ℕ))
    (hk : seedSize M tau ≤ S.card) :
    let L := (follow C (level8 (Real.sqrt M)) S).1.leaf
    S ⊆ L.fixed ∪ L.live ∧ L.fixed ∪ L.live ⊆ C ∧
      ((L.fixed ∪ L.live).card : ℝ) ≤ (1 + K * tau) * Real.sqrt M := by
  classical
  intro L
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = Real.sqrt M := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l : ℕ, l = level8 m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = m ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  rw [← hmdef] at hm hn ⊢
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hm
  have hu₀ : 0 < u := hu ▸ Real.rpow_pos_of_pos hm₀ _
  have hu8 : u ^ 8 = m := by rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h78 : m ^ (7 / 8 : ℝ) = u ^ 7 := by rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h98 : m ^ (9 / 8 : ℝ) = u ^ 9 := by rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have h118 : m ^ (11 / 8 : ℝ) = u ^ 11 := by
    rw [hu, ← Real.rpow_mul_natCast hm₀.le]; norm_num
  have hlarge : (2 ^ 30 : ℝ) ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 8) (by decide) hu₀.le
    rw [hu8]
    exact le_trans (by norm_num) hm
  have hlu : u ≤ (l : ℝ) := by rw [hu, hldef]; exact Nat.le_ceil _
  have hlu' : (l : ℝ) ≤ 101 / 100 * u := by
    have h' : (l : ℝ) < u + 1 := by
      rw [hldef, hu]
      exact Nat.ceil_lt_add_one (Real.rpow_nonneg hm₀.le (1 / 8 : ℝ))
    linarith only [h', hlarge]
  have hl₀ : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hl3 : 3 ≤ l := by exact_mod_cast (show (3 : ℝ) ≤ l by linarith only [hlu, hlarge])
  have hLdef : L = (follow C l S).1.leaf := by rw [hldef, hmdef]
  clear_value L
  subst hLdef
  obtain ⟨_, _, hfollow, hinside, hdisj, hfixed⟩ := refinement_path C S l hl3 hSC hsid
  obtain ⟨hyes, _⟩ := refinement_accounting C S l hl3 hSC hsid
  obtain ⟨hedge, hquad⟩ := inputs.census C S l hl3 hSC hsid
  set F := (follow C l S).1.fixed with hF
  set U := (follow C l S).1.live with hU
  have hcov : S ⊆ F ∪ U := hfollow.1
  have hindep : (follow C l S).1.leaf.graph.IsIndepSet ((S ∩ U : Finset ℕ) : Set ℕ) :=
    hfollow.2
  change S ⊆ F ∪ U ∧ F ∪ U ⊆ C ∧ ((F ∪ U).card : ℝ) ≤ _
  refine ⟨hcov, hinside, ?_⟩
  -- the recorded set is small
  have hFl : (l : ℝ) * F.card ≤ 160 * u ^ 8 := by
    have h : l * F.card ≤ 32 * C.card := by nlinarith only [hfixed, hyes]
    have h' : (l : ℝ) * F.card ≤ 32 * C.card := by exact_mod_cast h
    rw [hu8]
    linarith only [h', hn]
  have hFu : (F.card : ℝ) ≤ 160 * u ^ 7 := by
    have h1 : u * F.card ≤ u * (160 * u ^ 7) := by
      calc u * F.card ≤ l * F.card := mul_le_mul_of_nonneg_right hlu (Nat.cast_nonneg _)
        _ ≤ 160 * u ^ 8 := hFl
        _ = u * (160 * u ^ 7) := by ring
    exact le_of_mul_le_mul_left h1 hu₀
  -- the seed size
  have hkle : (1 - tau) * m ≤ (seedSize M tau : ℝ) := by rw [hmdef]; exact Nat.le_ceil _
  have hklt : (seedSize M tau : ℝ) < (1 - tau) * m + 1 := by
    rw [hmdef]
    exact Nat.ceil_lt_add_one (mul_nonneg (by norm_num [tau]) (Real.sqrt_nonneg _))
  have hu7 : 0 < u ^ 7 := pow_pos hu₀ 7
  have hFm : 160 * u ^ 7 ≤ (1 - tau) * m := by
    rw [← hu8]
    have h : 160 * u ^ 7 ≤ (1 - tau) * u * u ^ 7 :=
      mul_le_mul_of_nonneg_right (by norm_num [tau]; linarith only [hlarge]) hu7.le
    calc 160 * u ^ 7 ≤ (1 - tau) * u * u ^ 7 := h
      _ = _ := by ring
  have hFk : F.card ≤ seedSize M tau := by
    exact_mod_cast (hFu.trans hFm).trans hkle
  have hcap : S.card ≤ F.card + (S ∩ U).card := by
    have hsub : S ⊆ F ∪ (S ∩ U) := fun x hx => by
      rcases mem_union.mp (hcov hx) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, h⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  obtain ⟨S', hS', hS'card⟩ :=
    exists_subset_card_eq (show seedSize M tau - F.card ≤ (S ∩ U).card by omega)
  have hS'U : S' ⊆ U := hS'.trans inter_subset_right
  have hS'real : (S'.card : ℝ) = (seedSize M tau : ℝ) - F.card := by
    rw [hS'card, Nat.cast_sub hFk]
  have hl2 : 8 * l ^ 2 ≤ 3 * l ^ 3 := by nlinarith only [hl3, sq_nonneg l]
  have hout := few_outsiders_of_inputs inputs.toOutsiderInputs (M := M) (U := U) (S := S') (G := (follow C l S).1.leaf.graph)
    (by rw [← hmdef]; exact hm) ((subset_union_right.trans hinside).trans hC) hS'U
    (Set.IsSidon.subset hsid (hS'.trans inter_subset_left))
    (hindep.mono (coe_subset.mpr hS'))
    (by
      rw [← hmdef, h98]
      have h : ((adjacentPairs (follow C l S).1.leaf.graph U).card : ℝ) ≤ C.card * l := by
        exact_mod_cast hedge
      calc _ ≤ (C.card : ℝ) * l := h
        _ ≤ 5 * m * (101 / 100 * u) := mul_le_mul hn hlu' hl₀ (by positivity)
        _ = 101 / 20 * u ^ 9 := by rw [← hu8]; ring)
    (by
      rw [← hmdef, h118]
      have h : 4 * (edgeFreeQuadruples (follow C l S).1.leaf.graph U).card ≤
          4 * (C.card * l ^ 3) := by nlinarith only [hquad, hl2, Nat.zero_le C.card]
      have h' : ((edgeFreeQuadruples (follow C l S).1.leaf.graph U).card : ℝ) ≤
          C.card * (l : ℝ) ^ 3 := by exact_mod_cast Nat.le_of_mul_le_mul_left h (by norm_num)
      calc _ ≤ (C.card : ℝ) * (l : ℝ) ^ 3 := h'
        _ ≤ 5 * m * (101 / 100 * u) ^ 3 :=
          mul_le_mul hn (pow_le_pow_left₀ hl₀ hlu' 3) (by positivity) (by positivity)
        _ = 5 * (101 / 100) ^ 3 * u ^ 11 := by rw [← hu8]; ring)
    (by
      rw [← hmdef, hS'real]
      have h1 : (1 : ℝ) ≤ tau * m := by norm_num [tau]; linarith only [hm]
      linarith only [hklt, h1, Nat.cast_nonneg (α := ℝ) F.card])
    (by
      rw [← hmdef, h78, hS'real]
      linarith only [hkle, hFu])
  rw [← hmdef] at hout
  have hsplit : (F ∪ U).card = seedSize M tau + (U \ S').card := by
    have h1 : (F ∪ U).card = F.card + U.card := card_union_of_disjoint hdisj
    have h2 := card_sdiff_add_card_eq_card hS'U
    omega
  rw [hsplit]
  push_cast
  have h1 : (1 : ℝ) ≤ (K - sCoef - eps + 1) * tau * m := by
    norm_num [K, sCoef, eps, tau]
    linarith only [hm]
  linarith only [hout, hklt, h1]

/-- Theorem 1 of the note at `τ = 1/32` from lemmas 1–4: refine every initial container at
level `⌈m^(1/8)⌉` and keep the outputs `F ∪ U` of the stated size. -/
theorem cover_35_4_of_inputs (inputs : CoverInputs) {M : ℕ}
    (hm : (2 : ℝ) ^ 240 ≤ Real.sqrt M) :
    ∃ 𝒞 : Finset (Finset ℕ),
      (𝒞.card : ℝ) ≤ Real.exp (coverLog M tau + recordLog (Real.sqrt M)) ∧
      (∀ C ∈ 𝒞, C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M) ∧
      ∀ S ⊆ host M, IsSidon (S : Set ℕ) → seedSize M tau ≤ S.card → ∃ C ∈ 𝒞, S ⊆ C := by
  classical
  let out (T : Finset ℕ) : Finset (Finset ℕ) :=
    (leaves (extension M T) (level8 (Real.sqrt M))).image fun L => L.fixed ∪ L.live
  let 𝒞 := ((initialFamily M).biUnion out).filter fun C =>
    C ⊆ host M ∧ (C.card : ℝ) ≤ (1 + K * tau) * Real.sqrt M
  have hscale : 10 ^ 14 / tau ^ 2 ≤ Real.sqrt M := le_trans (by norm_num [tau]) hm
  have hM : 2 ≤ M := by
    have hsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
    have h2 : (2 : ℝ) ≤ M := by nlinarith only [hm, hsq]
    exact_mod_cast h2
  refine ⟨𝒞, ?_, fun C hC => (mem_filter.mp hC).2, ?_⟩
  · calc (𝒞.card : ℝ) ≤ (((initialFamily M).biUnion out).card : ℝ) :=
          Nat.cast_le.mpr (card_filter_le _ _)
      _ ≤ ∑ T ∈ initialFamily M, ((out T).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _T ∈ initialFamily M, Real.exp (recordLog (Real.sqrt M)) :=
          sum_le_sum fun T hT =>
            (Nat.cast_le.mpr card_image_le).trans (inputs.count hm (mem_filter.mp hT).2.2)
      _ = (initialFamily M).card * Real.exp (recordLog (Real.sqrt M)) := by simp
      _ ≤ Real.exp (coverLog M tau) * Real.exp (recordLog (Real.sqrt M)) :=
          mul_le_mul_of_nonneg_right (initial_count hM) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  · intro S hS hsid hk
    obtain ⟨S₀, h₀, hk₀⟩ := exists_subset_card_eq hk
    obtain ⟨T, hT, hT₀⟩ :=
      initial_cover inputs hscale (h₀.trans hS) (Set.IsSidon.subset hsid h₀) hk₀
    have hTS := hT₀.trans h₀
    have hSC : S ⊆ extension M T := fun x hx =>
      mem_filter.mpr ⟨hS hx, Set.IsSidon.subset hsid (insert_subset hx hTS)⟩
    obtain ⟨h1, h2, h3⟩ := refined_size inputs hm (filter_subset _ _)
      (mem_filter.mp hT).2.2 hSC hsid hk
    refine ⟨_, mem_filter.mpr ⟨mem_biUnion.mpr ⟨T, hT, mem_image.mpr
      ⟨_, mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr hSC, hsid⟩, rfl⟩, rfl⟩⟩,
      h2.trans (filter_subset _ _), h3⟩, h1⟩

/-- 8. `Parameters.lean`. §5 at `m₀ = 2^360`: the endpoint error with the tail is below the
margin, and the three entropies fit under the Hoeffding exponent with the reserve to spare.
Follow `Erdos530Gap428.entropy_and_error`: with `u = m^(1/8) ≥ 2^45`,
`e_m = 52/u + 64/u²`; `coverLog/m ≤ 4q·log m + 2 log m/m` with
`(4 q log m)³ = 64·3240000·32·2·(log m)⁴/m`; `refinementLog/m = 96 log m/u²`; and
`recordLog/m = 160 (1 + (log m)/8 − log 32)/u`, which decreases for `u > 32` and at `2^360`
is at most `160·(1 + 40·(7/10))/2^45 < 1.32·10⁻¹⁰ < z₀² − 10⁻¹⁴ = 1.4399·10⁻¹⁰`
(use `1/2 ≤ log 2 ≤ 7/10`; this is the only tight comparison). -/
theorem entropy_and_error_103 {M : ℕ} (hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M) :
    intervalError (Real.sqrt M) + tail < gap ∧
      coverLog M tau + recordLog (Real.sqrt M) + refinementLog (Real.sqrt M) <
        (tail ^ 2 - reserve) * Real.sqrt M := by
  sorry

/-! ## The host calculation (no admission of its own) -/

/-- The eight inputs: the seven of the cover and the parameter estimate. -/
structure Inputs : Prop extends CoverInputs where
  entropy : type_of% @entropy_and_error_103

/-- The floor uses `keep = 1 − δ − η`. The last bound supplies the deviation for the
accepted upper Hoeffding tail on the full host. -/
private theorem host_bounds (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host103 N
    N ≤ M ∧ M ≤ 2 * N ∧ (2 : ℝ) ^ 360 ≤ Real.sqrt M ∧
      (1 - tau) * Real.sqrt M < (102 / 103 : ℝ) * Real.sqrt N ∧
      (delta : ℝ) * M + (eta / 2) * N ≤ (M : ℝ) - N := by
  let M := host103 N
  have hu : 0 < keep := by norm_num [keep, delta, eta]
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have hfloor : (M : ℝ) ≤ N / keep := Nat.floor_le (by positivity)
  have hright : (N : ℝ) / keep < M + 1 := Nat.lt_floor_add_one _
  have hleft := (le_div_iff₀ hu).mp hfloor
  have hNM : N ≤ M := by
    apply Nat.le_floor
    apply (le_div_iff₀ hu).mpr
    exact mul_le_of_le_one_right hN₀.le (by norm_num [keep, delta, eta])
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hMN : M ≤ 2 * N := by
    norm_num [keep, delta, eta] at hleft
    exact_mod_cast (show (M : ℝ) ≤ 2 * (N : ℝ) by linarith)
  have hm : (2 : ℝ) ^ 360 ≤ Real.sqrt M := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hN'.trans hNM'
  refine ⟨hNM, hMN, hm, ?_, ?_⟩
  · have hcoef : (1 - tau) ^ 2 < (102 / 103 : ℝ) ^ 2 * keep := by
      norm_num [tau, keep, delta, eta]
    have hM₀ := hN₀.trans_le hNM'
    apply (sq_lt_sq₀ (mul_nonneg (by norm_num [tau]) (Real.sqrt_nonneg _)) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hM₀.le, Real.sq_sqrt hN₀.le]
    calc _ < ((102 / 103 : ℝ) ^ 2 * keep) * M := mul_lt_mul_of_pos_right hcoef hM₀
         _ = (102 / 103 : ℝ) ^ 2 * (M * keep) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hleft (by positivity)
  · have hr := (div_lt_iff₀ hu).mp hright
    change (delta : ℝ) * M + eta / 2 * N ≤ (M : ℝ) - N
    norm_num [keep, delta, eta] at hr ⊢
    linarith only [hr, hNM', hN']

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- Apply the accepted single-container deletion theorem `container_tail` at `z₀` to every
member of the cover and take a union. Here `(1 − 2δ) + δ(1 + Kτ) + g = 1 − τ` exactly. -/
private theorem large_sidon_probability (inputs : Inputs) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host103 N
    (deletionLaw (host M) delta).real
      {ω | containsSidon (host M \ deleted (host M) ω) (seedSize M tau)} < 1 / 4 := by
  let M := host103 N
  let m := Real.sqrt M
  let k := seedSize M tau
  obtain ⟨_, _, hm, _, _⟩ := host_bounds N hN
  have hm₀ : 0 ≤ m := Real.sqrt_nonneg _
  obtain ⟨herr, hbudget⟩ := inputs.entropy hm
  obtain ⟨𝒞, hcount, hsize, hseed⟩ :=
    cover_35_4_of_inputs inputs.toCoverInputs (le_trans (by norm_num) hm)
  let bad (C : Finset ℕ) : Set (Mask (host M)) :=
    {ω | containsSidon (C \ deleted (host M) ω) k}
  have hcover : {ω | containsSidon (host M \ deleted (host M) ω) k} ⊆ ⋃ C ∈ 𝒞, bad C := by
    rintro ω ⟨S, hS, hsid, hk⟩
    obtain ⟨C, hC, hSC⟩ := hseed S (hS.trans sdiff_subset) hsid hk.ge
    refine Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC, S, ?_, hsid, hk⟩⟩
    exact fun x hx => mem_sdiff.mpr ⟨hSC hx, (mem_sdiff.mp (hS hx)).2⟩
  have hprob (C) (hC : C ∈ 𝒞) :
      (deletionLaw (host M) delta).real (bad C) ≤ Real.exp (refinementLog m - tail ^ 2 * m) := by
    obtain ⟨hCM, hc⟩ := hsize C hC
    have hc' := hc.trans
      (mul_le_mul_of_nonneg_right (by norm_num [K, tau] : 1 + K * tau ≤ 2) hm₀)
    apply container_tail ⟨refinement_path, refinement_accounting⟩ exists_deletion_kernel
      (@bernoulli_card_hoeffding) hCM (le_trans (by norm_num) hm) hc'
      delta (by norm_num [delta]) (by norm_num [tail])
    apply le_trans _ (Nat.le_ceil ((1 - tau) * m))
    have he := mul_le_mul_of_nonneg_right herr.le hm₀
    change (intervalError m + tail) * m ≤ gap * m at he
    change (1 - 2 * (delta : ℝ)) * m + (delta : ℝ) * C.card +
      (intervalError m + tail) * m ≤ (1 - tau) * m
    change (C.card : ℝ) ≤ (1 + K * tau) * m at hc
    norm_num [K, tau, delta, gap] at hc he ⊢
    linarith only [hc, he]
  calc
    _ ≤ (𝒞.card : ℝ) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      finite_union_bound _ _ bad _ _ hcover hprob
    _ ≤ Real.exp (coverLog M tau + recordLog m) * Real.exp (refinementLog m - tail ^ 2 * m) :=
      mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)
    _ ≤ Real.exp (-(reserve * m)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change coverLog M tau + recordLog m + refinementLog m < (tail ^ 2 - reserve) * m at hbudget
      linarith only [hbudget]
    _ < _ := exp_neg_lt_quarter (by norm_num [reserve]; linarith only [hm])

open private exp_neg_lt_quarter from ErdosSwarm.Erdos530Gap.Assembly in
/-- The full-host upper tail works with excess `ηN/2`. (The note uses Chebyshev; the
accepted Hoeffding tail gives the same `1/4` with room.) -/
private theorem short_probability (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    let M := host103 N
    (deletionLaw (host M) delta).real {ω | (host M \ deleted (host M) ω).card < N} < 1 / 4 := by
  let M := host103 N
  let Ω := host M
  obtain ⟨_, hM, _, _, hdiff⟩ := host_bounds N hN
  have hcard : Ω.card = M := by simp [Ω, host]
  have hcap : (Ω.card : ℝ) ≤ 2 * N := by rw [hcard]; exact_mod_cast hM
  have hN' : (2 : ℝ) ^ 720 ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := lt_of_lt_of_le (by norm_num) hN'
  have htail := (bernoulli_card_hoeffding (Ω := Ω) (B := Ω) Subset.rfl delta hN₀
    (by norm_num [eta] : 0 < eta / 2) hcap).2
  have hsmall : Real.exp (-((eta / 2) ^ 2) * N) < 1 / 4 := by
    rw [neg_mul]
    apply exp_neg_lt_quarter
    norm_num [eta]
    linarith only [hN']
  refine (measureReal_mono (μ := deletionLaw Ω delta) ?_ (measure_ne_top _ _)).trans_lt
    (htail.trans_lt hsmall)
  intro ω hω
  let D := deleted Ω ω
  have hD : D ⊆ Ω := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_map.mp hx
    exact v.prop
  change (Ω \ D).card < N at hω
  change (delta : ℝ) * Ω.card + (eta / 2) * N ≤ ((D ∩ Ω).card : ℝ)
  rw [inter_eq_left.mpr hD, hcard]
  refine hdiff.trans ?_
  have hh := card_sdiff_add_card_eq_card hD
  have hs : M ≤ D.card + N := by omega
  have hs' : (M : ℝ) ≤ (D.card : ℝ) + N := by exact_mod_cast hs
  linarith

/-- The cover and the parameter estimate give the bound at the exact stated threshold. -/
theorem visible_gap_103_of_inputs (inputs : Inputs) (N : ℕ) (hN : 2 ^ 720 ≤ N) :
    (Erdos530FC.ell N : ℝ) < (102 / 103) * Real.sqrt N := by
  let Ω := host (host103 N)
  let μ := deletionLaw Ω delta
  let k := seedSize (host103 N) tau
  let large : Set (Mask Ω) := {ω | containsSidon (Ω \ deleted Ω ω) k}
  let short : Set (Mask Ω) := {ω | (Ω \ deleted Ω ω).card < N}
  have hlarge : μ.real large < 1/4 := large_sidon_probability inputs N hN
  have hshort : μ.real short < 1/4 := short_probability N hN
  have hne : large ∪ short ≠ Set.univ := by
    intro he
    have hu := measureReal_union_le (μ := μ) large short
    rw [he, probReal_univ] at hu
    linarith only [hu, hlarge, hshort]
  obtain ⟨ω, hω⟩ := (Set.ne_univ_iff_exists_notMem _).mp hne
  have hn : N ≤ (Ω \ deleted Ω ω).card := Nat.le_of_not_gt (fun h => hω (Or.inr h))
  have hbad : ¬ containsSidon (Ω \ deleted Ω ω) k := fun h => hω (Or.inl h)
  obtain ⟨_, hM, _, hc, _⟩ := host_bounds N hN
  obtain ⟨B, _, hB, h⟩ := trim_survivors sdiff_subset hn hM hbad hc.le
  exact ell_lt_of_host hB h

/-- Target for `Main.lean` once the eight admitted declarations of this file have proofs. -/
theorem visible_gap_103 :
    ∀ N : ℕ, 2 ^ 720 ≤ N → (Erdos530FC.ell N : ℝ) < (102 / 103) * Real.sqrt N :=
  visible_gap_103_of_inputs {
    toOutsiderInputs := few_outsiders_inputs
    initial := @exceptional_card_32
    census := leaf_census
    count := @leaf_count
    entropy := @entropy_and_error_103 }

end

end ErdosSwarm.Erdos530Gap103
