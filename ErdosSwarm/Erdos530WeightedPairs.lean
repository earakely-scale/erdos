import ErdosSwarm.Erdos530BinaryPairCount
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

/-!
# Finite weighted, sextuple and reflection bounds for binary-labelled real sets

The note `experiments/erdos530/lower-middle-energy2/binary-projection/WEIGHTED_PAIRS.md`
proves the cube equality classification and the asymptotic reflection obstruction.
All pairs are ordered and include the diagonal. Squaring both sides gives the
weighted and reflection estimates below.
-/

namespace ErdosSwarm.Erdos530WeightedPairs

open Finset ErdosSwarm.Erdos530BinaryPairCount ErdosSwarm.Erdos530SymbolSpace

noncomputable section

section Weighted

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable {C : Finset ℝ} (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f)

include hf in
private theorem label_of_gap {a b c d : C} (e : a.1 - b.1 = c.1 - d.1) :
    f a + f b = f c + f d := by
  have hneg (v : V) : -v = v := by
    simpa only [neg_smul, one_smul] using
      congrArg (fun t : ZMod 2 => t • v) (show -(1 : ZMod 2) = 1 by decide)
  simpa only [sub_eq_add_neg, hneg] using
    sub_eq_sub_iff_add_eq_add.mpr (hf a d c b (sub_eq_sub_iff_add_eq_add.mp e))

/-- Signed difference of an ordered pair of real points. -/
def gap {C : Finset ℝ} (p : C × C) : ℝ := p.1.1 - p.2.1

/-- Sum of an ordered pair, including its double when both points coincide. -/
def total {C : Finset ℝ} (p : C × C) : ℝ := p.1.1 + p.2.1

private theorem pair_ext {p q : C × C} (hd : gap p = gap q) (hs : total p = total q) :
    p = q := by
  unfold gap at hd
  unfold total at hs
  exact Prod.ext (Subtype.ext (by linarith only [hd, hs])) (Subtype.ext (by linarith only [hd, hs]))

/-- A fixed-gap pair together with any witness to its sum. -/
def sameSumAtGap (C : Finset ℝ) (d : ℝ) : Finset ((C × C) × (C × C)) :=
  univ.filter fun (p, q) => gap p = d ∧ total p = total q

include hf hi in
/-- At any fixed signed gap the sum of the sum multiplicities is at most the section size. -/
theorem card_sameSumAtGap_le (d : ℝ) : (sameSumAtGap C d).card ≤ C.card := by
  classical
  let first (x : (C × C) × (C × C)) := x.2.1
  suffices h : (sameSumAtGap C d).card ≤ (univ : Finset C).card by simpa using h
  apply card_le_card_of_injOn first (fun _ _ => mem_univ _)
  intro x hx y hy he
  obtain ⟨hdx, hsx⟩ := (mem_filter.mp hx).2
  obtain ⟨hdy, hsy⟩ := (mem_filter.mp hy).2
  have hd := hdx.trans hdy.symm
  have hl := label_of_gap f hf hd
  have hxsum := hf x.1.1 x.1.2 x.2.1 x.2.2 hsx
  have hysum := hf y.1.1 y.1.2 y.2.1 y.2.2 hsy
  change x.2.1 = y.2.1 at he
  have hright : x.2 = y.2 := by
    apply Prod.ext he
    apply hi
    have e := hxsum.symm.trans (hl.trans hysum)
    rw [he] at e
    exact add_left_cancel e
  exact Prod.ext (pair_ext hd (hsx.trans ((congrArg total hright).trans hsy.symm))) hright

/-- The first pair has a second representation of its gap and a third of its sum.
The witnesses can coincide with the first pair. -/
def sextuples (C : Finset ℝ) : Finset ((C × C) × (C × C) × (C × C)) :=
  univ.filter fun (p, q, r) => gap p = gap q ∧ total p = total r

/-- Number of ordered pairs giving one specified sum or signed difference. -/
def reps (A : Finset ℝ) (key : A × A → ℝ) (t : ℝ) : ℕ :=
  (univ.filter fun p => key p = t).card

/-- Fixing the first pair gives the intrinsic product of multiplicities summed in (6). -/
theorem card_sextuples_eq (C : Finset ℝ) : (sextuples C).card =
    ∑ p : C × C, reps C gap (gap p) * reps C total (total p) := by
  classical
  rw [sextuples, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  simp only [reps, card_filter, sum_mul]
  apply sum_congr rfl
  intro q _
  by_cases hd : gap p = gap q <;> simp [hd, eq_comm]

/-- The sum of squared multiplicities of the realized ordered binary label sums. -/
def labelEnergy {W : Type*} [Add W] (C : Finset ℝ) (f : C → W) : ℕ := by
  classical
  let label (p : C × C) := f p.1 + f p.2
  exact ∑ w ∈ (univ.image label), ((univ : Finset (C × C)).filter fun p => label p = w).card ^ 2

include hf in
/-- Retaining the gap witness and sum witness embeds the sextuples into
pairs of pairs having the same binary label sum. -/
theorem card_sextuples_le_labelEnergy : (sextuples C).card ≤ labelEnergy C f := by
  classical
  let P : Finset (C × C) := univ
  let label (p : C × C) := f p.1 + f p.2
  let W := P.image label
  let fiber (w : V) := P.filter fun p => label p = w
  let Q := univ.filter fun x : (C × C) × (C × C) => label x.1 = label x.2
  have inj : (sextuples C).card ≤ Q.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro x hx
      obtain ⟨hd, hs⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _, (label_of_gap f hf hd).symm.trans
        (hf x.1.1 x.1.2 x.2.2.1 x.2.2.2 hs)⟩
    · intro x hx y hy he
      obtain ⟨hdx, hsx⟩ := (mem_filter.mp hx).2
      obtain ⟨hdy, hsy⟩ := (mem_filter.mp hy).2
      have hd := congrArg (fun z : (C × C) × (C × C) => gap z.1) he
      have hs := congrArg (fun z : (C × C) × (C × C) => total z.2) he
      exact Prod.ext (pair_ext (hdx.trans (hd.trans hdy.symm)) (hsx.trans (hs.trans hsy.symm))) he
  apply inj.trans_eq
  calc
    Q.card = ∑ p ∈ P, (fiber (label p)).card := by
      simp only [Q, P, fiber, card_filter, Fintype.sum_prod_type]
      simp only [eq_comm]
    _ = ∑ w ∈ W, ∑ p ∈ fiber w, (fiber (label p)).card :=
      (sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem label hp) _).symm
    _ = labelEnergy C f := by
      apply sum_congr rfl
      intro w _
      calc
        _ = ∑ _p ∈ fiber w, (fiber w).card := by
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
        _ = _ := by simp [sq, fiber, P, label]

omit [Module (ZMod 2) V] in
include hi in
/-- For an injective labelling each label sum has at most one partner per first point. -/
theorem labelEnergy_le_cube : labelEnergy C f ≤ C.card ^ 3 := by
  classical
  let P : Finset (C × C) := univ
  let label (p : C × C) := f p.1 + f p.2
  let W := P.image label
  let fiber (w : V) := P.filter fun p => label p = w
  have bound (w : V) : (fiber w).card ≤ C.card := by
    suffices h : (fiber w).card ≤ (univ : Finset C).card by simpa using h
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro p hp q hq he
    have eq : f p.1 + f p.2 = f q.1 + f q.2 := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [he] at eq
    exact Prod.ext he (hi (add_left_cancel eq))
  have sumCount : ∑ w ∈ W, (fiber w).card = P.card := (card_eq_sum_card_image label P).symm
  calc
    labelEnergy C f ≤ ∑ w ∈ W, (fiber w).card * C.card :=
      sum_le_sum fun w _ => by simpa only [sq] using Nat.mul_le_mul_left (fiber w).card (bound w)
    _ = C.card ^ 3 := by
      rw [← sum_mul, sumCount]
      simp [P, pow_succ]

include hf hi in
/-- The intrinsic count is at most the cube of the section size. -/
theorem card_sextuples_le : (sextuples C).card ≤ C.card ^ 3 :=
  (card_sextuples_le_labelEnergy f hf).trans (labelEnergy_le_cube f hi)

include hf hi in
/-- The square of (1) for arbitrary signed real weights on the realized gaps and sums. -/
theorem weighted_pairs_sq_le (F G : ℝ → ℝ) :
    (∑ p : C × C, F (gap p) * G (total p)) ^ 2 ≤
      C.card * (∑ d ∈ (univ : Finset (C × C)).image gap, F d ^ 2) *
        ∑ s ∈ (univ : Finset (C × C)).image total, G s ^ 2 := by
  classical
  let P : Finset (C × C) := univ
  let D := P.image gap
  let S := P.image total
  let row (d : ℝ) := P.filter fun p => gap p = d
  let col (s : ℝ) := P.filter fun p => total p = s
  have byRow (g : C × C → ℝ) : (∑ d ∈ D, ∑ p ∈ row d, g p) = ∑ p ∈ P, g p :=
    sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem gap hp) _
  have byCol (g : C × C → ℝ) : (∑ s ∈ S, ∑ p ∈ col s, g p) = ∑ p ∈ P, g p :=
    sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem total hp) _
  -- In each gap row the neighboring column sizes count its equal-sum witnesses.
  have localCount (d : ℝ) :
      (∑ p ∈ row d, (col (total p)).card) = (sameSumAtGap C d).card := by
    simp only [row, col, P, sameSumAtGap, card_filter, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hd : gap (a, b) = d <;> simp [hd, eq_comm]
  have budget : ∑ p ∈ P, ((col (total p)).card : ℝ) * F (gap p) ^ 2 ≤
      C.card * ∑ d ∈ D, F d ^ 2 := by
    rw [← byRow, mul_sum]
    apply sum_le_sum
    intro d _
    calc
      _ = (∑ p ∈ row d, ((col (total p)).card : ℝ)) * F d ^ 2 := by
        rw [sum_mul]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact_mod_cast (localCount d).trans_le (card_sameSumAtGap_le f hf hi d)
  -- Apply Cauchy–Schwarz in each sum column, then once across all columns.
  let b (s : ℝ) := ∑ p ∈ col s, F (gap p)
  have bound : ∑ s ∈ S, b s ^ 2 ≤ C.card * ∑ d ∈ D, F d ^ 2 := by
    apply le_trans _ budget
    rw [← byCol]
    apply sum_le_sum
    intro s _
    calc
      b s ^ 2 ≤ (col s).card * ∑ p ∈ col s, F (gap p) ^ 2 := sq_sum_le_card_mul_sum_sq
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
  have regroup : (∑ p ∈ P, F (gap p) * G (total p)) = ∑ s ∈ S, b s * G s := by
    rw [← byCol]
    apply sum_congr rfl
    intro s _
    dsimp only [b]
    rw [sum_mul]
    apply sum_congr rfl
    intro p hp
    rw [(mem_filter.mp hp).2]
  calc
    _ = (∑ s ∈ S, b s * G s) ^ 2 := congrArg (· ^ 2) regroup
    _ ≤ (∑ s ∈ S, b s ^ 2) * ∑ s ∈ S, G s ^ 2 := sum_mul_sq_le_sq_mul_sq S b G
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _)

private theorem sum_reps_le (A : Finset ℝ) (key : A × A → ℝ) (T : Finset ℝ) :
    ∑ t ∈ T, reps A key t ≤ A.card ^ 2 := by
  classical
  unfold reps
  rw [sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ (univ : Finset (A × A)).card := card_filter_le ..
    _ = _ := by simp [sq]

include hf hi in
/-- The square of the ambient multiplicity estimate, with counts computed throughout A. -/
theorem sum_ambient_sqrt_sq_le (A : Finset ℝ) :
    (∑ p : C × C, Real.sqrt (reps A gap (gap p) * (reps A total (total p) : ℝ))) ^ 2 ≤
      C.card * (A.card : ℝ) ^ 4 := by
  let F (d : ℝ) := Real.sqrt (reps A gap d)
  let G (s : ℝ) := Real.sqrt (reps A total s)
  have weighted := weighted_pairs_sq_le f hf hi F G
  have budget (key : A × A → ℝ) (T : Finset ℝ) :
      (∑ t ∈ T, Real.sqrt (reps A key t) ^ 2) ≤ (A.card : ℝ) ^ 2 := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast sum_reps_le A key T
  simp_rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  calc
    _ ≤ _ := weighted
    _ ≤ (C.card : ℝ) * A.card ^ 2 * A.card ^ 2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (budget gap _) (Nat.cast_nonneg _))
        (budget total _) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

include hf hi in
/-- Every integer breakpoint of the ambient product tail has a radical-free finite certificate. -/
theorem product_tail_le (A : Finset ℝ) (m : ℕ) :
    m * (univ.filter (fun p : C × C =>
      m ≤ reps A gap (gap p) * reps A total (total p))).card ^ 2 ≤ C.card * A.card ^ 4 := by
  classical
  let P : Finset (C × C) := univ.filter fun p => m ≤ reps A gap (gap p) * reps A total (total p)
  let weight (p : C × C) := Real.sqrt (reps A gap (gap p) * (reps A total (total p) : ℝ))
  have h : Real.sqrt m * P.card ≤ ∑ p : C × C, weight p := calc
    _ = ∑ _p ∈ P, Real.sqrt m := by simp [mul_comm]
    _ ≤ ∑ p ∈ P, weight p := by
      apply sum_le_sum
      intro p hp
      apply Real.sqrt_le_sqrt
      exact_mod_cast (mem_filter.mp hp).2
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun p => Real.sqrt_nonneg _
  have hs := (pow_le_pow_left₀ (by positivity) h 2).trans (sum_ambient_sqrt_sq_le f hf hi A)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact_mod_cast hs

end Weighted

/-- Ordered ambient pairs whose signed difference falls outside the prescribed set. -/
def missedGaps (A D : Finset ℝ) : Finset (ℝ × ℝ) :=
  (A ×ˢ A).filter fun p => p.1 - p.2 ∉ D

/-- Section points whose reflection about `u / 2` belongs to the ambient set. -/
def reflectedSection (A C : Finset ℝ) (u : ℝ) : Finset ℝ :=
  C.filter fun b => u - b ∈ A

/-- The first reflection estimate in integer arithmetic, including the truncated residual. -/
theorem reflection_bound {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {A C : Finset ℝ} (hCA : C ⊆ A) (D : Finset ℝ) (u : ℝ)
    (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f) :
    (C.card * (reflectedSection A C u).card - 2 * (missedGaps A D).card) ^ 2 ≤
      C.card * D.card ^ 2 := by
  classical
  let R := reflectedSection A C u
  let P := C ×ˢ R
  let U := D.image (u + ·)
  let E := prescribedPairs C D U
  let badGap := P.filter fun p => p.1 - p.2 ∉ D
  let badSum := P.filter fun p => p.1 + p.2 ∉ U
  have points {p : ℝ × ℝ} (hp : p ∈ P) :
      p.1 ∈ C ∧ p.2 ∈ C ∧ u - p.2 ∈ A := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨ha, mem_filter.mp hb⟩
  have countGap : badGap.card ≤ (missedGaps A D).card := by
    apply card_le_card
    intro p hp
    obtain ⟨hP, hd⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨hCA (points hP).1, hCA (points hP).2.1⟩, hd⟩
  have countSum : badSum.card ≤ (missedGaps A D).card := by
    apply card_le_card_of_injOn (fun p : ℝ × ℝ => (p.1, u - p.2))
    · intro p hp
      obtain ⟨hP, hs⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hCA (points hP).1, (points hP).2.2⟩, ?_⟩
      intro hd
      apply hs
      exact mem_image.mpr ⟨p.1 - (u - p.2), hd, by ring⟩
    · intro p _ q _ he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      change u - p.2 = u - q.2 at hy
      exact Prod.ext hx (by linarith only [hy])
  have cover : P ⊆ E ∪ (badGap ∪ badSum) := by
    intro p hp
    by_cases hd : p.1 - p.2 ∈ D
    · by_cases hs : p.1 + p.2 ∈ U
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨(points hp).1, (points hp).2.1⟩, hd, hs⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, hs⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, hd⟩))
  have counted := (card_le_card cover).trans (card_union_le E (badGap ∪ badSum))
  have both := card_union_le badGap badSum
  have residual : P.card - 2 * (missedGaps A D).card ≤ E.card := by omega
  have hU : U.card ≤ D.card := card_image_le
  calc
    _ = (P.card - 2 * (missedGaps A D).card) ^ 2 := by rw [show P.card = C.card * R.card from card_product ..]
    _ ≤ E.card ^ 2 := Nat.pow_le_pow_left residual _
    _ ≤ C.card * D.card * U.card := card_prescribedPairs_sq_le C D U f hf hi
    _ ≤ C.card * D.card ^ 2 := by
      rw [sq, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hU

/-- Restricting the same labels to the intersection gives the second estimate in (4). -/
theorem intersection_bound {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {A C : Finset ℝ} (hCA : C ⊆ A) (D : Finset ℝ) (u : ℝ)
    (f : C → V) (hf : PreservesSums C f) (hi : Function.Injective f) :
    ((reflectedSection A C u).card ^ 2 - 2 * (missedGaps A D).card) ^ 2 ≤
      (reflectedSection A C u).card * D.card ^ 2 := by
  let R := reflectedSection A C u
  have hRC : R ⊆ C := filter_subset ..
  let includePoint (x : R) : C := ⟨x.1, hRC x.2⟩
  have hpres : PreservesSums R (f ∘ includePoint) :=
    fun a b c d eq => hf (includePoint a) (includePoint b) (includePoint c) (includePoint d) eq
  have hinj : Function.Injective (f ∘ includePoint) :=
    hi.comp fun _ _ eq => Subtype.ext (congrArg (fun z : C => z.1) eq)
  have hR : reflectedSection A R u = R := by
    apply filter_eq_self.mpr
    exact fun _ h => (mem_filter.mp h).2
  have bound := reflection_bound (hRC.trans hCA) D u _ hpres hinj
  simpa only [hR, sq] using bound

end

end ErdosSwarm.Erdos530WeightedPairs
