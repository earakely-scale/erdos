import ErdosSwarm.Erdos530Gap.SignedCount
import ErdosSwarm.Erdos530Gap78.GraphSize

/-!
# The signed count for a seed with repeated differences (Erdős #530, brief B3c)

Equation (11) of §4 of `experiments/erdos530/upper-deletion-constant/NOTES.md`. The accepted
`Erdos530Gap.signed_collision_le` bounds the total score of exceptional points of a **Sidon**
seed by `b(b − 1)` plus the weight of the missing differences. Here the seed `S` is only an
independent set of the refined graph `G` on `U`, so a positive difference can have several
representations `r_S(d)`. The missing weight becomes the signed quantity

`Q₀ = ∑_{d>0} W(d/(λM)) (1 − r_S(d))` (`signedMissing`),

and three error terms appear: the represented displacements (`g_* ∑_{x∈B} R_S(x)`, by (10)),
the weight of the repeated differences (`C₀ ∑ (r_S(d) − 1)₊`) and the excess collisions
(`2 ∑ r_U(d)(r_S(d) − 1)₊`, Cauchy–Schwarz with (9)). Together they are at most
`18000 m^(29/16)`: `signed_collision_le_18000`.

The first part repeats the private steps of `Erdos530Gap/SignedCount.lean` that do not use the
Sidon property; that file is left unchanged.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

/-- `Q₀ = ∑_{d>0} W(d/(λM)) (1 − r_S(d))` with `W = (1 + β)·weight` the sum of the forward
and backward weights of the uniform row: the missing weight of `Row.missing`, with every
positive difference counted with its signed multiplicity. -/
def signedMissing (M : ℕ) (lam : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ d ∈ Icc 1 M, (1 + Row.beta) * Row.weight (d / (lam * M)) *
    (1 - ((differenceStarts S d).card : ℝ))

private def displacement (p : ℕ × ℕ) : ℤ := (p.2 : ℤ) - p.1

private def missingDistances (M : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (host M).filter fun d => differenceStarts S d = ∅

private def signed (D : Finset ℕ) : Finset ℤ :=
  D.image (fun d : ℕ => (d : ℤ)) ∪ D.image (fun d : ℕ => -(d : ℤ))

private lemma mem_signed {D : Finset ℕ} {d : ℤ} : d ∈ signed D ↔ d.natAbs ∈ D := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h <;> obtain ⟨n, hn, rfl⟩ := mem_image.mp h <;> simpa
  · intro h
    cases d with
    | ofNat n => exact mem_union_left _ (mem_image.mpr ⟨n, h, rfl⟩)
    | negSucc n => exact mem_union_right _ (mem_image.mpr ⟨n + 1, h, rfl⟩)

private def signedWeight (M : ℕ) (τ : ℝ) (d : ℤ) : ℝ :=
  let w := Row.weight ((d.natAbs : ℝ) / (τ * M))
  if 0 < d then w else Row.beta * w

private lemma weight_nonneg (u : ℝ) : 0 ≤ Row.weight u := by
  unfold Row.weight Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  positivity

private lemma signedWeight_nonneg (M : ℕ) (τ : ℝ) (d : ℤ) : 0 ≤ signedWeight M τ d := by
  unfold signedWeight
  split_ifs
  · exact weight_nonneg _
  · exact mul_nonneg (by norm_num [Row.beta]) (weight_nonneg _)

private lemma weight_le {u : ℝ} (hu : 0 ≤ u) : Row.weight u ≤ 532 / 5 := by
  have tent (l : ℝ) (hl : 0 < l) : max (1 - u / l) 0 ≤ 1 :=
    max_le (sub_le_self _ (div_nonneg hu hl.le)) zero_le_one
  unfold Row.weight Row.windows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith only [tent 50 (by norm_num), tent 20 (by norm_num), tent (925 / 100) (by norm_num),
    tent (54 / 10) (by norm_num), tent (225 / 100) (by norm_num)]

private lemma envelope_le {w : ℝ} (hw : 0 ≤ w) (j : ℕ) :
    Row.envelope w ≤ (j : ℝ) + w / (j + 1) := by
  apply ciInf_le
  exact ⟨0, by rintro _ ⟨i, rfl⟩; positivity⟩

private lemma envelope_signedWeight_le_peak {M : ℕ} {τ : ℝ} (hτ : 0 < τ) (d : ℤ) :
    Row.envelope (signedWeight M τ d) ≤ Row.peak := by
  have hw := weight_le (u := (d.natAbs : ℝ) / (τ * M)) (by positivity)
  have hle : signedWeight M τ d ≤ 532 / 5 := by
    unfold signedWeight
    split_ifs
    · exact hw
    · exact (mul_le_of_le_one_left (weight_nonneg _) (by norm_num [Row.beta])).trans hw
  have h := envelope_le (signedWeight_nonneg M τ d) 9
  norm_num [Row.peak] at h ⊢
  linarith

private lemma localKernel_eq {M x a : ℕ} (hM : 0 < M) (τ : ℝ) (hne : x ≠ a) :
    Row.localKernel τ (Row.position M x) (Row.position M a) =
      Row.envelope (signedWeight M τ (displacement (x, a))) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have mono {i j : ℕ} (hij : i < j) : Row.position M i < Row.position M j := by
    unfold Row.position
    exact div_lt_div_of_pos_right (sub_lt_sub_right (by exact_mod_cast hij) _) hm
  have scale {i j : ℕ} (hij : i ≤ j) :
      (Row.position M j - Row.position M i) / τ = ((j - i : ℕ) : ℝ) / (τ * M) := by
    rw [Nat.cast_sub hij]
    unfold Row.position
    ring
  rcases lt_or_gt_of_ne hne with h | h
  · have hd : 0 < (a : ℤ) - x := by omega
    dsimp only [Row.localKernel, signedWeight, displacement]
    simp only [if_pos (mono h), Row.forward,
      if_pos hd, Int.natAbs_natCast_sub_natCast_of_ge h.le, scale h.le]
  · have hd : ¬ 0 < (a : ℤ) - x := by omega
    dsimp only [Row.localKernel, signedWeight, displacement]
    simp only [if_neg (not_lt.mpr (mono h).le), if_pos (mono h), Row.backward, if_neg hd,
      Int.natAbs_natCast_sub_natCast_of_le h.le, scale h.le]

private lemma sum_signed (M : ℕ) (S : Finset ℕ) (w : ℤ → ℝ) :
    ∑ d ∈ signed (missingDistances M S), w d =
      ∑ d ∈ missingDistances M S, (w d + w (-(d : ℤ))) := by
  let D := missingDistances M S
  have pos {d : ℕ} (hd : d ∈ D) : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
  have hdis : Disjoint (D.image (fun d : ℕ => (d : ℤ))) (D.image (fun d : ℕ => -(d : ℤ))) := by
    apply disjoint_left.mpr
    rintro _ hx hy
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    obtain ⟨e, _, he⟩ := mem_image.mp hy
    have := pos hd
    omega
  rw [signed, sum_union hdis, sum_image (by intro a _ b _ h; simpa using h),
    sum_image (by intro a _ b _ h; simpa using h), ← sum_add_distrib]

private lemma cast_card_offDiag {α : Type*} (A : Finset α) :
    (A.offDiag.card : ℝ) = (A.card : ℝ) * (A.card - 1) := by
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-- At a nonempty fibre of size `j + 1`, use the term indexed by `j` in the envelope. -/
private lemma envelope_sum_le {α : Type*} (A : Finset α) {w : ℝ} (hw : 0 ≤ w) :
    ∑ _i ∈ A, Row.envelope w ≤ (A.offDiag.card : ℝ) + w := by
  rw [sum_const, nsmul_eq_mul, cast_card_offDiag]
  cases h : A.card with
  | zero => simpa using hw
  | succ j =>
    push_cast
    have hj : 0 < (j : ℝ) + 1 := by positivity
    calc
      _ ≤ ((j : ℝ) + 1) * (j + w / (j + 1)) :=
        mul_le_mul_of_nonneg_left (envelope_le hw j) hj.le
      _ = _ := by field_simp; ring

/-- Outside the signed missing differences, the first coordinate of a seed triple can
be prescribed. Projecting the triples onto that coordinate bounds the number of choices. -/
private lemma represented_card_le {M x : ℕ} {S : Finset ℕ} (hS : S ⊆ host M)
    (hx : x ∈ host M) (hxS : x ∉ S) :
    (S.filter fun a => displacement (x, a) ∉ signed (missingDistances M S)).card ≤
      tripleCount S x := by
  let triples := (S ×ˢ S ×ˢ S).filter fun t => t.1 + t.2.1 = x + t.2.2
  apply le_trans (b := (triples.image Prod.fst).card) _ card_image_le
  apply card_le_card
  intro a ha
  obtain ⟨ha, hn⟩ := mem_filter.mp ha
  let d := (displacement (x, a)).natAbs
  have hdir : a = x + d ∨ x = a + d := by
    rcases le_total x a with h | h
    · left
      simp only [d, displacement, Int.natAbs_natCast_sub_natCast_of_ge h]
      omega
    · right
      simp only [d, displacement, Int.natAbs_natCast_sub_natCast_of_le h]
      omega
  have hne : a ≠ x := ne_of_mem_of_not_mem ha hxS
  have hd : d ∈ host M := by
    have h₁ := mem_Icc.mp hx
    have h₂ := mem_Icc.mp (hS ha)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hex : (differenceStarts S d).Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro he
    exact hn (mem_signed.mpr (mem_filter.mpr ⟨hd, he⟩))
  obtain ⟨b, hb⟩ := hex
  obtain ⟨hb, hb'⟩ := mem_filter.mp hb
  have mk {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (he : a + u = x + v) :
      a ∈ triples.image Prod.fst :=
    mem_image.mpr ⟨(a, u, v), mem_filter.mpr
      ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hu, hv⟩⟩, he⟩, rfl⟩
  rcases hdir with h | h
  · exact mk hb hb' (by omega)
  · exact mk hb' hb (by omega)

private def fibre (B S : Finset ℕ) (d : ℤ) : Finset (ℕ × ℕ) :=
  (B ×ˢ S).filter fun p => displacement p = d

private lemma mem_fibre {B S : Finset ℕ} {d : ℤ} {x a : ℕ} :
    (x, a) ∈ fibre B S d ↔ x ∈ B ∧ a ∈ S ∧ (a : ℤ) - x = d := by
  constructor
  · intro h
    obtain ⟨hp, he⟩ := mem_filter.mp h
    exact ⟨(mem_product.mp hp).1, (mem_product.mp hp).2, he⟩
  · rintro ⟨hx, ha, he⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, ha⟩, he⟩

/-! ## The collision count without the Sidon property -/

/-- The ordered pairs of `B` at distance `d`: at most two per start of `d` in `U ⊇ B`. -/
private lemma card_offDiag_gap_le {B U : Finset ℕ} (hBU : B ⊆ U) (d : ℕ) :
    (B.offDiag.filter fun e => gap e = d).card ≤ 2 * (differenceStarts U d).card := by
  classical
  rw [show 2 * (differenceStarts U d).card =
    (differenceStarts U d ×ˢ (univ : Finset Bool)).card by simp [mul_comm]]
  apply card_le_card_of_injOn (fun e => (min e.1 e.2, decide (e.1 < e.2)))
  · intro e he
    rw [mem_coe, mem_filter, mem_offDiag] at he
    obtain ⟨x, y⟩ := e
    simp only [gap] at he
    obtain ⟨⟨h1, h2, hne⟩, hg⟩ := he
    rw [mem_coe, mem_product]
    refine ⟨?_, mem_univ _⟩
    rw [differenceStarts, mem_filter]
    dsimp only
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le, show x + d = y by omega]; exact ⟨hBU h1, hBU h2⟩
    · rw [min_eq_right h.le, show y + d = x by omega]; exact ⟨hBU h2, hBU h1⟩
  · intro e he f hf hef
    rw [mem_coe, mem_filter, mem_offDiag] at he hf
    obtain ⟨x, y⟩ := e
    obtain ⟨x', y'⟩ := f
    simp only [gap] at he hf
    simp only [Prod.mk.injEq, decide_eq_decide] at hef
    have h1 := he.2
    have h2 := hf.2
    have h3 := he.1.2.2
    have h4 := hf.1.2.2
    rw [Prod.mk.injEq]
    constructor <;> omega

/-- Two distinct incidences at a common signed shift project to an ordered pair `x ≠ y` of
`B` and a pair of the seed with the same difference. Without the Sidon property the seed
pair is not unique: there are `r_S(|x − y|)` of them. The excess over `b(b − 1)` is at most
`2 ∑_{d>0} r_U(d) (r_S(d) − 1)₊`. -/
private lemma sum_collisions_le (D : Finset ℤ) {M : ℕ} {U S B : Finset ℕ} (hU : U ⊆ host M)
    (hBU : B ⊆ U) :
    ∑ d ∈ D, (fibre B S d).offDiag.card ≤ B.offDiag.card +
      2 * ∑ d ∈ Icc 1 M, (differenceStarts U d).card * ((differenceStarts S d).card - 1) := by
  classical
  have facts {d : ℤ} {x a y b : ℕ}
      (h : (⟨d, (x, a), (y, b)⟩ : Σ _ : ℤ, (ℕ × ℕ) × (ℕ × ℕ)) ∈
        D.sigma fun z => (fibre B S z).offDiag) :
      (x ∈ B ∧ a ∈ S ∧ (a : ℤ) - x = d) ∧ (y ∈ B ∧ b ∈ S ∧ (b : ℤ) - y = d) ∧ x ≠ y := by
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp (mem_sigma.mp h).2
    obtain ⟨hx, ha, hax⟩ := mem_fibre.mp hp
    obtain ⟨hy, hb, hby⟩ := mem_fibre.mp hq
    refine ⟨⟨hx, ha, hax⟩, ⟨hy, hb, hby⟩, fun he => hne (Prod.ext he ?_)⟩
    change a = b
    omega
  have h1 : ∑ d ∈ D, (fibre B S d).offDiag.card ≤
      ((B.offDiag ×ˢ (S ×ˢ S)).filter fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        t.2.1 + t.1.2 = t.1.1 + t.2.2).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p => ((p.2.1.1, p.2.2.1), (p.2.1.2, p.2.2.2)))
    · rintro ⟨d, ⟨x, a⟩, y, b⟩ hp
      obtain ⟨hx, hy, hne⟩ := facts hp
      simp only [coe_filter, mem_product, mem_offDiag, Set.mem_ofPred_eq]
      exact ⟨⟨⟨hx.1, hy.1, hne⟩, hx.2.1, hy.2.1⟩, by have := hx.2.2; have := hy.2.2; omega⟩
    · rintro ⟨d, ⟨x, a⟩, y, b⟩ hp ⟨e, ⟨x', a'⟩, y', b'⟩ hq he
      simp only [Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
      obtain ⟨⟨_, _, hax⟩, _, _⟩ := facts hp
      obtain ⟨⟨_, _, hax'⟩, _, _⟩ := facts hq
      obtain rfl : d = e := hax.symm.trans hax'
      rfl
  have h2 : ((B.offDiag ×ˢ (S ×ˢ S)).filter fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
        t.2.1 + t.1.2 = t.1.1 + t.2.2).card =
      ∑ p ∈ B.offDiag, ((S ×ˢ S).filter fun q => q.1 + p.2 = p.1 + q.2).card := by
    simp only [card_filter, sum_product]
  have h3 : ∀ p ∈ B.offDiag, ((S ×ˢ S).filter fun q => q.1 + p.2 = p.1 + q.2).card ≤
      1 + ((differenceStarts S (gap p)).card - 1) := by
    rintro ⟨x, y⟩ hp
    have hxy : x ≠ y := (mem_offDiag.mp hp).2.2
    have := card_shift_pairs_le S hxy
    change ((S ×ˢ S).filter fun q => q.1 + y = x + q.2).card ≤
      1 + ((differenceStarts S (gap (x, y))).card - 1)
    omega
  have himg : B.offDiag.image gap ⊆ Icc 1 M := by
    intro d hd
    obtain ⟨⟨x, y⟩, he, rfl⟩ := mem_image.mp hd
    obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp he
    have h₁ := mem_Icc.mp (hU (hBU hx))
    have h₂ := mem_Icc.mp (hU (hBU hy))
    simp only [mem_Icc, gap]
    omega
  have h4 : ∑ p ∈ B.offDiag, ((differenceStarts S (gap p)).card - 1) ≤
      2 * ∑ d ∈ Icc 1 M, (differenceStarts U d).card * ((differenceStarts S d).card - 1) := by
    rw [sum_comp (fun d => (differenceStarts S d).card - 1) gap]
    simp_rw [smul_eq_mul]
    rw [mul_sum]
    calc _ ≤ ∑ d ∈ B.offDiag.image gap,
          2 * ((differenceStarts U d).card * ((differenceStarts S d).card - 1)) := by
          apply sum_le_sum
          intro d _
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (card_offDiag_gap_le hBU d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.zero_le _
  calc _ ≤ ∑ p ∈ B.offDiag, (1 + ((differenceStarts S (gap p)).card - 1)) :=
        (h1.trans h2.le).trans (sum_le_sum h3)
    _ = B.offDiag.card + ∑ p ∈ B.offDiag, ((differenceStarts S (gap p)).card - 1) := by
        rw [sum_add_distrib, card_eq_sum_ones]
    _ ≤ _ := Nat.add_le_add_left h4 _

/-- **(11), combinatorial part.** For any seed `S ⊆ U ⊆ [1, M]`, any `B ⊆ U ∖ S` and
nonnegative weights `w` on the signed displacements with `envelope (w d) ≤ peak`: the total
score of `B` is at most `b(b − 1)`, plus the weight of the missing differences, plus `peak`
times the triple counts `∑_{x∈B} R_S(x)`, plus the excess collisions. -/
theorem weighted_signed_collision_le {M : ℕ} {peak : ℝ} {U S B : Finset ℕ}
    (w : ℤ → ℝ) (hw : ∀ d, 0 ≤ w d) (hg : ∀ d, Row.envelope (w d) ≤ peak) (hp : 0 ≤ peak)
    (hU : U ⊆ host M) (hSU : S ⊆ U) (hB : B ⊆ U \ S) :
    ∑ x ∈ B, ∑ a ∈ S, Row.envelope (w ((a : ℤ) - x)) ≤
      (B.card : ℝ) * (B.card - 1) +
        ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), (w d + w (-(d : ℤ))) +
        peak * ((∑ x ∈ B, tripleCount S x : ℕ) : ℝ) +
        2 * ((∑ d ∈ Icc 1 M,
          (differenceStarts U d).card * ((differenceStarts S d).card - 1) : ℕ) : ℝ) := by
  classical
  have hS : S ⊆ host M := hSU.trans hU
  have hBU : B ⊆ U := hB.trans sdiff_subset
  let D := signed (missingDistances M S)
  let g (d : ℤ) := Row.envelope (w d)
  have step1 : ∀ x ∈ B, ∑ a ∈ S, g (displacement (x, a)) ≤
      peak * (tripleCount S x : ℝ) +
        ∑ a ∈ S with displacement (x, a) ∈ D, g (displacement (x, a)) := by
    intro x hx
    obtain ⟨hxU, hxS⟩ := mem_sdiff.mp (hB hx)
    have hrep : ∑ a ∈ S with displacement (x, a) ∉ D, g (displacement (x, a)) ≤
        peak * (tripleCount S x : ℝ) := calc
      _ ≤ ∑ _a ∈ S.filter (fun a => displacement (x, a) ∉ D), peak :=
        sum_le_sum fun a _ => hg (displacement (x, a))
      _ = ((S.filter fun a => displacement (x, a) ∉ D).card : ℝ) * peak := by simp
      _ ≤ (tripleCount S x : ℝ) * peak :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast represented_card_le hS (hU hxU) hxS) hp
      _ = _ := mul_comm _ _
    rw [← sum_filter_add_sum_filter_not S (fun a => displacement (x, a) ∈ D)
      (fun a => g (displacement (x, a)))]
    linarith only [hrep]
  have hcoll : ((∑ d ∈ D, (fibre B S d).offDiag.card : ℕ) : ℝ) ≤ (B.card : ℝ) * (B.card - 1) +
      2 * ((∑ d ∈ Icc 1 M,
        (differenceStarts U d).card * ((differenceStarts S d).card - 1) : ℕ) : ℝ) := by
    rw [← cast_card_offDiag]
    exact_mod_cast sum_collisions_le D hU hBU
  calc ∑ x ∈ B, ∑ a ∈ S, Row.envelope (w ((a : ℤ) - x))
      ≤ ∑ x ∈ B, (peak * (tripleCount S x : ℝ) +
          ∑ a ∈ S with displacement (x, a) ∈ D, g (displacement (x, a))) := sum_le_sum step1
    _ = peak * ((∑ x ∈ B, tripleCount S x : ℕ) : ℝ) +
          ∑ p ∈ B ×ˢ S with displacement p ∈ D, g (displacement p) := by
        rw [sum_add_distrib, ← mul_sum, Nat.cast_sum]
        congr 1
        simp only [sum_filter, sum_product]
    _ = peak * ((∑ x ∈ B, tripleCount S x : ℕ) : ℝ) + ∑ d ∈ D, ∑ _p ∈ fibre B S d, g d := by
        rw [← sum_fiberwise_eq_sum_filter' (B ×ˢ S) D displacement g]
        rfl
    _ ≤ peak * ((∑ x ∈ B, tripleCount S x : ℕ) : ℝ) +
          ∑ d ∈ D, (((fibre B S d).offDiag.card : ℝ) + w d) :=
        add_le_add le_rfl (sum_le_sum fun d _ => envelope_sum_le _ (hw d))
    _ = peak * ((∑ x ∈ B, tripleCount S x : ℕ) : ℝ) +
          (((∑ d ∈ D, (fibre B S d).offDiag.card : ℕ) : ℝ) +
            ∑ d ∈ missingDistances M S, (w d + w (-(d : ℤ)))) := by
        congr 1
        rw [sum_add_distrib, Nat.cast_sum, ← sum_signed]
    _ ≤ _ := by
        have : ∑ d ∈ missingDistances M S, (w d + w (-(d : ℤ))) =
            ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), (w d + w (-(d : ℤ))) :=
          rfl
        linarith only [hcoll, this]

/-! ## (11) at `m = √M ≥ 2^256` -/

/-- **(11).** For an independent seed `S ⊆ U` of a refined graph (hypotheses `hedges`,
`hquads` of `graph_size_96`) and every `B ⊆ U ∖ S`:
`∑_{x∈B} F_x ≤ b(b − 1) + Q₀ + 18000 m^(29/16)`, where `F_x = Row.score M λ S x` is the
score of the uniform row and `Q₀ = signedMissing M λ S`. -/
theorem signed_collision_le_18000 {M : ℕ} {U S B : Finset ℕ} {G : SimpleGraph ℕ} {lam : ℝ}
    (hm : (2 : ℝ) ^ 256 ≤ Real.sqrt M) (hU : U ⊆ host M)
    (hn : (U.card : ℝ) ≤ 2 * Real.sqrt M)
    (hedges : ((Erdos530Gap103.adjacentPairs G U).card : ℝ) ≤
      2 * Real.sqrt M * level532 (Real.sqrt M))
    (hquads : 4 * ((Erdos530Gap103.edgeFreeQuadruples G U).card : ℝ) ≤
      2 * Real.sqrt M * ((level532 (Real.sqrt M) : ℝ) ^ 3 + 8 * level532 (Real.sqrt M) ^ 2))
    (hlam : 0 < lam) (hSU : S ⊆ U) (hind : G.IsIndepSet (S : Set ℕ)) (hB : B ⊆ U \ S) :
    ∑ x ∈ B, Row.score M lam S x ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + signedMissing M lam S +
        18000 * Real.sqrt M ^ (29 / 16 : ℝ) := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · norm_num at hm
    · exact h
  have score_eq (x : ℕ) (hx : x ∈ B) :
      Row.score M lam S x = ∑ a ∈ S, Row.envelope (signedWeight M lam ((a : ℤ) - x)) := by
    have hxS := (mem_sdiff.mp (hB hx)).2
    exact sum_congr rfl fun a ha => localKernel_eq hM lam (ne_of_mem_of_not_mem ha hxS).symm
  have miss_eq (d : ℕ) (hd : d ∈ Icc 1 M) :
      signedWeight M lam d + signedWeight M lam (-(d : ℤ)) =
        (1 + Row.beta) * Row.weight (d / (lam * M)) := by
    have hp : (0 : ℤ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    simp only [signedWeight, if_pos hp, if_neg (not_lt.mpr (neg_nonpos.mpr hp.le)),
      Int.natAbs_neg, Int.natAbs_natCast, add_mul, one_mul]
  have h := weighted_signed_collision_le (signedWeight M lam) (signedWeight_nonneg M lam)
    (envelope_signedWeight_le_peak hlam) (by norm_num [Row.peak]) hU hSU hB
  rw [← sum_congr rfl score_eq] at h
  -- the missing weight against `Q₀`
  have hmiss : ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅),
        (signedWeight M lam d + signedWeight M lam (-(d : ℤ))) ≤
      signedMissing M lam S + (1 + Row.beta) * (532 / 5) *
        ((∑ d ∈ Icc 1 M, ((differenceStarts S d).card - 1) : ℕ) : ℝ) := by
    rw [sum_filter, signedMissing, Nat.cast_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [miss_eq d hd]
    have hW0 : 0 ≤ (1 + Row.beta) * Row.weight (d / (lam * M)) :=
      mul_nonneg (by norm_num [Row.beta]) (weight_nonneg _)
    have hW1 : (1 + Row.beta) * Row.weight (d / (lam * M)) ≤ (1 + Row.beta) * (532 / 5) :=
      mul_le_mul_of_nonneg_left (weight_le (by positivity)) (by norm_num [Row.beta])
    split_ifs with he
    · simp [he]
    · have hr : 1 ≤ (differenceStarts S d).card :=
        card_pos.mpr (nonempty_iff_ne_empty.mpr he)
      rw [Nat.cast_sub hr, Nat.cast_one]
      have hr' : (1 : ℝ) ≤ ((differenceStarts S d).card : ℝ) := by exact_mod_cast hr
      nlinarith
  -- the three counts, in `ℕ`
  have hT1 : ∑ d ∈ Icc 1 M, ((differenceStarts S d).card - 1) ≤
      2 * (S.card + 3 * (additiveQuadruples S).card) :=
    (sum_le_sum fun d _ => Nat.le_self_pow two_ne_zero _).trans
      (sum_sub_one_sq_differenceStarts_le S M)
  have hT2 : (∑ d ∈ Icc 1 M,
        (differenceStarts U d).card * ((differenceStarts S d).card - 1)) ^ 2 ≤
      (∑ d ∈ Icc 1 M, (differenceStarts U d).card ^ 2) *
        (2 * (S.card + 3 * (additiveQuadruples S).card)) :=
    (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (Nat.mul_le_mul_left _ (sum_sub_one_sq_differenceStarts_le S M))
  have hT3 : ∑ x ∈ B, tripleCount S x ≤ ∑ x ∈ U \ S, tripleReps S x :=
    sum_le_sum_of_subset hB
  have h246 := sum_sq_differenceStarts_le_246 hm hn hedges hquads M
  have h568 := sum_tripleReps_le_568 hm hU hn hedges hquads hSU hind
  have heS := card_le_card (additiveQuadruples_subset_edgeFree G hSU hind)
  have hSc := card_le_card hSU
  generalize ∑ x ∈ B, Row.score M lam S x = lhs at h ⊢
  generalize signedMissing M lam S = Q0 at hmiss ⊢
  generalize ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅),
    (signedWeight M lam d + signedWeight M lam (-(d : ℤ))) = miss at h hmiss
  generalize ∑ x ∈ B, tripleCount S x = T3 at h hT3
  generalize ∑ x ∈ U \ S, tripleReps S x = R3 at hT3 h568
  generalize ∑ d ∈ Icc 1 M,
    (differenceStarts U d).card * ((differenceStarts S d).card - 1) = T2 at h hT2
  generalize ∑ d ∈ Icc 1 M, ((differenceStarts S d).card - 1) = T1 at hmiss hT1
  generalize ∑ d ∈ Icc 1 M, (differenceStarts U d).card ^ 2 = V at hT2 h246
  generalize (additiveQuadruples S).card = eN at heS hT1 hT2
  generalize (Erdos530Gap103.edgeFreeQuadruples G U).card = qN at heS hquads
  generalize S.card = sN at hT1 hT2 hSc
  generalize U.card = uN at hSc hn
  generalize (B.card : ℝ) = b at h ⊢
  have hT1r : (T1 : ℝ) ≤ 2 * (sN + 3 * eN) := by exact_mod_cast hT1
  have hT2r : (T2 : ℝ) ^ 2 ≤ V * (2 * (sN + 3 * eN)) := by exact_mod_cast hT2
  have hT3r : (T3 : ℝ) ≤ R3 := by exact_mod_cast hT3
  have heSr : (eN : ℝ) ≤ qN := by exact_mod_cast heS
  have hSr : (sN : ℝ) ≤ uN := by exact_mod_cast hSc
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  have hT20 : (0 : ℝ) ≤ T2 := Nat.cast_nonneg _
  have hT10 : (0 : ℝ) ≤ T1 := Nat.cast_nonneg _
  have hT30 : (0 : ℝ) ≤ T3 := Nat.cast_nonneg _
  clear hT1 hT2 hT3 heS hSc score_eq miss_eq
  -- pass to `t = m^(1/32)`
  obtain ⟨ht, h32, h69, -, h58, hL⟩ := root_facts hm
  set t := Real.sqrt M ^ (1 / 32 : ℝ)
  set L : ℝ := (level532 (Real.sqrt M) : ℝ)
  rw [h58] at h568 ⊢
  rw [h69] at h246
  rw [h32] at hn hquads
  have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht
  have ht1 : (1 : ℝ) ≤ t := le_trans (by norm_num) ht
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have ht5 : (2 : ℝ) ^ 5 ≤ t ^ 5 := by
    have : ((2 : ℝ) ^ 8) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht 5
    linarith [show ((2 : ℝ) ^ 8) ^ 5 ≥ 2 ^ 5 by norm_num]
  have ht11 : (11300 : ℝ) ≤ t ^ 11 := by
    have : ((2 : ℝ) ^ 8) ^ 11 ≤ t ^ 11 := pow_le_pow_left₀ (by norm_num) ht 11
    linarith [show ((2 : ℝ) ^ 8) ^ 11 ≥ 11300 by norm_num]
  have hq : (qN : ℝ) ≤ 5 * t ^ 47 := by
    have hL3 : L ^ 3 ≤ (2 * t ^ 5) ^ 3 := pow_le_pow_left₀ hL0 hL 3
    have hL2 : L ^ 2 ≤ (2 * t ^ 5) ^ 2 := pow_le_pow_left₀ hL0 hL 2
    have e1 : (2 * t ^ 5) ^ 3 = 8 * t ^ 15 := by ring
    have e2 : (2 * t ^ 5) ^ 2 = 4 * t ^ 10 := by ring
    rw [e1] at hL3
    rw [e2] at hL2
    have h2 : 32 * t ^ 10 ≤ t ^ 15 := by
      have : t ^ 10 * 2 ^ 5 ≤ t ^ 10 * t ^ 5 := mul_le_mul_of_nonneg_left ht5 (by positivity)
      have e : t ^ 15 = t ^ 10 * t ^ 5 := by ring
      linarith
    have h1 : L ^ 3 + 8 * L ^ 2 ≤ 9 * t ^ 15 := by linarith
    have h3 : 2 * t ^ 32 * (L ^ 3 + 8 * L ^ 2) ≤ 2 * t ^ 32 * (9 * t ^ 15) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e3 : 2 * t ^ 32 * (9 * t ^ 15) = 18 * t ^ 47 := by ring
    linarith
  have h3247 : t ^ 32 ≤ t ^ 47 := pow_le_pow_right₀ ht1 (by norm_num)
  -- `K = |S| + 3 e(S) ≤ 50 t^47`
  have hK : (sN : ℝ) + 3 * eN ≤ 50 * t ^ 47 := by linarith
  have hK0 : (0 : ℝ) ≤ sN + 3 * eN := by positivity
  have h1 : (T1 : ℝ) ≤ 100 * t ^ 47 := by linarith
  have h2 : (T2 : ℝ) ≤ 157 * t ^ 58 := by
    apply le_of_sq_le_116 (by norm_num)
    calc (T2 : ℝ) ^ 2 ≤ V * (2 * (sN + 3 * eN)) := hT2r
      _ ≤ (246 * t ^ 69) * (2 * (50 * t ^ 47)) :=
        mul_le_mul h246 (by linarith) (by positivity) (by positivity)
      _ = 24600 * t ^ 116 := by ring
      _ ≤ 157 ^ 2 * t ^ 116 := by
        have : (0 : ℝ) ≤ t ^ 116 := by positivity
        nlinarith
  have h3 : (T3 : ℝ) ≤ 568 * t ^ 58 := hT3r.trans h568
  have h4 : 11300 * t ^ 47 ≤ t ^ 58 := by
    have : t ^ 47 * 11300 ≤ t ^ 47 * t ^ 11 := mul_le_mul_of_nonneg_left ht11 (by positivity)
    have e : t ^ 58 = t ^ 47 * t ^ 11 := by ring
    linarith
  have hC : (1 + Row.beta) * (532 / 5) * (T1 : ℝ) ≤ t ^ 58 := by
    have : (1 + Row.beta) * (532 / 5) * (T1 : ℝ) ≤ (1 + Row.beta) * (532 / 5) * (100 * t ^ 47) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num [Row.beta])
    have e : (1 + Row.beta) * (532 / 5) * (100 * t ^ 47) = (282492 / 25) * t ^ 47 := by
      norm_num [Row.beta]; ring
    have : (0 : ℝ) ≤ t ^ 47 := by positivity
    linarith
  have hP : Row.peak * (T3 : ℝ) ≤ (491 / 25) * (568 * t ^ 58) := by
    have : Row.peak = 491 / 25 := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 (by norm_num)
  have h58pos : (0 : ℝ) ≤ t ^ 58 := by positivity
  linarith
