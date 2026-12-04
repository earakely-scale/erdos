import ErdosSwarm.Erdos530Gap.Row
import Mathlib.Data.Int.NatAbs

/-!
# The signed collision count for Erdős #530

Section 1 of `experiments/erdos530/upper-large-deficit/NOTES.md` refines the
exceptional-set argument of Phal and Gemini (`erdos_530.tex`, Lemma 4.3).
A represented displacement from an exceptional point gives a triple in the seed.
For missing displacements we count collisions across both signs together.
-/

namespace ErdosSwarm.Erdos530Gap

open Finset

noncomputable section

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

/-- Project two distinct incidences at a common shift to their exceptional points.
Their difference determines the ordered pair of seed points by the Sidon property,
and then either incidence determines the shift, including its sign. -/
private lemma sum_collisions_le (D : Finset ℤ) (B S : Finset ℕ) (hsid : IsSidon (S : Set ℕ)) :
    ∑ d ∈ D, (fibre B S d).offDiag.card ≤ B.offDiag.card := by
  rw [← card_sigma]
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
  apply card_le_card_of_injOn (fun p => (p.2.1.1, p.2.2.1))
  · rintro ⟨d, ⟨x, a⟩, y, b⟩ hp
    obtain ⟨hx, hy, hne⟩ := facts hp
    exact mem_offDiag.mpr ⟨hx.1, hy.1, hne⟩
  · rintro ⟨d, ⟨x, a⟩, y, b⟩ hp ⟨e, ⟨x', a'⟩, y', b'⟩ hq he
    obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := Prod.mk.inj he
    obtain ⟨⟨_, ha, hax⟩, ⟨_, hb, hby⟩, hxy⟩ := facts hp
    obtain ⟨⟨_, ha', hax'⟩, ⟨_, hb', hby'⟩, _⟩ := facts hq
    rcases hsid a ha a' ha' b' hb' b hb (by omega) with ⟨rfl, rfl⟩ | ⟨hab, _⟩
    · obtain rfl : d = e := by omega
      rfl
    · exact (hxy (by omega)).elim

private lemma score_sub_le {M x : ℕ} {τ peak : ℝ} {S : Finset ℕ}
    (w : ℤ → ℝ) (hg : ∀ d, Row.envelope (w d) ≤ peak) (hp : 0 ≤ peak)
    (hS : S ⊆ host M) (hx : x ∈ exceptional M τ S) :
    (∑ a ∈ S, Row.envelope (w (displacement (x, a)))) - peak * (τ * Real.sqrt M / 10000) ≤
      ∑ a ∈ S with displacement (x, a) ∈ signed (missingDistances M S),
        Row.envelope (w (displacement (x, a))) := by
  obtain ⟨hx, htriple⟩ := mem_filter.mp hx
  obtain ⟨hx, hxS⟩ := mem_sdiff.mp hx
  let D := signed (missingDistances M S)
  let g (a : ℕ) := Row.envelope (w (displacement (x, a)))
  have hrep : ∑ a ∈ S with displacement (x, a) ∉ D, g a ≤
      peak * (τ * Real.sqrt M / 10000) := calc
    _ ≤ ∑ _a ∈ S.filter (fun a => displacement (x, a) ∉ D), peak :=
      sum_le_sum fun a _ => hg (displacement (x, a))
    _ = ((S.filter fun a => displacement (x, a) ∉ D).card : ℝ) * peak := by simp
    _ ≤ (tripleCount S x : ℝ) * peak :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast represented_card_le hS hx hxS) hp
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left htriple.le hp
  change (∑ a ∈ S, g a) - _ ≤ ∑ a ∈ S with displacement (x, a) ∈ D, g a
  rw [← sum_filter_add_sum_filter_not S (fun a => displacement (x, a) ∈ D) g]
  linarith only [hrep]

/-- The signed-shift count with arbitrary nonnegative weights. Both orientations of
each missing positive distance contribute, while the ordered-pair budget is shared. -/
theorem weighted_signed_collision_le {M : ℕ} {τ peak : ℝ} {S B : Finset ℕ}
    (w : ℤ → ℝ) (hw : ∀ d, 0 ≤ w d) (hg : ∀ d, Row.envelope (w d) ≤ peak) (hp : 0 ≤ peak)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M τ S) :
    ∑ x ∈ B, ((∑ a ∈ S, Row.envelope (w ((a : ℤ) - x))) - peak * (τ * Real.sqrt M / 10000)) ≤
      (B.card : ℝ) * (B.card - 1) +
        ∑ d ∈ (host M).filter (fun d => differenceStarts S d = ∅), (w d + w (-(d : ℤ))) := by
  let D := signed (missingDistances M S)
  let g (d : ℤ) := Row.envelope (w d)
  calc
    _ ≤ ∑ x ∈ B, ∑ a ∈ S with displacement (x, a) ∈ D, g (displacement (x, a)) :=
      sum_le_sum fun x hx => score_sub_le w hg hp hS (hB hx)
    _ = ∑ p ∈ B ×ˢ S with displacement p ∈ D, g (displacement p) := by
      simp only [sum_filter, sum_product]
    _ = ∑ d ∈ D, ∑ _p ∈ fibre B S d, g d :=
      (sum_fiberwise_eq_sum_filter' (B ×ˢ S) D displacement g).symm
    _ ≤ ∑ d ∈ D, (((fibre B S d).offDiag.card : ℝ) + w d) :=
      sum_le_sum fun d _ => envelope_sum_le _ (hw d)
    _ = ((∑ d ∈ D, (fibre B S d).offDiag.card : ℕ) : ℝ) +
        ∑ d ∈ missingDistances M S, (w d + w (-(d : ℤ))) := by
      rw [sum_add_distrib, Nat.cast_sum, ← sum_signed]
    _ ≤ (B.offDiag.card : ℝ) + _ := add_le_add_left (by exact_mod_cast sum_collisions_le D B S hsid) _
    _ = _ := by rw [cast_card_offDiag]; rfl

-- The statement keeps the plan's upper cutoff on τ. The count itself uses positivity.
set_option linter.unusedVariables false in
/-- The total score of exceptional points, after the triple-count allowance, is bounded
by the ordered pairs of distinct points of `B` and the weight of the missing differences. -/
theorem signed_collision_le {M : ℕ} {τ : ℝ} {S B : Finset ℕ}
    (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M τ S) :
    ∑ x ∈ B, (Row.score M τ S x - Row.peak * (τ * Real.sqrt M / 10000)) ≤
      (B.card : ℝ) * ((B.card : ℝ) - 1) + Row.missing M τ S := by
  have score_eq (x : ℕ) (hx : x ∈ B) :
      Row.score M τ S x = ∑ a ∈ S, Row.envelope (signedWeight M τ ((a : ℤ) - x)) := by
    obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (mem_filter.mp (hB hx)).1
    have hM : 0 < M := by have := mem_Icc.mp hxH; omega
    exact sum_congr rfl fun a ha => localKernel_eq hM τ (ne_of_mem_of_not_mem ha hxS).symm
  have miss_eq (d : ℕ) (hd : d ∈ (host M).filter (fun d => differenceStarts S d = ∅)) :
      signedWeight M τ d + signedWeight M τ (-(d : ℤ)) =
        (1 + Row.beta) * Row.weight (d / (τ * M)) := by
    have hp : (0 : ℤ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
    simp only [signedWeight, if_pos hp, if_neg (not_lt.mpr (neg_nonpos.mpr hp.le)),
      Int.natAbs_neg, Int.natAbs_natCast, add_mul, one_mul]
  have h := weighted_signed_collision_le (signedWeight M τ) (signedWeight_nonneg M τ)
    (envelope_signedWeight_le_peak hτ) (by norm_num [Row.peak]) hS hsid hB
  rw [sum_congr rfl miss_eq] at h
  exact (le_of_eq (sum_congr rfl (fun x hx => congrArg (· - _) (score_eq x hx)))).trans h

end

end ErdosSwarm.Erdos530Gap
