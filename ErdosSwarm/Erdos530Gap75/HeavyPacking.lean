import ErdosSwarm.Erdos530Gap103.IncidenceList
import Mathlib.Algebra.Order.Chebyshev

/-!
# Packing heavy isometries for Erdős #530

An integer isometry is heavy if it sends at least `H` outsiders into a Sidon seed.
Two distinct isometries have at most two common hits. Marking exactly `H` hits per
heavy map bounds the second moment of the number of marks at an outsider. The
finite-threshold cover uses this packing estimate after the initial fingerprint.
[Finite-threshold proof, §3](../../experiments/erdos530/upper-threshold/NOTES.md) ·
[Phal and Gemini, §4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex)
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset ErdosSwarm.Erdos530Gap103

/-- If `H² > 2 |B|`, the number of isometries each sending at least `H` points
of `B` into the Sidon set `S` is at most `|B| H / (H² - 2 |B|)`. -/
theorem heavy_card_le {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    (T : Finset (Bool × ℤ)) {H : ℕ} (hsep : 2 * (B.card : ℝ) < (H : ℝ) ^ 2)
    (hheavy : ∀ g ∈ T, H ≤ (hits S B g).card) :
    (T.card : ℝ) ≤ B.card * H / ((H : ℝ) ^ 2 - 2 * B.card) := by
  classical
  choose mark hmark hcard using fun g : Bool × ℤ =>
    exists_subset_card_eq (min_le_right H (hits S B g).card)
  let a (g : Bool × ℤ) (x : ℕ) : ℕ := if x ∈ mark g then 1 else 0
  have hB (g : Bool × ℤ) : mark g ⊆ B := fun _ hx => (mem_hits.mp (hmark g hx)).1
  have hrow (g : Bool × ℤ) (hg : g ∈ T) : ∑ x ∈ B, a g x = H := by
    have he : B.filter (fun x => x ∈ mark g) = mark g := by
      ext x
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hB g h, h⟩⟩
    rw [show (∑ x ∈ B, a g x) = (B.filter fun x => x ∈ mark g).card from (card_filter _ _).symm,
      he, hcard g, min_eq_left (hheavy g hg)]
  have hpair (g g' : Bool × ℤ) (hg : g ∈ T) :
      ∑ x ∈ B, a g x * a g' x ≤ (if g = g' then H else 0) + 2 := by
    by_cases heq : g = g'
    · subst g'
      simpa [a] using (hrow g hg).le.trans (Nat.le_add_right H 2)
    · have hle : B.filter (fun x => x ∈ mark g ∧ x ∈ mark g') ⊆ hits S B g ∩ hits S B g' :=
        fun _ hx => mem_inter.mpr ⟨hmark g (mem_filter.mp hx).2.1, hmark g' (mem_filter.mp hx).2.2⟩
      have hb := (card_le_card hle).trans (card_hits_inter_le_two hsid heq)
      calc
        _ = ∑ x ∈ B, (if x ∈ mark g ∧ x ∈ mark g' then 1 else 0) := by
          refine sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ mark g <;> by_cases hx' : x ∈ mark g' <;> simp [a, hx, hx']
        _ = _ := (card_filter _ _).symm
        _ ≤ _ := by simpa [heq] using hb
  have hfirst : (∑ x ∈ B, ∑ g ∈ T, a g x) = T.card * H := by
    rw [sum_comm, sum_congr rfl hrow, sum_const, smul_eq_mul]
  -- Diagonal pairs contribute exactly H marks per map. Each other pair contributes at most two.
  have hsecond : (∑ x ∈ B, (∑ g ∈ T, a g x) ^ 2) ≤ T.card * (H + 2 * T.card) := by
    calc
      _ = ∑ g ∈ T, ∑ g' ∈ T, ∑ x ∈ B, a g x * a g' x := by
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ ≤ ∑ g ∈ T, ∑ g' ∈ T, ((if g = g' then H else 0) + 2) :=
        sum_le_sum fun g hg => sum_le_sum fun g' _ => hpair g g' hg
      _ = ∑ _g ∈ T, (H + 2 * T.card) := by
        exact sum_congr rfl fun g hg => by simp [sum_add_distrib, hg, Nat.mul_comm]
      _ = _ := by simp
  have hmoment := sq_sum_le_card_mul_sum_sq (s := B) (f := fun x => ∑ g ∈ T, a g x)
  rw [hfirst] at hmoment
  have hnat := hmoment.trans (Nat.mul_le_mul_left B.card hsecond)
  have hreal : ((T.card : ℝ) * H) ^ 2 ≤ B.card * (T.card * (H + 2 * T.card)) := by
    exact_mod_cast hnat
  apply (le_div_iff₀ (sub_pos.mpr hsep)).mpr
  by_cases hT : T.card = 0
  · simpa [hT] using (mul_nonneg (Nat.cast_nonneg B.card) (Nat.cast_nonneg H) :
        (0 : ℝ) ≤ B.card * H)
  · have hpos : 0 < (T.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hreal]

/-- A translation has weight one and a reflection has weight two. Each map and
its inverse together contribute at most two to the weight of the list. -/
private def weight (g : Bool × ℤ) : ℕ := if g.1 then 2 else 1

private theorem common_hits_le_weight {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {g g' : Bool × ℤ} (hne : g ≠ g') :
    (hits S B g ∩ hits S B g').card ≤ weight g * weight g' := by
  by_cases hh : g.1 = false ∧ g'.1 = false
  · simp only [weight, hh.1, hh.2, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [card_le_one]
    intro x hx y hy
    by_contra hxy
    obtain ⟨_, a, ha, h₁⟩ := mem_hits.mp (mem_inter.mp hx).1
    obtain ⟨_, b, hb, h₂⟩ := mem_hits.mp (mem_inter.mp hy).1
    obtain ⟨_, c, hc, h₃⟩ := mem_hits.mp (mem_inter.mp hx).2
    obtain ⟨_, d, hd, h₄⟩ := mem_hits.mp (mem_inter.mp hy).2
    exact hne (iso_unique_of_sign hsid (hh.1.trans hh.2.symm) hxy ha hb hc hd h₁ h₂ h₃ h₄)
  · apply (card_hits_inter_le_two hsid hne).trans
    cases h : g.1 <;> cases h' : g'.1 <;> simp_all [weight]

/-- Each outsider with two distinct hits contributes both orders to the pair
count. The sum of the pair bounds over an arbitrary list is at most its squared
total weight. -/
private theorem twice_card_double_hits_le {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ)
    (hZ : ∀ x ∈ Z, ∃ g ∈ Λ, ∃ g' ∈ Λ, g ≠ g' ∧ x ∈ hits S B g ∧ x ∈ hits S B g') :
    2 * Z.card ≤ (∑ g ∈ Λ, weight g) ^ 2 := by
  classical
  let sees (p : (Bool × ℤ) × (Bool × ℤ)) (x : ℕ) :=
    p.1 ≠ p.2 ∧ x ∈ hits S B p.1 ∧ x ∈ hits S B p.2
  have htwo (x : ℕ) (hx : x ∈ Z) : 2 ≤ ((Λ ×ˢ Λ).filter (fun p => sees p x)).card := by
    obtain ⟨g, hg, g', hg', hne, h, h'⟩ := hZ x hx
    exact one_lt_card.mpr ⟨(g, g'), mem_filter.mpr ⟨mem_product.mpr ⟨hg, hg'⟩, hne, h, h'⟩,
      (g', g), mem_filter.mpr ⟨mem_product.mpr ⟨hg', hg⟩, hne.symm, h', h⟩,
      fun heq => hne (congrArg Prod.fst heq)⟩
  have hpair (p : (Bool × ℤ) × (Bool × ℤ)) :
      (Z.filter (sees p)).card ≤ weight p.1 * weight p.2 := by
    by_cases h : p.1 = p.2
    · simp [sees, h]
    · refine (card_le_card ?_).trans (common_hits_le_weight (B := B) hsid h)
      intro x hx
      exact mem_inter.mpr (mem_filter.mp hx).2.2
  calc
    2 * Z.card = ∑ _x ∈ Z, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ Z, ((Λ ×ˢ Λ).filter (fun p => sees p x)).card := sum_le_sum htwo
    _ = ∑ p ∈ Λ ×ˢ Λ, (Z.filter (sees p)).card := by simp_rw [card_filter]; rw [sum_comm]
    _ ≤ ∑ p ∈ Λ ×ˢ Λ, weight p.1 * weight p.2 := sum_le_sum fun p _ => hpair p
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

/-- At threshold `H² > 2 |B|`, at most `2 (|B| H / (H² - 2 |B|))²` outsiders
are sent into the seed by two distinct listed maps. The list contains the inverse
of every member, and every unlisted map has fewer than `H` hits. This gives the
exceptional-set constant in §3 of the three-pass cover. -/
theorem packed_heavy_list {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {H : ℕ} (hH : 0 < H) (hsep : 2 * (B.card : ℝ) < (H : ℝ) ^ 2) :
    ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), Z ⊆ B ∧
      (Z.card : ℝ) ≤ 2 * (B.card * H / ((H : ℝ) ^ 2 - 2 * B.card)) ^ 2 ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ (∀ g ∉ Λ, (hits S B g).card < H) ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g' := by
  classical
  -- The old list supplies a finite set containing every heavy map. Keep just
  -- its heavy members, then restore their inverses.
  obtain ⟨L, _, _, _, _, hlight, _⟩ := heavy_list (B₀ := B) hsid
    (show 0 < (H : ℝ) by exact_mod_cast hH)
  let T := L.filter fun g => H ≤ (hits S B g).card
  have hT (g : Bool × ℤ) : g ∈ T ↔ H ≤ (hits S B g).card := by
    refine ⟨fun h => (mem_filter.mp h).2, fun hg => mem_filter.mpr ⟨?_, hg⟩⟩
    by_contra h
    exact (not_lt_of_ge hg) (by exact_mod_cast hlight g h)
  let J := T.filter fun g => g.1 = false
  let Λ := T ∪ J.image isoInv
  let Z := B.filter fun x => ∃ g ∈ Λ, ∃ g' ∈ Λ, g ≠ g' ∧ x ∈ hits S B g ∧ x ∈ hits S B g'
  have hweightJ : (∑ g ∈ J.image isoInv, weight g) ≤ J.card := by
    calc
      _ = ∑ _g ∈ J.image isoInv, 1 := by
        refine sum_congr rfl fun g hg => ?_
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hg
        simp [weight, isoInv, (mem_filter.mp hj).2]
      _ ≤ _ := by simpa using (card_image_le : (J.image isoInv).card ≤ J.card)
  have hw : (∑ g ∈ Λ, weight g) ≤ 2 * T.card := by
    calc
      _ ≤ (∑ g ∈ T, weight g) + ∑ g ∈ J.image isoInv, weight g := by
        have he := sum_union_inter (s₁ := T) (s₂ := J.image isoInv) (f := weight)
        dsimp only [Λ]
        omega
      _ ≤ (∑ g ∈ T, weight g) + J.card := Nat.add_le_add_left hweightJ _
      _ = 2 * T.card := by
        dsimp only [J]
        rw [card_filter, ← sum_add_distrib]
        calc
          _ = ∑ _g ∈ T, 2 := sum_congr rfl fun g _ => by cases h : g.1 <;> simp [weight, h]
          _ = _ := by simp [Nat.mul_comm]
  have htwice := twice_card_double_hits_le hsid Λ Z (fun _ hx => (mem_filter.mp hx).2)
  have hnat := htwice.trans (Nat.pow_le_pow_left hw 2)
  have hreal : 2 * (Z.card : ℝ) ≤ (2 * (T.card : ℝ)) ^ 2 := by exact_mod_cast hnat
  have hcard := heavy_card_le hsid T hsep (fun g hg => (hT g).mp hg)
  refine ⟨Λ, Z, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · have hsquare := pow_le_pow_left₀ (Nat.cast_nonneg T.card : 0 ≤ (T.card : ℝ)) hcard 2
    linarith only [hsquare, hreal]
  · intro g hg
    rcases mem_union.mp hg with ht | hi
    · by_cases href : g.1 = true
      · rw [isoInv_of_reflection href]
        exact mem_union_left _ ht
      · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨ht, by simpa using href⟩))
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      rw [isoInv_isoInv]
      exact mem_union_left _ (mem_filter.mp hj).1
  · intro g hg
    exact lt_of_not_ge fun h => hg (mem_union_left _ ((hT g).mpr h))
  · intro x hx g hg g' hg' h h'
    by_contra hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, g, hg, g', hg', hne, h, h'⟩)

/-- With at most `βm` outsiders and heaviness threshold `h√m`, at most
`2(βh/(h²−2β))² m` outsiders have more than one listed map. Choosing the integer
threshold `⌈h√m⌉` preserves both the real exceptional bound and strict lightness. -/
theorem packed_heavy_list_sqrt {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ))
    {m β h : ℝ} (hm : 0 < m) (hβ : 0 ≤ β) (hh : 0 < h) (hsep : 2 * β < h ^ 2)
    (hcap : (B.card : ℝ) ≤ β * m) :
    ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), Z ⊆ B ∧
      (Z.card : ℝ) ≤ 2 * (β * h / (h ^ 2 - 2 * β)) ^ 2 * m ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ (∀ g ∉ Λ, ((hits S B g).card : ℝ) < h * Real.sqrt m) ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g' := by
  let y := h * Real.sqrt m
  let H := ⌈y⌉₊
  let c := β * m
  have hc : 0 ≤ c := mul_nonneg hβ hm.le
  have hy : 0 < y := mul_pos hh (Real.sqrt_pos.mpr hm)
  have hY : y ≤ (H : ℝ) := Nat.le_ceil _
  have hy2 : y ^ 2 = h ^ 2 * m := by dsimp only [y]; rw [mul_pow, Real.sq_sqrt hm.le]
  have hcy : 2 * c < y ^ 2 := by
    rw [hy2]
    simpa only [c, mul_assoc] using mul_lt_mul_of_pos_right hsep hm
  have hbH : 2 * (B.card : ℝ) < (H : ℝ) ^ 2 := calc
    _ ≤ 2 * c := by gcongr
    _ < y ^ 2 := hcy
    _ ≤ _ := pow_le_pow_left₀ hy.le hY 2
  have hratio : B.card * H / ((H : ℝ) ^ 2 - 2 * B.card) ≤
      β * h / (h ^ 2 - 2 * β) * Real.sqrt m := by
    calc
      _ ≤ c * y / (y ^ 2 - 2 * c) := by
        apply (div_le_div_iff₀ (sub_pos.mpr hbH) (sub_pos.mpr hcy)).mpr
        have hprod : (B.card : ℝ) * y ≤ c * H := mul_le_mul hcap hY hy.le hc
        linarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg (Nat.cast_nonneg H) hy.le),
          mul_le_mul_of_nonneg_left hY (mul_nonneg (Nat.cast_nonneg B.card) hc)]
      _ = _ := by
        rw [hy2]
        dsimp only [c, y]
        rw [show h ^ 2 * m - 2 * (β * m) = (h ^ 2 - 2 * β) * m by ring]
        field_simp [hm.ne', (sub_pos.mpr hsep).ne']
  obtain ⟨Λ, Z, hZ, hsize, hinv, hlight, huniq⟩ :=
    packed_heavy_list hsid (Nat.ceil_pos.mpr hy) hbH
  refine ⟨Λ, Z, hZ, hsize.trans ?_, hinv, fun g hg => Nat.lt_ceil.mp (hlight g hg), huniq⟩
  calc 2 * _ ^ 2 ≤ 2 * (β * h / (h ^ 2 - 2 * β) * Real.sqrt m) ^ 2 := by gcongr
       _ = _ := by rw [mul_pow, Real.sq_sqrt hm.le]; ring

/-- For `β = 1/3` and `h = 1000` the exceptional set has fewer than `m / 4000000` points. -/
example {S B : Finset ℕ} (hsid : IsSidon (S : Set ℕ)) {m : ℝ} (hm : 0 < m)
    (hcap : (B.card : ℝ) ≤ m / 3) :
    ∃ (Λ : Finset (Bool × ℤ)) (Z : Finset ℕ), Z ⊆ B ∧ (Z.card : ℝ) < m / 4000000 ∧
      (∀ g ∈ Λ, isoInv g ∈ Λ) ∧ (∀ g ∉ Λ, ((hits S B g).card : ℝ) < 1000 * Real.sqrt m) ∧
      ∀ x ∈ B \ Z, ∀ g ∈ Λ, ∀ g' ∈ Λ, x ∈ hits S B g → x ∈ hits S B g' → g = g' := by
  obtain ⟨Λ, Z, hZ, hsize, hinv, hlight, huniq⟩ :=
    packed_heavy_list_sqrt (B := B) hsid (β := 1/3) (h := 1000) hm (by norm_num)
      (by norm_num) (by norm_num) (by linarith only [hcap])
  exact ⟨Λ, Z, hZ, hsize.trans_lt (by linarith only [hm]), hinv, hlight, huniq⟩

end ErdosSwarm.Erdos530Gap75
