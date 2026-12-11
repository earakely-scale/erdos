import ErdosSwarm.Erdos530Gap93.ChoiceDiscard
import ErdosSwarm.Erdos530Gap93.HeavyList
import ErdosSwarm.Erdos530Gap93.Data

/-!
# The incidence packing of threshold Lemma 4 (P4 of the 93/100 plan for Erdős #530)

P4c assembles `incidence_packing : IncidencePacking` from P4a (`heavy_list_of_repBound`, the
inverse-closed heavy list `Λ` with `|Λ| ≤ 2Kn/H` and `∑_Λ |hits g| ≤ 2Kn`, where `n = |B|`) and
P4b (`ChoiceDiscard.discard_choice`, the discard for an arbitrary map `gx x` per outsider, which
leaves the unchosen incidences to be paid for).

Write `w g` for the number of seed points that `g` sends into `B`, so `w g ≤ |hits S B g⁻¹|`
and `∑_Λ w ≤ 2Kn` by inverse closure. Let `Λ_x` be the listed maps sending `x` into `S`, and
choose `gx x ∈ Λ_x` of largest weight. An unchosen incidence `(x, a)` comes from some
`g ∈ Λ_x` other than `gx x` with `iso g a ∈ B`, so
`|unchosen| ≤ ∑_x ∑_{g ∈ Λ_x, g ≠ gx x} w g ≤ ½ ∑_x ∑_{g ≠ h ∈ Λ_x} min (w g) (w h)`,
because each pair `{g, gx x}` occurs in both orders with minimum `w g`. Swapping the sums, the
ordered pair `(g, h)` occurs for the at most `J` points of `hits g ∩ hits h` (Gap96
`card_hits_inter_le`), so `|unchosen| ≤ ½ J |Λ| ∑_Λ w ≤ ½ J (2Kn/H)(2Kn) = 2K²n²J/H`. With
P4b's `nL(1 + 4J + 2H) + 16Q + 3P` this is at most `loss4`.
[Threshold Lemma 4](../../experiments/erdos530/upper-slope-threshold/NOTES.md)
-/

namespace ErdosSwarm.Erdos530Gap93

open Finset ErdosSwarm.Erdos530Gap103
open ErdosSwarm.Erdos530Gap96 (diffCount sumCount progCount card_hits_inter_le)
open ErdosSwarm.Erdos530Gap94 (RepBound Matched)
open scoped Classical

noncomputable section

namespace PackingProof

/-- The weight of `g`: the seed points that `g` sends into `B`. -/
def wt (S B : Finset ℕ) (g : Bool × ℤ) : ℕ :=
  (S.filter fun a : ℕ => ∃ y ∈ B, iso g (a : ℤ) = (y : ℤ)).card

/-- The seed points that `g` sends into `B` are the images of `hits S B g⁻¹`. -/
theorem wt_le (S B : Finset ℕ) (g : Bool × ℤ) : wt S B g ≤ (hits S B (isoInv g)).card := by
  unfold wt
  refine card_le_card_of_injOn (fun a => (iso g a).toNat) ?_ ?_
  · intro a ha
    obtain ⟨haS, y, hy, hga⟩ := mem_filter.mp ha
    have hy' : (iso g a).toNat = y := by rw [hga]; rfl
    refine mem_filter.mpr ⟨?_, a, haS, ?_⟩
    · show (iso g a).toNat ∈ B
      rw [hy']; exact hy
    · show iso (isoInv g) ((iso g a).toNat : ℤ) = a
      rw [hy', ← hga, iso_isoInv]
  · intro a ha b hb hab
    obtain ⟨-, y, -, hga⟩ := mem_filter.mp ha
    obtain ⟨-, z, -, hgb⟩ := mem_filter.mp hb
    have h1 : iso g a = iso g b := by
      simp only at hab
      rw [hga, hgb] at hab ⊢
      exact_mod_cast hab
    have := congrArg (iso (isoInv g)) h1
    rw [iso_isoInv, iso_isoInv] at this
    exact_mod_cast this

/-- The total weight of an inverse-closed list is at most its total number of hits. -/
theorem sum_wt_le (S B : Finset ℕ) {Λ : Finset (Bool × ℤ)} (hinv : ∀ g ∈ Λ, isoInv g ∈ Λ) :
    (∑ g ∈ Λ, (wt S B g : ℝ)) ≤ ∑ g ∈ Λ, ((hits S B g).card : ℝ) := by
  calc (∑ g ∈ Λ, (wt S B g : ℝ)) ≤ ∑ g ∈ Λ, ((hits S B (isoInv g)).card : ℝ) :=
        sum_le_sum fun g _ => by exact_mod_cast wt_le S B g
    _ = ∑ g ∈ Λ, ((hits S B g).card : ℝ) :=
        sum_nbij' isoInv isoInv hinv hinv (fun g _ => isoInv_isoInv g)
          (fun g _ => isoInv_isoInv g) (fun _ _ => rfl)

/-- The listed maps sending `x` into the seed. -/
def listedAt (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (x : ℕ) : Finset (Bool × ℤ) :=
  Λ.filter fun g => x ∈ hits S B g

/-- The chosen map at `x`: a listed map sending `x` into the seed, of largest weight. -/
def choice (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (x : ℕ) : Bool × ℤ :=
  if h : (listedAt S B Λ x).Nonempty then
    (exists_max_image (listedAt S B Λ x) (wt S B) h).choose
  else (false, 0)

theorem choice_spec {S B : Finset ℕ} {Λ : Finset (Bool × ℤ)} {x : ℕ}
    (h : (listedAt S B Λ x).Nonempty) :
    choice S B Λ x ∈ listedAt S B Λ x ∧
      ∀ g ∈ listedAt S B Λ x, wt S B g ≤ wt S B (choice S B Λ x) := by
  unfold choice
  rw [dif_pos h]
  exact (exists_max_image (listedAt S B Λ x) (wt S B) h).choose_spec

/-- Excluding a maximum: each pair `{g, c}` occurs in both orders with minimum `f g`. -/
theorem two_mul_sum_erase_le {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ g, 0 ≤ f g) {c : ι} (hc : c ∈ T) (hmax : ∀ g ∈ T, f g ≤ f c) :
    2 * ∑ g ∈ T.erase c, f g ≤ ∑ g ∈ T, ∑ h ∈ T.erase g, min (f g) (f h) := by
  rw [← add_sum_erase T _ hc]
  have h1 : ∑ h ∈ T.erase c, min (f c) (f h) = ∑ h ∈ T.erase c, f h :=
    sum_congr rfl fun h hh => min_eq_right (hmax h (mem_of_mem_erase hh))
  have h2 : ∑ g ∈ T.erase c, f g ≤ ∑ g ∈ T.erase c, ∑ h ∈ T.erase g, min (f g) (f h) := by
    refine sum_le_sum fun g hg => ?_
    have hcg : c ∈ T.erase g := mem_erase.mpr ⟨(ne_of_mem_erase hg).symm, hc⟩
    calc f g = min (f g) (f c) := (min_eq_left (hmax g (mem_of_mem_erase hg))).symm
      _ ≤ ∑ h ∈ T.erase g, min (f g) (f h) :=
        single_le_sum (f := fun h => min (f g) (f h)) (fun h _ => le_min (hf g) (hf h)) hcg
  rw [h1]
  linarith only [h2]

/-- Unchosen incidences, counted through the listed maps other than the chosen one. -/
theorem card_unchosen_le_sum (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) (gx : ℕ → Bool × ℤ) :
    (ChoiceDiscard.unchosen S B Λ gx).card ≤
      ∑ x ∈ B, ∑ g ∈ (listedAt S B Λ x).erase (gx x), wt S B g := by
  calc (ChoiceDiscard.unchosen S B Λ gx).card
      ≤ (B.biUnion fun x => ((listedAt S B Λ x).erase (gx x)).biUnion fun g =>
          (S.filter fun a : ℕ => ∃ y ∈ B, iso g (a : ℤ) = (y : ℤ)).image (Prod.mk x)).card := by
        refine card_le_card fun p hp => ?_
        obtain ⟨hpBS, g, hgΛ, hne, hx, y, hy, hgy⟩ := mem_filter.mp hp
        obtain ⟨hpB, hpS⟩ := mem_product.mp hpBS
        refine mem_biUnion.mpr ⟨p.1, hpB, mem_biUnion.mpr ⟨g, ?_, mem_image.mpr ⟨p.2, ?_, rfl⟩⟩⟩
        · exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨hgΛ, hx⟩⟩
        · exact mem_filter.mpr ⟨hpS, y, hy, hgy⟩
    _ ≤ ∑ x ∈ B, (((listedAt S B Λ x).erase (gx x)).biUnion fun g =>
          (S.filter fun a : ℕ => ∃ y ∈ B, iso g (a : ℤ) = (y : ℤ)).image (Prod.mk x)).card :=
        card_biUnion_le
    _ ≤ ∑ x ∈ B, ∑ g ∈ (listedAt S B Λ x).erase (gx x), wt S B g := by
        refine sum_le_sum fun x _ => card_biUnion_le.trans (sum_le_sum fun g _ => ?_)
        exact card_image_le

/-- Swapping the sums: the ordered pair `(g, h)` occurs at the points of `hits g ∩ hits h`. -/
theorem sum_pairs_le (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) {J : ℝ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J) :
    (∑ x ∈ B, ∑ g ∈ listedAt S B Λ x, ∑ h ∈ (listedAt S B Λ x).erase g,
        min (wt S B g : ℝ) (wt S B h)) ≤ J * Λ.card * ∑ g ∈ Λ, (wt S B g : ℝ) := by
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hdiff 1 one_pos)
  set F : Bool × ℤ → Bool × ℤ → ℝ := fun g h => min (wt S B g : ℝ) (wt S B h) with hF
  have hF0 : ∀ g h, 0 ≤ F g h := fun g h => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hexp : ∀ x, (∑ g ∈ listedAt S B Λ x, ∑ h ∈ (listedAt S B Λ x).erase g, F g h) =
      ∑ g ∈ Λ, ∑ h ∈ Λ.erase g,
        if x ∈ hits S B g ∧ x ∈ hits S B h then F g h else 0 := by
    intro x
    unfold listedAt
    rw [sum_filter]
    refine sum_congr rfl fun g _ => ?_
    rw [← filter_erase, sum_filter]
    split_ifs with hg
    · exact sum_congr rfl fun h _ => by simp only [hg, true_and]
    · exact (sum_eq_zero fun h _ => by simp only [hg, false_and, if_false]).symm
  calc (∑ x ∈ B, ∑ g ∈ listedAt S B Λ x, ∑ h ∈ (listedAt S B Λ x).erase g, F g h)
      = ∑ g ∈ Λ, ∑ h ∈ Λ.erase g, ∑ x ∈ B,
          if x ∈ hits S B g ∧ x ∈ hits S B h then F g h else 0 := by
        simp_rw [hexp]
        rw [sum_comm]
        exact sum_congr rfl fun g _ => sum_comm
    _ = ∑ g ∈ Λ, ∑ h ∈ Λ.erase g,
          ((B.filter fun x => x ∈ hits S B g ∧ x ∈ hits S B h).card : ℝ) * F g h := by
        refine sum_congr rfl fun g _ => sum_congr rfl fun h _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ g ∈ Λ, ∑ _h ∈ Λ, J * (wt S B g : ℝ) := by
        refine sum_le_sum fun g _ => ?_
        refine (sum_le_sum fun h hh => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset g Λ) fun _ _ _ =>
            mul_nonneg hJ (Nat.cast_nonneg _))
        have hcard : ((B.filter fun x => x ∈ hits S B g ∧ x ∈ hits S B h).card : ℝ) ≤ J := by
          refine le_trans ?_ (card_hits_inter_le (B := B) hdiff hsum (ne_of_mem_erase hh).symm)
          exact_mod_cast card_le_card fun x hx => mem_inter.mpr (mem_filter.mp hx).2
        exact mul_le_mul hcard (min_le_left _ _) (hF0 g h) hJ
    _ = J * Λ.card * ∑ g ∈ Λ, (wt S B g : ℝ) := by
        rw [mul_assoc, mul_sum, mul_sum]
        refine sum_congr rfl fun g _ => ?_
        rw [sum_const, nsmul_eq_mul]
        ring

/-- The unchosen incidences of the maximal-weight choice: `|X| ≤ ½ J |Λ| ∑_Λ w`. -/
theorem card_unchosen_choice_le (S B : Finset ℕ) (Λ : Finset (Bool × ℤ)) {J : ℝ}
    (hdiff : ∀ d, 0 < d → (diffCount S d : ℝ) ≤ J) (hsum : ∀ j, (sumCount S j : ℝ) ≤ J) :
    2 * ((ChoiceDiscard.unchosen S B Λ (choice S B Λ)).card : ℝ) ≤
      J * Λ.card * ∑ g ∈ Λ, (wt S B g : ℝ) := by
  refine le_trans ?_ (sum_pairs_le S B Λ hdiff hsum)
  have h1 : ((ChoiceDiscard.unchosen S B Λ (choice S B Λ)).card : ℝ) ≤
      ∑ x ∈ B, ∑ g ∈ (listedAt S B Λ x).erase (choice S B Λ x), (wt S B g : ℝ) := by
    exact_mod_cast card_unchosen_le_sum S B Λ (choice S B Λ)
  refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : (listedAt S B Λ x).Nonempty
  · obtain ⟨hc, hmax⟩ := choice_spec hx
    exact two_mul_sum_erase_le _ (fun g => (wt S B g : ℝ)) (fun _ => Nat.cast_nonneg _) hc
      fun g hg => by exact_mod_cast hmax g hg
  · rw [not_nonempty_iff_eq_empty.mp hx]
    simp

end PackingProof

open PackingProof in
/-- P4. Threshold Lemma 4: the incidence packing with loss `loss4`. The list is P4a's heavy
list, the map at an outsider is a listed map of largest weight sending it into the seed, and
P4b's discard leaves at most `2K²n²J/H` unchosen incidences. -/
theorem incidence_packing : IncidencePacking := by
  intro U S B G L K J H hSU hind hB hrep hdeg hK hH hsep
  obtain ⟨Λ, hcard, hsumΛ, hinv, hlight⟩ := heavy_list_of_repBound hrep hK hH hsep
  obtain ⟨A, hA, hbound⟩ :=
    ChoiceDiscard.discard_choice hSU hind hB hrep.1 hrep.2 hdeg hinv hlight (choice S B Λ)
  refine ⟨A, choice S B Λ, hA, ?_⟩
  have hJ : 0 ≤ J := le_trans (Nat.cast_nonneg _) (hrep.1 1 one_pos)
  have hX := card_unchosen_choice_le S B Λ hrep.1 hrep.2
  have hw : (∑ g ∈ Λ, (wt S B g : ℝ)) ≤ 2 * K * B.card :=
    (sum_wt_le S B hinv).trans hsumΛ
  have hw0 : 0 ≤ ∑ g ∈ Λ, (wt S B g : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hH0 : 0 < H := by linarith only [hH]
  have hn : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hK0 : 0 < K := by linarith only [hK]
  -- `|X| ≤ ½ J |Λ| ∑ w ≤ ½ J (2Kn/H)(2Kn)`.
  have hX' : 2 * ((ChoiceDiscard.unchosen S B Λ (choice S B Λ)).card : ℝ) ≤
      J * (2 * K * B.card / H) * (2 * K * B.card) := by
    refine hX.trans ?_
    rw [mul_assoc, mul_assoc J]
    refine mul_le_mul_of_nonneg_left ?_ hJ
    exact mul_le_mul hcard hw hw0 (by positivity)
  have hXe :
      J * (2 * K * B.card / H) * (2 * K * B.card) = 2 * (2 * K ^ 2 * B.card ^ 2 * J / H) := by
    field_simp
  have hL : (B.card : ℝ) * L * (1 + 4 * J + 2 * H) ≤ B.card * L * (1 + 300 * J + 2 * H) :=
    mul_le_mul_of_nonneg_left (by linarith only [hJ]) (by positivity)
  have hP : (0 : ℝ) ≤ progCount U := Nat.cast_nonneg _
  have hQ : (0 : ℝ) ≤ (edgeFreeQuadruples G U).card := Nat.cast_nonneg _
  unfold loss4
  linarith only [hbound, hX', hXe, hL, hP, hQ]

end

end ErdosSwarm.Erdos530Gap93
