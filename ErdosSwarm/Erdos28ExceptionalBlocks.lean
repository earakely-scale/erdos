import ErdosSwarm.Erdos28FirstMomentExcess

/-!
# Four-adic blocks containing a small first moment

Suppose `A + A` is cofinite. Let `M(X)` count ordered pairs from `A` whose sum is below `X`.
Color one long prefix before inspecting any cutoffs. If any `X` in the block
starting at `2·4^k+1` satisfies `M(X) ≤ 2X + K√X`, the colors must already
cover at least half of `2^k` points through `4^k`. The sum of their squared
prefix counts bounds the number of such blocks throughout `m ≤ k ≤ 2m`.
-/

namespace ErdosSwarm.Erdos28

open AdditiveCombinatorics Finset Real
open scoped Classical Pointwise

local notation "M(" A "," X ")" => (∑ s ∈ range X, sumRep A s : ℕ)
local notation "E(" A "," X ")" => (∑ s ∈ range X, (sumRep A s - 2) : ℕ)

/-- Left endpoint of the block of cutoffs associated to the prefix through `4^k`. -/
def fourAdicCutoff (k : ℕ) : ℕ := 2 * 4 ^ k + 1

-- Missing sums and singletons are the two corrections in the signed balance.
private theorem excess_le_of_low_firstMoment (A : Set ℕ) (hA : (A + A)ᶜ.Finite)
    {X K b : ℕ} (hX : X ≤ 8 * b ^ 2) (hK : K ≤ b) (hH : (A + A)ᶜ.ncard ≤ b)
    (hlow : (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ)) :
    E(A,X) ≤ (3 * K + 7) * b := by
  have hXR : (X : ℝ) ≤ 8 * (b : ℝ) ^ 2 := by exact_mod_cast hX
  have hroot : √(X : ℝ) ≤ 3 * b := sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith only [hXR, sq_nonneg (b : ℝ)]⟩
  have hm : M(A,X) ≤ 2 * X + 3 * K * b := by
    exact_mod_cast (show (M(A,X) : ℝ) ≤ 2 * X + 3 * K * b by
      linarith only [hlow, mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg K)])
  let Z := ((range X).filter (fun s => sumRep A s = 0)).card
  let U := ((range X).filter (fun s => sumRep A s = 1)).card
  have hZ : Z ≤ b := by
    apply le_trans _ hH
    rw [Set.ncard_eq_toFinset_card _ hA]
    exact card_le_card fun s hs => hA.mem_toFinset.mpr
      ((sumRep_eq_zero_iff_not_mem_add A s).mp (mem_filter.mp hs).2)
  have hodd : U ≤ ((range X).filter (fun s => Odd (sumRep A s))).card :=
    card_le_card (monotone_filter_right _ fun s _ hs => hs ▸ odd_one)
  have hU : U ≤ 5 * b := by
    apply (Nat.pow_le_pow_iff_left two_ne_zero).mp
    calc
      U ^ 2 ≤ M(A,X) := (Nat.pow_le_pow_left hodd 2).trans (sq_card_odd_sumRep_le_sum A X)
      _ ≤ 2 * X + 3 * K * b := hm
      _ ≤ (5 * b) ^ 2 := by nlinarith only [hX, Nat.mul_le_mul_right b hK]
  have hbalance : 2 * X + E(A,X) = M(A,X) + 2 * Z + U := sumRep_excess_balance A X
  rw [Nat.add_mul]
  omega

-- Extending either the basis or the cutoff can only increase the unsigned excess.
private theorem sum_excess_mono {S A : Set ℕ} (hSA : S ⊆ A) {Y X : ℕ} (hYX : Y ≤ X) :
    E(S,Y) ≤ E(A,X) := by
  apply le_trans _ (sum_le_sum_of_subset (range_mono hYX) (f := fun s => sumRep A s - 2))
  apply sum_le_sum
  intro s _
  apply Nat.sub_le_sub_right
  rw [sumRep_def, sumRep_def]
  exact card_le_card (monotone_filter_right _ fun _ _ h => ⟨hSA h.1, hSA h.2⟩)

-- A positive difference has at most two starts in each weak Sidon color.
private theorem weakSidon_family_energy {q : ℕ} (C : Fin q → Finset ℕ)
    (hweak : ∀ i, IsWeakSidon (C i : Set ℕ)) (m : ℕ) :
    ∑ j ∈ range (m + 1), ((∑ i, (C i ∩ Icc 1 (4 ^ (m + j))).card : ℕ) : ℝ) ^ 2 /
      (4 : ℝ) ^ j ≤ 28 * (q : ℝ) ^ 2 * 4 ^ m := by
  let D i := ∑ d ∈ Ico 1 (4 ^ m), (Erdos530Gap.differenceStarts (C i) d).card
  have gaps : ∑ i, D i ≤ q * (4 ^ m * 2) := calc
    _ ≤ ∑ _i : Fin q, ∑ _d ∈ Ico 1 (4 ^ m), 2 :=
      sum_le_sum fun i _ => sum_le_sum fun d hd =>
        (hweak i).card_filter_add_mem_le_two (mem_Ico.mp hd).1
    _ ≤ _ := by
      simp only [sum_const, Nat.card_Ico, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact Nat.mul_le_mul_left q (Nat.mul_le_mul_right 2 (Nat.sub_le _ _))
  apply (Erdos39.sum_sq_pow_four_family_prefixes_le_difference_sum C m).trans
  exact_mod_cast (show 4 * q * (q * 4 ^ m + 3 * ∑ i, D i) ≤ 28 * q ^ 2 * 4 ^ m from
    calc
      _ ≤ 4 * q * (q * 4 ^ m + 3 * (q * (4 ^ m * 2))) := by gcongr
      _ = _ := by ring)

-- Each dense prefix uses at least 4^m/4 of the total normalized squared count.
private theorem card_dense_color_prefixes_le {q : ℕ} (C : Fin q → Finset ℕ)
    (hweak : ∀ i, IsWeakSidon (C i : Set ℕ)) (m : ℕ)
    (J : Finset ℕ) (hJ : J ⊆ range (m + 1))
    (hdense : ∀ j ∈ J, 2 ^ (m + j) ≤ 2 * ∑ i, (C i ∩ Icc 1 (4 ^ (m + j))).card) :
    J.card ≤ 112 * q ^ 2 := by
  let T j := ∑ i, (C i ∩ Icc 1 (4 ^ (m + j))).card
  have energy : ∑ j ∈ range (m + 1), (T j : ℝ) ^ 2 / (4 : ℝ) ^ j ≤
      28 * (q : ℝ) ^ 2 * 4 ^ m := weakSidon_family_energy C hweak m
  have point (j : ℕ) (hj : j ∈ J) : (4 : ℝ) ^ m ≤ 4 * ((T j : ℝ) ^ 2 / (4 : ℝ) ^ j) := by
    have hsq := Nat.pow_le_pow_left (hdense j hj) 2
    have hnat : (4 : ℕ) ^ (m + j) ≤ 4 * (T j) ^ 2 := calc
      _ = (2 ^ (m + j)) ^ 2 := (pow_right_comm 2 (m + j) 2).symm
      _ ≤ (2 * T j) ^ 2 := hsq
      _ = _ := by ring
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), ← pow_add]
    exact_mod_cast hnat
  have hcard : (J.card : ℝ) * 4 ^ m ≤ (112 * (q : ℝ) ^ 2) * 4 ^ m := calc
    _ = ∑ _j ∈ J, (4 : ℝ) ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, 4 * ((T j : ℝ) ^ 2 / (4 : ℝ) ^ j) := sum_le_sum point
    _ = 4 * ∑ j ∈ J, (T j : ℝ) ^ 2 / (4 : ℝ) ^ j := (mul_sum ..).symm
    _ ≤ 4 * ∑ j ∈ range (m + 1), (T j : ℝ) ^ 2 / (4 : ℝ) ^ j := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum_of_subset_of_nonneg hJ fun j _ _ =>
        div_nonneg (sq_nonneg (T j : ℝ)) (pow_nonneg (by norm_num) j)
    _ ≤ 4 * (28 * (q : ℝ) ^ 2 * 4 ^ m) := mul_le_mul_of_nonneg_left energy (by norm_num)
    _ = _ := by ring
  exact_mod_cast (le_of_mul_le_mul_right hcard (pow_pos (by norm_num : (0 : ℝ) < 4) m))

/-- At most `112(3K+7)²` four-adic blocks with index from `m` through `2m`
contain any cutoff at which the first moment is at most `2X + K√X`. -/
theorem card_low_firstMoment_blocks_le (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (K m : ℕ)
    (hm : 4 ≤ 2 ^ m) (hK : K ≤ 2 ^ m) (hH : (A + A)ᶜ.ncard ≤ 2 ^ m) :
    ((range (m + 1)).filter (fun j => ∃ X ∈ Ico (fourAdicCutoff (m + j))
      (fourAdicCutoff (m + j + 1)), (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ))).card ≤
        112 * (3 * K + 7) ^ 2 := by
  let q := 3 * K + 7
  have hq : 0 < q := by dsimp only [q]; omega
  let S := (Icc 1 (4 ^ (2 * m))).filter (· ∈ A)
  obtain ⟨C, _, _, hweak, hcost⟩ := exists_weakSidon_coloring_prefix S hq
  apply card_dense_color_prefixes_le C hweak m
  · intro j hj
    simp only [mem_filter] at hj
    exact hj.1
  intro j hj
  simp only [mem_filter] at hj
  obtain ⟨hj, X, hblock, hlow⟩ := hj
  have hjm := Nat.le_of_lt_succ (mem_range.mp hj)
  let b := 2 ^ (m + j)
  let N := 4 ^ (m + j)
  have hsquare : b ^ 2 = N := pow_right_comm 2 (m + j) 2
  have hb : 2 ^ m ≤ b := Nat.pow_le_pow_right (by decide) (Nat.le_add_right m j)
  have hX : X ≤ 8 * b ^ 2 := by
    have hr := (mem_Ico.mp hblock).2
    change X < 2 * 4 ^ (m + j + 1) + 1 at hr
    rw [pow_succ] at hr
    rw [hsquare]
    dsimp only [N]
    omega
  have hE := excess_le_of_low_firstMoment A hA hX (hK.trans hb) (hH.trans hb) hlow
  let F := (S ∩ Icc 1 N).card
  let T := ∑ i, (C i ∩ Icc 1 N).card
  have hcost' : 2 * q * (F - T) ≤ q * b := calc
    _ ≤ E((S : Set ℕ),fourAdicCutoff (m + j)) := hcost N
    _ ≤ E(A,X) := sum_excess_mono (fun _ hs => (mem_filter.mp hs).2) (mem_Ico.mp hblock).1
    _ ≤ _ := hE
  have hdeleted : 2 * (F - T) ≤ b := by
    apply Nat.le_of_mul_le_mul_left (c := q) _ hq
    simpa only [← Nat.mul_assoc, Nat.mul_comm q 2] using hcost'
  have hN : N ≤ 4 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hprefix : S ∩ Icc 1 N = (Icc 1 N).filter (· ∈ A) := by
    dsimp only [S]
    rw [filter_inter, inter_eq_right.mpr (Icc_subset_Icc_right hN)]
  have hF : b ≤ F := by
    dsimp only [F]
    rw [hprefix, ← hsquare]
    exact le_positive_prefix_at_square A hA (hm.trans hb) (hH.trans hb)
  change b ≤ 2 * T
  omega

/-- In particular the same bound counts the left endpoints with small first moment. -/
theorem card_low_firstMoment_endpoints_le (A : Set ℕ) (hA : (A + A)ᶜ.Finite) (K m : ℕ)
    (hm : 4 ≤ 2 ^ m) (hK : K ≤ 2 ^ m) (hH : (A + A)ᶜ.ncard ≤ 2 ^ m) :
    ((range (m + 1)).filter (fun j => let X := fourAdicCutoff (m + j)
      (M(A,X) : ℝ) ≤ 2 * X + K * √(X : ℝ))).card ≤ 112 * (3 * K + 7) ^ 2 := by
  apply le_trans _ (card_low_firstMoment_blocks_le A hA K m hm hK hH)
  apply card_le_card
  intro j hj
  simp only [mem_filter] at hj ⊢
  refine ⟨hj.1, fourAdicCutoff (m + j), mem_Ico.mpr ⟨le_rfl, ?_⟩, hj.2⟩
  have hpos : 0 < (4 : ℕ) ^ (m + j) := pow_pos (by decide) _
  unfold fourAdicCutoff
  rw [pow_succ]
  omega

end ErdosSwarm.Erdos28
