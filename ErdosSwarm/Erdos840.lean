import Mathlib

/-! # A finite autoconvolution bound for quasi-Sidon sets

The smoothing uses a discrete box of width `H`. See `experiments/erdos840/NOTES.md`
for the corresponding continuous argument.
-/

open Finset
open scoped BigOperators Pointwise

namespace ErdosSwarm.Erdos840

private def pairSum : Sym2 ℕ → ℕ := Sym2.lift ⟨(· + ·), Nat.add_comm⟩

@[simp] private theorem pairSum_mk (a b : ℕ) : pairSum s(a, b) = a + b := rfl

private theorem image_pairSum (A : Finset ℕ) : A.sym2.image pairSum = A + A := by
  ext t
  constructor
  · intro ht
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
    induction p using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hp
      exact mem_add.mpr ⟨a, ha, b, hb, rfl⟩
  · intro ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
    exact mem_image.mpr ⟨s(a, b), mk_mem_sym2_iff.mpr ⟨ha, hb⟩, rfl⟩

/-- The number of unordered representations beyond the first for each sum. -/
def excess (A : Finset ℕ) : ℕ := (A.card + 1).choose 2 - (A + A).card

private def count {α : Type*} (S : Finset α) (f : α → ℕ) (t : ℕ) : ℕ :=
  (S.filter (fun x => f x = t)).card

private theorem sum_count_mul {α : Type*} (S : Finset α) (T : Finset ℕ)
    (f : α → ℕ) (hf : ∀ x ∈ S, f x ∈ T) (w : ℕ → ℕ) :
    ∑ t ∈ T, count S f t * w t = ∑ x ∈ S, w (f x) := by
  calc
    _ = ∑ t ∈ T, ∑ x ∈ S with f x = t, w (f x) := by
      apply sum_congr rfl
      intro t ht
      rw [count, ← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg w (mem_filter.mp hx).2.symm
    _ = _ := sum_fiberwise_of_maps_to hf (w ∘ f)

private theorem count_pos {α : Type*} (S : Finset α) (f : α → ℕ) {t : ℕ}
    (ht : t ∈ S.image f) : 0 < count S f t := by
  obtain ⟨x, hx, hxt⟩ := mem_image.mp ht
  exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hxt⟩⟩

private theorem ordered_le_twice_unordered (A : Finset ℕ) (t : ℕ) :
    count (A ×ˢ A) (fun p => p.1 + p.2) t ≤ 2 * count A.sym2 pairSum t := by
  -- The orientation bit distinguishes the two orderings of an unordered pair.
  unfold count
  rw [Nat.mul_comm 2, ← Fintype.card_bool, ← card_univ,
    ← card_product (t := (univ : Finset Bool))]
  apply card_le_card_of_injOn (fun p : ℕ × ℕ => (s(p.1, p.2), decide (p.1 ≤ p.2)))
  · intro p hp
    have ⟨hpA, hsum⟩ := mem_filter.mp (mem_coe.mp hp)
    have ⟨ha, hb⟩ := mem_product.mp hpA
    exact mem_coe.mpr (mem_product.mpr
      ⟨mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha, hb⟩, hsum⟩, mem_univ _⟩)
  · intro p _ q _ heq
    rcases Sym2.eq_iff.mp (congrArg Prod.fst heq) with h | h
    · exact Prod.ext h.1 h.2
    · have hord := congrArg Prod.snd heq
      change decide (p.1 ≤ p.2) = decide (q.1 ≤ q.2) at hord
      have : p.1 = p.2 := by
        by_cases hp : p.1 ≤ p.2
        · have hq : q.1 ≤ q.2 := by simpa [hp, eq_comm] using hord
          omega
        · have hq : q.1 ≤ q.2 := by omega
          simp [hp, hq] at hord
      exact Prod.ext (by omega) (by omega)

private def box (H s t : ℕ) : ℕ :=
  count (range H ×ˢ range H) (fun q => s + q.1 + q.2) t

private theorem box_le (H s t : ℕ) : box H s t ≤ H := by
  suffices h : box H s t ≤ (range H).card by simpa using h
  unfold box count
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    exact (mem_product.mp (mem_filter.mp hq).1).1
  · intro p hp q hq hfst
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    change s + p.1 + p.2 = t at hp'
    change s + q.1 + q.2 = t at hq'
    exact Prod.ext hfst (by omega)

private theorem sum_box_le (T : Finset ℕ) (H t : ℕ) :
    ∑ s ∈ T, box H s t ≤ H ^ 2 := by
  -- For each pair of box indices, at most one translate hits the target.
  simp only [box, count, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _q ∈ range H ×ˢ range H, 1 := by
      apply sum_le_sum
      intro q _
      by_cases h : q.1 + q.2 ≤ t
      · have heq (s : ℕ) : s + q.1 + q.2 = t ↔ s = t - (q.1 + q.2) := by omega
        simp only [heq, sum_ite_eq']
        split <;> omega
      · have hne (s : ℕ) : ¬s + q.1 + q.2 = t := by omega
        simp [hne]
    _ = _ := by simp [pow_two]

private theorem sum_excess (A : Finset ℕ) :
    ∑ s ∈ A + A, (count A.sym2 pairSum s - 1) = excess A := by
  have hpos (s : ℕ) (hs : s ∈ A + A) : 0 < count A.sym2 pairSum s :=
    count_pos A.sym2 pairSum (by rwa [image_pairSum])
  have htotal := sum_count_mul A.sym2 (A + A) pairSum
    (fun p hp => image_pairSum A ▸ mem_image_of_mem pairSum hp) (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul, card_sym2] at htotal
  have hsplit : ∑ s ∈ A + A, count A.sym2 pairSum s =
      (∑ s ∈ A + A, (count A.sym2 pairSum s - 1)) + (A + A).card := by
    conv_rhs => rw [← Nat.mul_one (A + A).card, ← Nat.nsmul_eq_mul, ← sum_const]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s hs
    have := hpos s hs
    omega
  unfold excess
  rw [hsplit] at htotal
  exact Nat.eq_sub_of_add_eq htotal

private theorem sum_ordered_box_le (A : Finset ℕ) (H t : ℕ) :
    ∑ p ∈ A ×ˢ A, box H (p.1 + p.2) t ≤ 2 * (H ^ 2 + excess A * H) := by
  rw [← sum_count_mul (A ×ˢ A) (A + A) (fun p => p.1 + p.2)
    (fun p hp => mem_add.mpr ⟨p.1, (mem_product.mp hp).1, p.2, (mem_product.mp hp).2, rfl⟩)
    (fun s => box H s t)]
  calc
    _ ≤ ∑ s ∈ A + A, 2 * (box H s t + (count A.sym2 pairSum s - 1) * box H s t) := by
      apply sum_le_sum
      intro s hs
      have hpos := count_pos A.sym2 pairSum (by rwa [image_pairSum] : s ∈ A.sym2.image pairSum)
      have he : count A.sym2 pairSum s = 1 + (count A.sym2 pairSum s - 1) := by omega
      calc
        _ ≤ (2 * count A.sym2 pairSum s) * box H s t :=
          Nat.mul_le_mul_right _ (ordered_le_twice_unordered A s)
        _ = _ := by nth_rw 1 [he]; ring
    _ = 2 * ((∑ s ∈ A + A, box H s t) +
        ∑ s ∈ A + A, (count A.sym2 pairSum s - 1) * box H s t) := by
      rw [← mul_sum, sum_add_distrib]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.add_le_add (sum_box_le _ _ _)
      rw [← sum_excess A, sum_mul]
      exact sum_le_sum fun s _ => Nat.mul_le_mul_left _ (box_le H s t)

private theorem sum_count_convolution {α : Type*} (S : Finset α) (T : Finset ℕ)
    (f : α → ℕ) (hf : ∀ x ∈ S, f x ∈ T) (t : ℕ) :
    (∑ p ∈ (T ×ˢ T).filter (fun p => p.1 + p.2 = t),
      count S f p.1 * count S f p.2) =
      count (S ×ˢ S) (fun p => f p.1 + f p.2) t := by
  let w (i j : ℕ) : ℕ := if i + j = t then 1 else 0
  calc
    _ = ∑ i ∈ T, count S f i * ∑ j ∈ T, count S f j * w i j := by
      rw [sum_filter, sum_product]
      simp only [mul_sum, w, mul_ite, mul_one, mul_zero]
    _ = ∑ i ∈ T, count S f i * ∑ y ∈ S, w i (f y) := by
      simp only [sum_count_mul S T f hf]
    _ = ∑ x ∈ S, ∑ y ∈ S, w (f x) (f y) :=
      sum_count_mul S T f hf (fun i => ∑ y ∈ S, w i (f y))
    _ = _ := by rw [count, card_eq_sum_ones, sum_filter, sum_product]

private theorem count_smoothed_le {A : Finset ℕ} {N H : ℕ} (hA : A ⊆ Icc 1 N)
    (t : ℕ) :
    count ((A ×ˢ range H) ×ˢ (A ×ˢ range H))
      (fun p => (p.1.1 + p.1.2 - 1) + (p.2.1 + p.2.2 - 1)) t ≤
      2 * (H ^ 2 + excess A * H) := by
  -- Regroup two smoothed positions as one pair from A and one pair from the box.
  refine le_trans ?_ (sum_ordered_box_le A H (t + 2))
  apply le_of_eq
  simp only [count, box, card_eq_sum_ones, sum_filter]
  rw [← sum_product (A ×ˢ A) (range H ×ˢ range H)
    (fun p => if p.1.1 + p.1.2 + p.2.1 + p.2.2 = t + 2 then (1 : ℕ) else 0)]
  refine sum_bij'
    (fun p _ => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    (fun p _ => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_product]
    aesop
  · simp only [mem_product]
    aesop
  · intro p _
    rfl
  · intro p _
    rfl
  · intro p hp
    simp only [mem_product] at hp
    have h₁ := (mem_Icc.mp (hA hp.1.1)).1
    have h₂ := (mem_Icc.mp (hA hp.2.1)).1
    have heq : p.1.1 + p.1.2 - 1 + (p.2.1 + p.2.2 - 1) = t ↔
        p.1.1 + p.2.1 + p.1.2 + p.2.2 = t + 2 := by omega
    simp [heq]

/-- The coefficient of the discrete autoconvolution at index `t` for a
sequence supported on `0, …, n - 1`. -/
def autoconvolution (n : ℕ) (v : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ p ∈ (range n ×ˢ range n).filter (fun p => p.1 + p.2 = t), v p.1 * v p.2

/-- The finite autoconvolution lower bound with constant `C`. Only the
first `n` coefficients of `v` enter the hypothesis. -/
def FiniteAutoconvolutionBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (v : ℕ → ℝ), (∀ i ∈ range n, 0 ≤ v i) →
    C * (∑ i ∈ range n, v i) ^ 2 ≤
      2 * (n : ℝ) *
        (range (2 * n - 1)).sup' ⟨0, mem_range.mpr (by omega)⟩ (autoconvolution n v)

/-- The finite quasi-Sidon bound, with box width `H`. -/
theorem finite_bound {C : ℝ} (hC : FiniteAutoconvolutionBound C)
    {A : Finset ℕ} {N H : ℕ} (hA : A ⊆ Icc 1 N) (hH : 0 < H) :
    C * (A.card : ℝ) ^ 2 ≤
      4 * (↑(N - 1 + H) : ℝ) * (1 + (excess A : ℝ) / H) := by
  let L := N - 1 + H
  let S := A ×ˢ range H
  let f (p : ℕ × ℕ) := p.1 + p.2 - 1
  let v (i : ℕ) : ℝ := count S f i
  have hL : 0 < L := by omega
  have hf : ∀ p ∈ S, f p ∈ range L := by
    intro p hp
    obtain ⟨ha, hj⟩ := mem_product.mp hp
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp (hA ha)
    have hj' := mem_range.mp hj
    exact mem_range.mpr (by dsimp [f, L]; omega)
  have hmass : ∑ i ∈ range L, v i = (A.card : ℝ) * H := by
    have h := sum_count_mul S (range L) f hf (fun _ => 1)
    simp only [mul_one, sum_const, nsmul_eq_mul, S, card_product, card_range] at h
    unfold v
    exact_mod_cast h
  have hcoef (t : ℕ) : autoconvolution L v t ≤
      (2 : ℝ) * ((H : ℝ) ^ 2 + (excess A : ℝ) * H) := by
    have h := sum_count_convolution S (range L) f hf t
    have h' := h.trans_le (count_smoothed_le hA (H := H) t)
    unfold autoconvolution v
    exact_mod_cast h'
  have hineq := hC L hL v (fun _ _ => Nat.cast_nonneg _)
  rw [hmass] at hineq
  have hindex : (range (2 * L - 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hpeak : (range (2 * L - 1)).sup' hindex (autoconvolution L v) ≤
      (2 : ℝ) * ((H : ℝ) ^ 2 + (excess A : ℝ) * H) :=
    sup'_le _ _ fun t _ => hcoef t
  have h := hineq.trans (mul_le_mul_of_nonneg_left hpeak (by positivity))
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  refine le_of_mul_le_mul_right (a := (H : ℝ) ^ 2) ?_ (by positivity)
  calc
    _ = C * ((A.card : ℝ) * H) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by
      change _ = 4 * (L : ℝ) * (1 + (excess A : ℝ) / H) * (H : ℝ) ^ 2
      field_simp
      ring

private theorem card_sq_le {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    (A.card : ℝ) ^ 2 ≤ 4 * (N : ℝ) + 2 * (excess A : ℝ) := by
  have hsum : A + A ⊆ Icc 1 (2 * N) := by
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp (hA ha)
    obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp (hA hb)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard : (A + A).card ≤ 2 * N := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using card_le_card hsum
  have hsubset : (A + A).card ≤ (A.card + 1).choose 2 := by
    rw [← image_pairSum, ← card_sym2]
    exact card_image_le
  have hE : (excess A : ℝ) =
      (A.card : ℝ) * ((A.card : ℝ) + 1) / 2 - ((A + A).card : ℝ) := by
    rw [excess, Nat.cast_sub hsubset, Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    ring
  have hcard' : ((A + A).card : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hcard
  linarith [Nat.cast_nonneg (α := ℝ) A.card]

open Filter Asymptotics in
/-- If the excess is little-o of the squared cardinality, the normalized
cardinality eventually lies below `2 / √C + ε` for every positive `ε`. -/
theorem eventually_card_div_sqrt_le {C : ℝ} (hC : FiniteAutoconvolutionBound C)
    (hCpos : 0 < C) (A : ℕ → Finset ℕ) (hA : ∀ N, A N ⊆ Icc 1 N)
    (hE : (fun N => (excess (A N) : ℝ)) =o[atTop] (fun N => ((A N).card : ℝ) ^ 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((A N).card : ℝ) / Real.sqrt N ≤ 2 / Real.sqrt C + ε := by
  let δ := ε * Real.sqrt C / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall := hE.def (show (0 : ℝ) < 1 / 4 by norm_num)
  have hsmaller := hE.def (show 0 < δ ^ 2 / 8 by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall, hsmaller] with N hN hsmall hsmaller
  let k : ℝ := (A N).card
  let E : ℝ := excess (A N)
  have hEN : 0 ≤ E := Nat.cast_nonneg _
  have hk : 0 ≤ k := Nat.cast_nonneg _
  change ‖E‖ ≤ (1 / 4) * ‖k ^ 2‖ at hsmall
  change ‖E‖ ≤ (δ ^ 2 / 8) * ‖k ^ 2‖ at hsmaller
  rw [Real.norm_of_nonneg hEN, Real.norm_of_nonneg (sq_nonneg k)] at hsmall hsmaller
  have hkN : k ^ 2 ≤ 8 * (N : ℝ) := by
    have h := card_sq_le (hA N)
    change k ^ 2 ≤ 4 * (N : ℝ) + 2 * E at h
    linarith
  have hEδ : E ≤ δ ^ 2 * (N : ℝ) := by
    calc
      _ ≤ (δ ^ 2 / 8) * k ^ 2 := hsmaller
      _ ≤ (δ ^ 2 / 8) * (8 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hkN (by positivity)
      _ = _ := by ring
  let H := ⌈δ * (N : ℝ)⌉₊
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hwidth : δ * (N : ℝ) ≤ H := Nat.le_ceil _
  have hHr : (0 : ℝ) < H := (mul_pos hδ hNr).trans_le hwidth
  have hH : 0 < H := by exact_mod_cast hHr
  have hceil : (H : ℝ) < δ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL : (↑(N - 1 + H) : ℝ) ≤ (1 + δ) * (N : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
    linarith
  have hr : E / (H : ℝ) ≤ δ := by
    apply (div_le_iff₀ hHr).2
    calc
      _ ≤ δ ^ 2 * (N : ℝ) := hEδ
      _ = δ * (δ * (N : ℝ)) := by ring
      _ ≤ δ * (H : ℝ) := mul_le_mul_of_nonneg_left hwidth hδ.le
  have hsq : C * k ^ 2 ≤ 4 * (1 + δ) ^ 2 * (N : ℝ) := by
    calc
      _ ≤ 4 * (↑(N - 1 + H) : ℝ) * (1 + E / (H : ℝ)) :=
        finite_bound hC (hA N) hH
      _ ≤ 4 * ((1 + δ) * (N : ℝ)) * (1 + δ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num))
          (add_le_add_right hr 1) (by positivity) (by positivity)
      _ = _ := by ring
  have hsqrt : Real.sqrt C * k ≤ 2 * (1 + δ) * Real.sqrt N := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    calc
      (Real.sqrt C * k) ^ 2 = C * k ^ 2 := by rw [mul_pow, Real.sq_sqrt hCpos.le]
      _ ≤ 4 * (1 + δ) ^ 2 * (N : ℝ) := hsq
      _ = (2 * (1 + δ) * Real.sqrt N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hNr.le, mul_pow]
        norm_num
  have hCroot : 0 < Real.sqrt C := Real.sqrt_pos.2 hCpos
  have hNroot : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
  change k / Real.sqrt N ≤ 2 / Real.sqrt C + ε
  rw [div_le_iff₀ hNroot]
  refine le_of_mul_le_mul_left (a := Real.sqrt C) ?_ hCroot
  calc
    _ ≤ 2 * (1 + δ) * Real.sqrt N := hsqrt
    _ = _ := by dsimp [δ]; field_simp

end ErdosSwarm.Erdos840
