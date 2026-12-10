import ErdosSwarm.Erdos28DigitProducts
import FormalConjecturesForMathlib.Data.Set.Density
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log

/-!
# High representation counts on a set of density one for covering digit families

Let `q ≥ 2` and `D ⊆ range q`, and suppose every `r < q` is an ordinary sum of two digits
in `D`. Let `A = ⋃ k, digitBlock q D k` be the numbers whose radix-`q` digits lie in `D`.

* `A + A` is all of `ℕ`.
* Covering the digit `1` forces both `(0, 1)` and `(1, 0)`. So a target with `j` digits equal
  to `1` has at least `2^j` ordered representations in `A`, by the digit-product lower bound.
* Summing the weight `2^(-j)` over `n < q^k` gives exactly `(q - 1/2)^k`. Hence at most
  `2^B (q - 1/2)^k` numbers below `q^k` have at most `B` representations.
* That count is `o(q^k)`. So for every fixed `B`, the set `{n | B < sumRep A n}` has natural
  density one.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset Filter
open scoped Pointwise Topology

/-- The numbers whose radix-`q` digits all lie in `D`, as the union of the digit blocks. -/
def digitFamily (q : ℕ) (D : Finset ℕ) : Set ℕ := ⋃ k, (digitBlock q D k : Set ℕ)

/-- The number of digits equal to `1` in the radix-`q` expansion of `n`. -/
def onesCount (q n : ℕ) : ℕ := (Nat.digits q n).count 1

/-- Ordered representation counts grow with the set. -/
theorem sumRep_mono_set {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : sumRep S n ≤ sumRep T n := by
  classical
  rw [sumRep_def, sumRep_def]
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩

/-- Under ordinary single-digit coverage, the digit family is an additive basis of order two. -/
theorem digitFamily_add_self {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) :
    digitFamily q D + digitFamily q D = Set.univ := by
  apply Set.eq_univ_of_forall
  intro n
  obtain ⟨a, ha, b, hb, hab⟩ :=
    exists_add_digitBlock (by omega) hcover n n (Nat.lt_pow_self hq)
  exact Set.mem_add.mpr ⟨a, Set.mem_iUnion.mpr ⟨n, ha⟩, b, Set.mem_iUnion.mpr ⟨n, hb⟩, hab⟩

/-- Every digit below the radix has an ordinary representation. -/
theorem one_le_sumRep_digit {q : ℕ} {D : Finset ℕ}
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) {r : ℕ} (hr : r < q) :
    1 ≤ sumRep (D : Set ℕ) r := by
  classical
  obtain ⟨d, hd, e, he, hde⟩ := hcover r hr
  rw [sumRep_def]
  exact card_pos.mpr ⟨(d, e), by simp [hde, hd, he]⟩

/-- Covering the digit `1` forces both `0` and `1` into `D`, so `1` has two ordered
representations. -/
theorem two_le_sumRep_digit_one {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) : 2 ≤ sumRep (D : Set ℕ) 1 := by
  classical
  obtain ⟨d, hd, e, he, hde⟩ := hcover 1 hq
  have h01 : 0 ∈ D ∧ 1 ∈ D := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · obtain rfl : e = 1 := by omega
      exact ⟨hd, he⟩
    · obtain rfl : d = 1 := by omega
      obtain rfl : e = 0 := by omega
      exact ⟨he, hd⟩
  rw [sumRep_def]
  calc 2 = ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)).card := (card_pair (by decide)).symm
    _ ≤ _ := card_le_card ?_
  intro p hp
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl <;> simp [h01.1, h01.2]

/-- The digit-count product over a word is at least `2` to the number of its ones. -/
theorem two_pow_count_one_le_prod {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (w : List ℕ) (hw : ∀ r ∈ w, r < q) :
    2 ^ w.count 1 ≤ (w.map (sumRep (D : Set ℕ))).prod := by
  induction w with
  | nil => simp
  | cons r w ih =>
    have ih' := ih fun s hs => hw s (List.mem_cons_of_mem _ hs)
    have hr := hw r (List.mem_cons_self ..)
    simp only [List.map_cons, List.prod_cons]
    by_cases h1 : r = 1
    · subst h1
      rw [List.count_cons_self, pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul (two_le_sumRep_digit_one hq hcover) ih'
    · rw [List.count_cons_of_ne h1, ← Nat.one_mul (2 ^ _)]
      exact Nat.mul_le_mul (one_le_sumRep_digit hcover hr) ih'

/-- A target with `j` radix-`q` digits equal to `1` has at least `2^j` ordered
representations in the digit family. -/
theorem two_pow_onesCount_le_sumRep {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (n : ℕ) :
    2 ^ onesCount q n ≤ sumRep (digitFamily q D) n := by
  calc 2 ^ onesCount q n ≤ ((Nat.digits q n).map (sumRep (D : Set ℕ))).prod :=
        two_pow_count_one_le_prod hq hcover _ fun r hr => Nat.digits_lt_base hq hr
    _ ≤ sumRep (digitBlock q D (Nat.digits q n).length : Set ℕ)
          (Nat.ofDigits q (Nat.digits q n)) := prod_sumRep_le_sumRep_digitBlock hD _
    _ = sumRep (digitBlock q D (Nat.digits q n).length : Set ℕ) n := by
        rw [Nat.ofDigits_digits]
    _ ≤ _ := sumRep_mono_set (Set.subset_iUnion (fun k => (digitBlock q D k : Set ℕ)) _) n

/-- Appending a low digit adds one to the count of ones exactly when that digit is `1`. -/
theorem onesCount_add_mul {q : ℕ} (hq : 1 < q) {r : ℕ} (hr : r < q) (t : ℕ) :
    onesCount q (r + q * t) = onesCount q t + if r = 1 then 1 else 0 := by
  by_cases h : r = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [onesCount]
  · have hxy : r ≠ 0 ∨ t ≠ 0 := by tauto
    rw [onesCount, onesCount, Nat.digits_add q hq r t hr hxy]
    by_cases h1 : r = 1
    · subst h1; simp
    · simp [List.count_cons_of_ne h1, h1]

/-- Sum a radix interval by the upper digits and the final residue. -/
theorem sum_range_mul_radix {β : Type*} [AddCommMonoid β] (f : ℕ → β) (q M : ℕ) :
    ∑ n ∈ range (M * q), f n = ∑ t ∈ range M, ∑ r ∈ range q, f (r + q * t) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    exact sum_congr rfl fun r _ => by rw [Nat.add_comm, Nat.mul_comm]

/-- Summing `2^(-j)` over a full radix block, where `j` counts the ones, gives `(q - 1/2)^k`. -/
theorem sum_half_pow_onesCount {q : ℕ} (hq : 1 < q) (k : ℕ) :
    ∑ n ∈ range (q ^ k), ((1 : ℝ) / 2) ^ onesCount q n = ((q : ℝ) - 1 / 2) ^ k := by
  induction k with
  | zero => simp [onesCount]
  | succ k ih =>
    have hS : ∑ r ∈ range q, ((1 : ℝ) / 2) ^ (if r = 1 then 1 else 0) = (q : ℝ) - 1 / 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
      rw [sum_range_succ', sum_range_succ']
      have hm : ∑ i ∈ range m, ((1 : ℝ) / 2) ^ (if i + 1 + 1 = 1 then 1 else 0) = (m : ℝ) := by
        rw [sum_congr rfl fun i _ => by rw [if_neg (by omega)]]
        simp
      rw [hm]
      push_cast
      norm_num
      ring
    rw [pow_succ q k, sum_range_mul_radix, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [← hS, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [onesCount_add_mul hq (mem_range.mp hr), pow_add]

/-- At most `2^B (q - 1/2)^k` numbers below `q^k` have fewer than `B` digits equal to `1`. -/
theorem card_onesCount_lt_le {q : ℕ} (hq : 1 < q) (B k : ℕ) :
    (((range (q ^ k)).filter fun n => onesCount q n < B).card : ℝ) ≤
      2 ^ B * ((q : ℝ) - 1 / 2) ^ k := by
  rw [← sum_half_pow_onesCount hq k]
  set F := (range (q ^ k)).filter fun n => onesCount q n < B
  have hF : (F.card : ℝ) * ((1 : ℝ) / 2) ^ B ≤
      ∑ n ∈ range (q ^ k), ((1 : ℝ) / 2) ^ onesCount q n := by
    calc (F.card : ℝ) * ((1 : ℝ) / 2) ^ B = ∑ _n ∈ F, ((1 : ℝ) / 2) ^ B := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ F, ((1 : ℝ) / 2) ^ onesCount q n :=
          sum_le_sum fun n hn =>
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hn).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  calc (F.card : ℝ) = 2 ^ B * ((F.card : ℝ) * ((1 : ℝ) / 2) ^ B) := by
        rw [← mul_assoc, mul_comm _ (F.card : ℝ), mul_assoc, ← mul_pow]
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)

/-- Exceptional-count estimate: at most `2^B (q - 1/2)^k` numbers below `q^k` have at
most `B` ordered representations in the digit family. -/
theorem ncard_sumRep_digitFamily_le_le {q : ℕ} {D : Finset ℕ} (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (B k : ℕ) :
    (({n | sumRep (digitFamily q D) n ≤ B} ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤
      2 ^ B * ((q : ℝ) - 1 / 2) ^ k := by
  classical
  refine le_trans ?_ (card_onesCount_lt_le hq B k)
  have hsub : {n | sumRep (digitFamily q D) n ≤ B} ∩ Set.Iio (q ^ k) ⊆
      ↑((range (q ^ k)).filter fun n => onesCount q n < B) := by
    rintro n ⟨hn, hlt⟩
    simp only [coe_filter, mem_range]
    refine ⟨hlt, ?_⟩
    by_contra h
    have h' := not_lt.mp h
    have h1 := two_pow_onesCount_le_sumRep hq hD hcover n
    have h2 : B < 2 ^ B := Nat.lt_two_pow_self
    have h3 : 2 ^ B ≤ 2 ^ onesCount q n := Nat.pow_le_pow_right (by norm_num) h'
    have hn' : sumRep (digitFamily q D) n ≤ B := hn
    omega
  exact_mod_cast (Set.ncard_le_ncard hsub (finite_toSet _)).trans (Set.ncard_coe_finset _).le

/-- If the exceptional count grows more slowly than the reference count at radix
powers, its relative density tends to zero at all natural cutoffs. -/
theorem hasDensity_zero_of_relative_radix_bound {S T : Set ℕ} {q : ℕ} (hq : 1 < q)
    {C B m : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hBm : B < m)
    (hT : ∀ k : ℕ, m ^ k ≤ ((T ∩ Set.Iio (q ^ k)).ncard : ℝ))
    (hS : ∀ k : ℕ, (((S ∩ T) ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤ C * B ^ k) :
    S.HasDensity 0 T := by
  have hm := hB.trans_lt hBm
  have hlog : Tendsto (Nat.log q) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨q ^ k, fun _ h => Nat.le_log_of_pow_le hq h⟩
  have hgeom := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hB hm.le)
    ((div_lt_one hm).mpr hBm)).comp hlog
  have hlim : Tendsto (fun N : ℕ => (C * B) * (B / m) ^ Nat.log q N) atTop (𝓝 0) := by
    simpa using hgeom.const_mul (C * B)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => by positivity)
  filter_upwards [eventually_gt_atTop 0] with N hN
  set k := Nat.log q N
  have hlo : q ^ k ≤ N := Nat.pow_log_le_self q hN.ne'
  have hhi : N < q ^ (k + 1) := Nat.lt_pow_succ_log_self hq N
  have hsub := Set.ncard_le_ncard (Set.inter_subset_inter_right (S ∩ T) (Set.Iio_subset_Iio hhi.le))
  have hcount : (((S ∩ T) ∩ Set.Iio N).ncard : ℝ) ≤ C * B ^ (k + 1) :=
    le_trans (by exact_mod_cast hsub) (hS _)
  have hden : m ^ k ≤ ((T ∩ Set.Iio N).ncard : ℝ) := (hT k).trans (by
    exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_right T (Set.Iio_subset_Iio hlo)))
  calc S.partialDensity T N ≤ C * B ^ (k + 1) / m ^ k :=
        div_le_div₀ (by positivity) hcount (pow_pos hm _) hden
    _ = (C * B) * (B / m) ^ k := by rw [div_pow, pow_succ]; ring

/-- A geometric bound at the radix powers gives density zero at every cutoff. -/
theorem hasDensity_zero_of_radix_bound {S : Set ℕ} {q : ℕ} (hq : 1 < q) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hS : ∀ k : ℕ, ((S ∩ Set.Iio (q ^ k)).ncard : ℝ) ≤ C * ((q : ℝ) * ρ) ^ k) :
    S.HasDensity 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  apply hasDensity_zero_of_relative_radix_bound hq (m := q) hC (mul_nonneg hqR.le hρ0)
    (by simpa using mul_lt_mul_of_pos_left hρ1 hqR) (fun k => by simp)
  simpa using hS

private theorem hasDensity_one_of_compl_hasDensity_zero {S : Set ℕ} (h : Sᶜ.HasDensity 0) :
    S.HasDensity 1 := by
  have h' := Set.HasDensity.univ_nat_hasDensity_one.sub h
  rw [sub_zero] at h'
  apply h'.congr
  intro N
  apply sub_eq_iff_eq_add.mpr
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Nat.ncard_Iio,
    ← add_div, ← Nat.cast_add]
  congr 2
  have hpart := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Set.Iio N) S (Set.finite_Iio N)
  simpa only [Set.sdiff_eq, Set.inter_comm (Set.Iio N), Nat.ncard_Iio] using hpart.symm

/-- For every fixed `B`, at most `B` ordered representations occur only on a set of
density zero. -/
theorem hasDensity_zero_sumRep_digitFamily_le {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (B : ℕ) :
    {n | sumRep (digitFamily q D) n ≤ B}.HasDensity 0 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine hasDensity_zero_of_radix_bound hq (C := 2 ^ B) (ρ := ((q : ℝ) - 1 / 2) / q)
    (by positivity) (div_nonneg (by linarith) hq0.le) ((div_lt_one hq0).mpr (by linarith))
    fun k => ?_
  have hρ : (q : ℝ) * (((q : ℝ) - 1 / 2) / q) = q - 1 / 2 := by field_simp
  rw [hρ]
  exact ncard_sumRep_digitFamily_le_le hq hD hcover B k

/-- For every fixed `B`, more than `B` ordered representations occur on a set of
natural density one. -/
theorem hasDensity_one_lt_sumRep_digitFamily {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (hcover : ∀ r < q, ∃ d ∈ D, ∃ e ∈ D, d + e = r) (B : ℕ) :
    {n | B < sumRep (digitFamily q D) n}.HasDensity 1 := by
  apply hasDensity_one_of_compl_hasDensity_zero
  have hc : {n | B < sumRep (digitFamily q D) n}ᶜ = {n | sumRep (digitFamily q D) n ≤ B} := by
    ext n
    simp
  rw [hc]
  exact hasDensity_zero_sumRep_digitFamily_le hq hD hcover B

end ErdosSwarm.Erdos28Windows
