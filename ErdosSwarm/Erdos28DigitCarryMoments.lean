import ErdosSwarm.Erdos28DigitCarries
import ErdosSwarm.Erdos28DigitUpperTail

/-!
# Positive moments and an upper tail for digit families with carries

For a radix `q` and digits `D ⊆ range q`, let `w(r)` count the ordered digit pairs
whose sum is `r` modulo `q`. At a target digit `r`, an incoming carry of `0` needs a
pair with residue `r`, and an incoming carry of `1` needs residue `r - 1` modulo `q`.
So either carry state has at most `c(r) = max (w r) (w ((r + q - 1) % q))` digit
choices. The product of `c` over the low `k` digits of `n` bounds the representation
counts at `n` and at `n - 1` by `k`-digit blocks, starting from the empty word. Hence
every nonnegative real moment of `R(n) = sumRep (digitFamily q D) n` over `n < q^k`
is at most `(∑_{r<q} c(r)^s)^k`.

With ordinary digit coverage, the targets with `n^β ≤ R(n)` have natural density zero
whenever `∑_{r<q} log c(r) < β q log q`. Digit sums may reach `q` or more.
-/

namespace ErdosSwarm.Erdos28Windows

open AdditiveCombinatorics Finset

/-- The larger of the two cyclic digit-pair counts at target digit `r`: residue `r`
for an incoming carry of `0`, and residue `r - 1` modulo `q` for an incoming carry
of `1`. -/
def carryDigitCount (q : ℕ) (D : Finset ℕ) (r : ℕ) : ℕ :=
  max (digitResiduePairs q D r).card (digitResiduePairs q D ((r + q - 1) % q)).card

/-- The product of `carryDigitCount` over the low `k` radix-`q` digits of `n`.
The empty word gives `1`. -/
def carryDigitProd (q : ℕ) (D : Finset ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => carryDigitCount q D (n % q) * carryDigitProd q D k (n / q)

private theorem card_filter_add_eq (D : Finset ℕ) (n : ℕ) :
    ((D ×ˢ D).filter fun p => p.1 + p.2 = n).card = sumRep (D : Set ℕ) n := by
  classical
  rw [sumRep_def]
  congr 1
  ext p
  simp [and_comm]

private theorem sumRep_le_card (S : Finset ℕ) (n : ℕ) : sumRep (S : Set ℕ) n ≤ S.card := by
  rw [← cnt_eq_sumRep]
  exact card_filter_le _ _

/-- The ordered representation count at `q + (q - 1)` is zero for digits below `q`. -/
theorem sumRep_top_eq_zero {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) :
    sumRep (D : Set ℕ) (q + (q - 1)) = 0 := by
  rw [← cnt_eq_sumRep, cnt, card_eq_zero, filter_eq_empty_iff]
  rintro a ha ⟨_, hb⟩
  have := mem_range.mp (hD ha)
  have := mem_range.mp (hD hb)
  omega

/-- The cyclic count at a residue splits into the ordinary counts at `r` and `q + r`. -/
theorem card_digitResiduePairs_eq_add {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q) {r : ℕ}
    (hr : r < q) :
    (digitResiduePairs q D r).card = sumRep (D : Set ℕ) r + sumRep (D : Set ℕ) (q + r) := by
  rw [← card_filter_add_eq, ← card_filter_add_eq, ← card_union_of_disjoint]
  · congr 1
    ext ⟨a, b⟩
    simp only [digitResiduePairs, mem_filter, mem_product, mem_union]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩
      have ha' := mem_range.mp (hD ha)
      have hb' := mem_range.mp (hD hb)
      by_cases hlt : a + b < q
      · rw [Nat.mod_eq_of_lt hlt] at h
        exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
        exact Or.inr ⟨⟨ha, hb⟩, by omega⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨⟨ha, hb⟩, h⟩)
      · exact ⟨⟨ha, hb⟩, by rw [h, Nat.mod_eq_of_lt hr]⟩
      · exact ⟨⟨ha, hb⟩, by rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt hr]⟩
  · refine disjoint_left.mpr fun p hp hp' => ?_
    have h := (mem_filter.mp hp).2
    have h' := (mem_filter.mp hp').2
    omega

/-- **Two carry states.** The product of `carryDigitCount` over the low `k` digits of
`n` bounds the block counts at `n` and at `n - 1`. At `n = 0` both are the count at `0`. -/
theorem sumRep_digitBlock_le_carryDigitProd {q : ℕ} {D : Finset ℕ} (hq : 0 < q)
    (hD : D ⊆ range q) (k n : ℕ) :
    sumRep (digitBlock q D k : Set ℕ) n ≤ carryDigitProd q D k n ∧
      sumRep (digitBlock q D k : Set ℕ) (n - 1) ≤ carryDigitProd q D k n := by
  induction k generalizing n with
  | zero =>
    have h (m : ℕ) : sumRep (digitBlock q D 0 : Set ℕ) m ≤ carryDigitProd q D 0 n :=
      (sumRep_le_card _ m).trans (by simp [digitBlock, carryDigitProd])
    exact ⟨h n, h (n - 1)⟩
  | succ k ih =>
    obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < q ∧ n = q * t + r :=
      ⟨n / q, n % q, Nat.mod_lt _ hq, (Nat.div_add_mod n q).symm⟩
    have hmod : (q * t + r) % q = r := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hdiv : (q * t + r) / q = t := by
      rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hP : carryDigitProd q D (k + 1) (q * t + r) =
        carryDigitCount q D r * carryDigitProd q D k t := by
      simp only [carryDigitProd, hmod, hdiv]
    rw [hP]
    let P := carryDigitProd q D k t
    -- One low digit `s` above an upper target bounded in both carry states.
    have step (u s : ℕ) (hs : s < q) (hB : sumRep (digitBlock q D k : Set ℕ) u ≤ P)
        (hB' : sumRep (digitBlock q D k : Set ℕ) (u - 1) ≤ P) :
        sumRep (digitBlock q D (k + 1) : Set ℕ) (q * u + s) ≤
          (digitResiduePairs q D s).card * P := by
      rw [sumRep_digitBlock_succ_eq hq hD k u s hs, card_digitResiduePairs_eq_add hD hs, add_mul]
      refine add_le_add (Nat.mul_le_mul_left _ hB) ?_
      split_ifs
      · exact Nat.zero_le _
      · exact Nat.mul_le_mul_left _ hB'
    have hzero : sumRep (digitBlock q D (k + 1) : Set ℕ) (q * t + r) ≤
        carryDigitCount q D r * P :=
      (step t r hr (ih t).1 (ih t).2).trans
        (Nat.mul_le_mul_right _ (le_max_left _ _))
    refine ⟨hzero, ?_⟩
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · rcases Nat.eq_zero_or_pos t with rfl | htpos
      · simpa using hzero
      · -- The predecessor of `q * t` ends in the digit `q - 1` above `t - 1`.
        have hsplit : q * t + 0 - 1 = q * (t - 1) + (q - 1) := by
          obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.mul_succ]
          omega
        have hwrap : (0 + q - 1) % q = q - 1 := by
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hsplit, sumRep_digitBlock_succ_eq hq hD k (t - 1) (q - 1) (by omega),
          sumRep_top_eq_zero hD]
        calc
          _ ≤ sumRep (D : Set ℕ) (q - 1) * P := by
            simp only [zero_mul, ite_self, Nat.add_zero]
            exact Nat.mul_le_mul_left _ (ih t).2
          _ ≤ carryDigitCount q D 0 * P := by
            refine Nat.mul_le_mul_right _ ?_
            rw [carryDigitCount, hwrap, card_digitResiduePairs_eq_add hD (r := q - 1) (by omega)]
            exact (Nat.le_add_right _ _).trans (le_max_right _ _)
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hwrap : (s + 1 + q - 1) % q = s := by
        rw [show s + 1 + q - 1 = s + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [show q * t + (s + 1) - 1 = q * t + s by omega]
      refine (step t s (by omega) (ih t).1 (ih t).2).trans (Nat.mul_le_mul_right _ ?_)
      rw [carryDigitCount, hwrap]
      exact le_max_right _ _

/-- The carry-state products have exact real moments over a full radix block. -/
theorem sum_range_carryDigitProd_rpow {q : ℕ} {D : Finset ℕ} (hq : 0 < q) (s : ℝ) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (carryDigitProd q D k n : ℝ) ^ s =
      (∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ s) ^ k := by
  induction k with
  | zero => simp [carryDigitProd]
  | succ k ih =>
    rw [pow_succ q, sum_range_mul_radix, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr := mem_range.mp hr
    have hmod : (r + q * t) % q = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : (r + q * t) / q = t := by
      rw [Nat.add_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hP : carryDigitProd q D (k + 1) (r + q * t) =
        carryDigitCount q D r * carryDigitProd q D k t := by
      simp only [carryDigitProd, hmod, hdiv]
    rw [hP, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_comm]

/-- **Moment bound with carries.** Every nonnegative real moment of the representation
count over `n < q^k` is at most the `k`-th power of the moment of the carry-state
counts. -/
theorem sum_range_sumRep_digitFamily_rpow_le_of_carry {q : ℕ} {D : Finset ℕ} (hq : 1 < q)
    (hD : D ⊆ range q) (h0 : 0 ∈ D) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    ∑ n ∈ range (q ^ k), (sumRep (digitFamily q D) n : ℝ) ^ s ≤
      (∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ s) ^ k := by
  rw [← sum_range_carryDigitProd_rpow (by omega) s k]
  refine sum_le_sum fun n hn => ?_
  rw [sumRep_digitFamily_eq_block_of_lt (by omega) h0 (mem_range.mp hn)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast (sumRep_digitBlock_le_carryDigitProd (by omega) hD k n).1) hs

/-- A positive moment bounds the large representation counts in one radix shell. -/
theorem ncard_rpow_le_sumRep_digitFamily_shell_of_carry {q : ℕ} {D : Finset ℕ} {β s : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q) (h0 : 0 ∈ D) (hβ : 0 ≤ β) (hs : 0 < s) (k : ℕ) :
    (({n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)} ∩
      Set.Ico (q ^ k) (q ^ (k + 1))).ncard : ℝ) ≤
      (∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ s) *
        ((q : ℝ) ^ (-(s * β)) * ∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ s) ^ k := by
  classical
  let R (n : ℕ) : ℝ := sumRep (digitFamily q D) n
  let E := (range (q ^ (k + 1))).filter fun n => q ^ k ≤ n ∧ (n : ℝ) ^ β ≤ R n
  let U := ((q : ℝ) ^ (s * β)) ^ k
  let M := ∑ r ∈ range q, (carryDigitCount q D r : ℝ) ^ s
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hU : 0 < U := by dsimp [U]; positivity
  have hset : {n : ℕ | (n : ℝ) ^ β ≤ R n} ∩ Set.Ico (q ^ k) (q ^ (k + 1)) = (E : Set ℕ) := by
    ext n
    simp [E, and_assoc, and_left_comm, and_comm]
  have hpoint (n : ℕ) (hn : n ∈ E) : U ≤ R n ^ s := by
    obtain ⟨_, hlo, hrep⟩ := mem_filter.mp hn
    calc
      U = ((q : ℝ) ^ k) ^ (s * β) := Real.rpow_pow_comm hqR.le _ _
      _ ≤ (n : ℝ) ^ (s * β) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo)
        (mul_nonneg hs.le hβ)
      _ = ((n : ℝ) ^ β) ^ s := by rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
      _ ≤ R n ^ s := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hrep hs.le
  have hweighted : (E.card : ℝ) * U ≤ M ^ (k + 1) := calc
    (E.card : ℝ) * U = ∑ _n ∈ E, U := by simp
    _ ≤ ∑ n ∈ E, R n ^ s := sum_le_sum hpoint
    _ ≤ ∑ n ∈ range (q ^ (k + 1)), R n ^ s :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    _ ≤ M ^ (k + 1) := sum_range_sumRep_digitFamily_rpow_le_of_carry hq hD h0 hs.le _
  change (({n : ℕ | (n : ℝ) ^ β ≤ R n} ∩ _).ncard : ℝ) ≤ M * ((q : ℝ) ^ (-(s * β)) * M) ^ k
  rw [hset, Set.ncard_coe_finset]
  calc
    (E.card : ℝ) ≤ M ^ (k + 1) / U := (le_div_iff₀ hU).mpr hweighted
    _ = _ := by rw [Real.rpow_neg hqR.le, mul_pow, inv_pow, pow_succ, div_eq_mul_inv]; ring

/-- Under ordinary digit coverage, each carry-state count is at least `1`. -/
theorem one_le_carryDigitCount {q : ℕ} {D : Finset ℕ} (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r) {r : ℕ} (hr : r < q) :
    1 ≤ carryDigitCount q D r := by
  rw [carryDigitCount, card_digitResiduePairs_eq_add hD hr]
  exact (one_le_sumRep_digit hcover hr).trans ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- **Upper tail with carries.** For an alphabet covering every ordinary digit, the
targets whose representation count reaches `n^β` have natural density zero whenever
`∑_{r<q} log c(r) < β q log q`. -/
theorem hasDensity_zero_rpow_le_sumRep_digitFamily_of_carry {q : ℕ} {D : Finset ℕ} {β : ℝ}
    (hq : 1 < q) (hD : D ⊆ range q)
    (hcover : ∀ r < q, ∃ a ∈ D, ∃ b ∈ D, a + b = r)
    (hgap : ∑ r ∈ range q, Real.log (carryDigitCount q D r) < β * q * Real.log q) :
    {n : ℕ | (n : ℝ) ^ β ≤ (sumRep (digitFamily q D) n : ℝ)}.HasDensity 0 := by
  let c (r : ℕ) : ℝ := carryDigitCount q D r
  have hc (r : ℕ) (hr : r < q) : 1 ≤ c r := by
    dsimp [c]
    exact_mod_cast one_le_carryDigitCount hD hcover hr
  have h0 : 0 ∈ D := by
    obtain ⟨a, ha, b, _, hab⟩ := hcover 0 (by omega)
    obtain rfl : a = 0 := by omega
    exact ha
  have hlog : 0 ≤ ∑ r ∈ range q, Real.log (c r) :=
    sum_nonneg fun r hr => Real.log_nonneg (hc r (mem_range.mp hr))
  have hβ : 0 ≤ β := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn.le (Nat.cast_nonneg q))
      (Real.log_nonneg (by exact_mod_cast hq.le : (1 : ℝ) ≤ q))
    exact (not_lt_of_ge this) (hlog.trans_lt hgap)
  obtain ⟨s, hs, hlt⟩ := exists_finset_digit_upper_tilt_lt (T := range q) (d := c) (by omega : 0 < q)
    (fun r hr => zero_lt_one.trans_le (hc r (mem_range.mp hr))) (by simpa only [card_range] using hgap)
  rw [card_range] at hlt
  apply hasDensity_zero_of_relative_radix_shell_bound hq (m := q) (by exact_mod_cast hq)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity) hlt
    (fun k => by simp)
  simpa only [Set.inter_univ] using
    ncard_rpow_le_sumRep_digitFamily_shell_of_carry hq hD h0 hβ hs

end ErdosSwarm.Erdos28Windows
