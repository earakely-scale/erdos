import FormalConjectures.ErdosProblems.«1000»

/-!
# Erdős #1000: a sequence whose averages of `φ_A(k) / n_k` have `liminf` equal to `0` (Cassels)

Formal Conjectures states `erdos_1000.variants.liminf_eq_zero` (Cassels [Ca50b]): some strictly
increasing sequence `n` of positive integers has `liminf_N phiAvg n N = 0`, where
`phiAvg n N = (1 / N) ∑_{k < N} phiSeq n k / n k`.

Construction. Blocks `r = 0, 1, 2, …` with bases `B 0 = 1` and `B (r + 1) = B r * ∏ W r + 1`,
where `W r` is the set of primes below `X r`, and `X r` is chosen (classically) so that
`∏_{p ∈ W r} (1 - 1/(2p)) ≤ 1 / ((r + 1)(B r + 1))`. This is possible since `∑ 1/p` diverges
(`not_summable_one_div_on_primes`). Block `r` is `{B r * ∏ s | s ⊆ W r}`, which lies in
`[B r, B (r + 1))`, and the sequence `seq` lists the union of the blocks in increasing order.

Proof.
* (`ratio_le_block`) For a term `x = B r * ∏ s`, every `p ∈ s` divides `x` and `x / p` is an
  earlier term. So an `m` that some `p ∈ s` divides has `x / gcd m x` dividing an earlier term,
  and `phiSeq ≤ #{m ≤ x | no p ∈ s divides m} = x ∏_{p ∈ s} (1 - 1/p)` (`card_avoid_le`).
* (`block_sum_le`, `sum_powerset_prod`) Summing over block `r`,
  `∑ ratios ≤ ∑_{s ⊆ W r} ∏_{p ∈ s} (1 - 1/p) = 2^{|W r|} ∏_{p ∈ W r} (1 - 1/(2p))`.
* (`two_pow_le_c`, `M_le_two_pow`) Block `r` has `2^{|W r|}` terms, and `(3/4)^{|W r|} ≤
  ∏ (1 - 1/(2p))` gives `2^{|W r|} ≥ (r + 1)(B r + 1)`. The terms before block `r` number at most
  `B r`, each with ratio `≤ 1`.
* (`phiAvg_c_le`) So at `N = c (r + 1)`, the number of terms below `B (r + 1)`,
  `phiAvg seq N ≤ (B r + 2^{|W r|} ∏ (1 - 1/(2p))) / 2^{|W r|} ≤ 2 / (r + 1)`, and the `liminf`
  is `0` since `phiAvg ≥ 0`.
-/

namespace ErdosSwarm.Erdos1000Liminf

open _root_.Erdos1000 Filter Topology Finset

/-- If every `p ∈ s` divides `n k` and `n k / p` is an earlier term, then `phiSeq n k` counts
only `m` that no `p ∈ s` divides. -/
theorem phiSeq_le_card_filter (n : ℕ → ℕ) (k : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p ∣ n k ∧ ∃ j < k, n j = n k / p) :
    phiSeq n k ≤ #{m ∈ Icc 1 (n k) | ∀ p ∈ s, ¬ p ∣ m} := by
  unfold phiSeq
  apply card_le_card
  intro m hm
  simp only [mem_filter, mem_Icc] at hm ⊢
  refine ⟨hm.1, fun p hp hpm => ?_⟩
  obtain ⟨hpk, j, hj, hnj⟩ := hs p hp
  apply hm.2 j hj
  rw [hnj]
  have hg : p ∣ Nat.gcd m (n k) := Nat.dvd_gcd hpm hpk
  have hgn : Nat.gcd m (n k) ∣ n k := Nat.gcd_dvd_right m (n k)
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_dvd_iff] at hpm; omega)
  refine ⟨Nat.gcd m (n k) / p, ?_⟩
  apply Nat.div_eq_of_eq_mul_left hp0
  calc n k = n k / Nat.gcd m (n k) * Nat.gcd m (n k) := (Nat.div_mul_cancel hgn).symm
    _ = n k / Nat.gcd m (n k) * (Nat.gcd m (n k) / p * p) := by rw [Nat.div_mul_cancel hg]
    _ = _ := by ring

/-- Counting `m` coprime to `d` in a window of `d * t` consecutive integers. -/
theorem card_coprime_Ico (d c t : ℕ) :
    #{x ∈ Ico c (c + d * t) | d.Coprime x} = t * d.totient := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hsplit : Ico c (c + d * (t + 1)) = Ico c (c + d * t) ∪ Ico (c + d * t) (c + d * t + d) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1
      ring
    rw [hsplit, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

theorem card_coprime_Icc (d t : ℕ) :
    #{x ∈ Icc 1 (d * t) | d.Coprime x} = t * d.totient := by
  have : Icc 1 (d * t) = Ico 1 (1 + d * t) := by
    ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [this, card_coprime_Ico]

/-- For a finite set `s` of primes with `∏ s ∣ N`, the proportion of `m ∈ [1, N]` that no `p ∈ s`
divides is `∏_{p ∈ s} (1 - 1/p)`. -/
theorem card_avoid_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {N : ℕ} (hN : (∏ p ∈ s, p) ∣ N) :
    (#{m ∈ Icc 1 N | ∀ p ∈ s, ¬ p ∣ m} : ℝ) = N * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  set d := ∏ p ∈ s, p with hd
  have hd0 : 0 < d := Finset.prod_pos (fun p hp => (hs p hp).pos)
  obtain ⟨t, rfl⟩ := hN
  have hfil : ∀ m, (∀ p ∈ s, ¬ p ∣ m) ↔ d.Coprime m := by
    intro m
    rw [hd, Nat.coprime_prod_left_iff]
    exact forall₂_congr fun p hp => ((hs p hp).coprime_iff_not_dvd).symm
  simp_rw [hfil]
  rw [card_coprime_Icc]
  have htot : (d.totient : ℝ) = d * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors d
    have : ((d.totient : ℚ) : ℝ) = ((d * ∏ p ∈ d.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [hq]
    push_cast at this
    exact this
  rw [hd, Nat.primeFactors_prod hs] at htot
  push_cast
  rw [htot, hd]
  ring

/-- The ratio bound for one term. -/
theorem ratio_le_prod (n : ℕ → ℕ) (k : ℕ) {s : Finset ℕ} (hsp : ∀ p ∈ s, p.Prime)
    (hdvd : (∏ p ∈ s, p) ∣ n k) (hk : 0 < n k) (hearly : ∀ p ∈ s, ∃ j < k, n j = n k / p) :
    (phiSeq n k : ℝ) / n k ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  have h1 := phiSeq_le_card_filter n k s
    (fun p hp => ⟨(Finset.dvd_prod_of_mem _ hp).trans hdvd, hearly p hp⟩)
  have h2 := card_avoid_le hsp hdvd
  have hpos : (0 : ℝ) < n k := by exact_mod_cast hk
  rw [div_le_iff₀ hpos]
  have h1' : (phiSeq n k : ℝ) ≤ (#{m ∈ Icc 1 (n k) | ∀ p ∈ s, ¬ p ∣ m} : ℕ) := by
    exact_mod_cast h1
  rw [h2] at h1'
  linarith

/-- Summing the bound over all subsets of a set of primes. -/
theorem sum_powerset_prod (W : Finset ℕ) :
    ∑ t ∈ W.powerset, ∏ p ∈ t, (1 - (p : ℝ)⁻¹) =
      2 ^ #W * ∏ p ∈ W, (1 - ((2 : ℝ) * p)⁻¹) := by
  have h := Finset.prod_add (fun p : ℕ => (1 - (p : ℝ)⁻¹)) (fun _ => (1 : ℝ)) W
  simp only [prod_const_one, mul_one] at h
  rw [← h, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  rw [mul_inv]
  ring

/-- `(3/4)^#W ≤ ∏_{p ∈ W} (1 - 1/(2p))` for a set of primes. -/
theorem pow_le_prod {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime) :
    (3 / 4 : ℝ) ^ #W ≤ ∏ p ∈ W, (1 - ((2 : ℝ) * p)⁻¹) := by
  rw [← prod_const]
  refine prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hW p hp).two_le
  have : ((2 : ℝ) * p)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    linarith
  linarith

/-- `∏_{p < X} (1 - 1/(2p))` is eventually below any `ε > 0`. -/
theorem exists_prod_le (ε : ℝ) (hε : 0 < ε) :
    ∃ X, ∏ p ∈ Nat.primesBelow X, (1 - ((2 : ℝ) * p)⁻¹) ≤ ε := by
  have hns := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)] at hns
  obtain ⟨X, hX⟩ := (hns.eventually_ge_atTop (2 * -Real.log ε)).exists
  refine ⟨X, ?_⟩
  have hsum : ∑ i ∈ range X, Set.indicator {p | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i =
      ∑ p ∈ Nat.primesBelow X, (1 : ℝ) / p := by
    rw [Nat.primesBelow, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    simp [Set.indicator_apply]
  rw [hsum] at hX
  calc ∏ p ∈ Nat.primesBelow X, (1 - ((2 : ℝ) * p)⁻¹)
      ≤ ∏ p ∈ Nat.primesBelow X, Real.exp (-((2 : ℝ) * p)⁻¹) := by
        refine prod_le_prod (fun p hp => ?_) fun p _ => ?_
        · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
          have : ((2 : ℝ) * p)⁻¹ ≤ 1 := by
            rw [inv_le_one₀ (by positivity)]; linarith
          linarith
        · linarith [Real.add_one_le_exp (-((2 : ℝ) * p)⁻¹)]
    _ = Real.exp (-(∑ p ∈ Nat.primesBelow X, (1 : ℝ) / p) / 2) := by
        rw [← Real.exp_sum]
        congr 1
        rw [neg_div, sum_div, ← sum_neg_distrib]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_inv]; ring
    _ ≤ Real.exp (Real.log ε) := by
        apply Real.exp_le_exp.2
        linarith
    _ = ε := Real.exp_log hε

/- The construction. -/

/-- The prime bound of the block with base `b` and index `r`. -/
noncomputable def Xof (b r : ℕ) : ℕ :=
  Classical.choose (exists_prod_le (1 / (((r : ℝ) + 1) * ((b : ℝ) + 1))) (by positivity))

theorem prod_Xof_le (b r : ℕ) :
    ∏ p ∈ Nat.primesBelow (Xof b r), (1 - ((2 : ℝ) * p)⁻¹) ≤
      1 / (((r : ℝ) + 1) * ((b : ℝ) + 1)) :=
  Classical.choose_spec (exists_prod_le _ (by positivity))

/-- The block bases: `B 0 = 1`, `B (r + 1) = B r * ∏_{p < X r} p + 1`. -/
noncomputable def B : ℕ → ℕ
  | 0 => 1
  | r + 1 => B r * ∏ p ∈ Nat.primesBelow (Xof (B r) r), p + 1

/-- The primes of block `r`. -/
noncomputable def W (r : ℕ) : Finset ℕ := Nat.primesBelow (Xof (B r) r)

theorem B_succ (r : ℕ) : B (r + 1) = B r * ∏ p ∈ W r, p + 1 := rfl

theorem W_prime {r p : ℕ} (hp : p ∈ W r) : p.Prime := Nat.prime_of_mem_primesBelow hp

theorem prod_W_le (r : ℕ) :
    ∏ p ∈ W r, (1 - ((2 : ℝ) * p)⁻¹) ≤ 1 / (((r : ℝ) + 1) * ((B r : ℝ) + 1)) :=
  prod_Xof_le _ _

theorem prod_primes_pos {s : Finset ℕ} (h : ∀ p ∈ s, p.Prime) : 0 < ∏ p ∈ s, p :=
  prod_pos fun p hp => (h p hp).pos

theorem B_pos (r : ℕ) : 0 < B r := by
  induction r with
  | zero => simp [B]
  | succ r ih => rw [B_succ]; omega

theorem B_lt_succ (r : ℕ) : B r < B (r + 1) := by
  rw [B_succ]
  have := prod_primes_pos (fun p (hp : p ∈ W r) => W_prime hp)
  nlinarith [B_pos r]

theorem B_strictMono : StrictMono B := strictMono_nat_of_lt_succ B_lt_succ

/-- `x` lies in block `r`: `x = B r * ∏ s` for a set `s` of primes of block `r`. -/
def InBlock (r x : ℕ) : Prop := ∃ s ⊆ W r, x = B r * ∏ p ∈ s, p

/-- The set `A`, the union of the blocks. -/
def InA (x : ℕ) : Prop := ∃ r, InBlock r x

theorem InBlock.bounds {r x : ℕ} (h : InBlock r x) : B r ≤ x ∧ x < B (r + 1) := by
  obtain ⟨s, hs, rfl⟩ := h
  have h1 : 0 < ∏ p ∈ s, p := prod_primes_pos fun p hp => W_prime (hs hp)
  have h2 : ∏ p ∈ s, p ≤ ∏ p ∈ W r, p :=
    Nat.le_of_dvd (prod_primes_pos fun p hp => W_prime hp) (prod_dvd_prod_of_subset s (W r) _ hs)
  rw [B_succ]
  constructor
  · nlinarith
  · nlinarith [B_pos r]

theorem InBlock.unique {r j x : ℕ} (hj : InBlock j x) (h1 : B r ≤ x) (h2 : x < B (r + 1)) :
    j = r := by
  obtain ⟨a, b⟩ := hj.bounds
  have : j < r + 1 := B_strictMono.lt_iff_lt.1 (lt_of_le_of_lt a h2)
  have : r < j + 1 := B_strictMono.lt_iff_lt.1 (lt_of_le_of_lt h1 b)
  omega

theorem InBlock.factor {r x : ℕ} (h : InBlock r x) :
    (x / B r).primeFactors ⊆ W r ∧ x = B r * ∏ p ∈ (x / B r).primeFactors, p := by
  obtain ⟨s, hs, rfl⟩ := h
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => W_prime (hs hp)
  rw [Nat.mul_div_cancel_left _ (B_pos r), Nat.primeFactors_prod hsp]
  exact ⟨hs, rfl⟩

theorem infinite_A : (Set.ofPred InA).Infinite :=
  Set.infinite_of_injective_forall_mem B_strictMono.injective
    fun r => (⟨r, ∅, empty_subset _, by simp⟩ : InA (B r))

open Classical in
/-- The sequence: `A` in increasing order. -/
noncomputable def seq : ℕ → ℕ := Nat.nth InA

theorem seq_strictMono : StrictMono seq := Nat.nth_strictMono infinite_A

theorem seq_mem (k : ℕ) : InA (seq k) := Nat.nth_mem_of_infinite infinite_A k

theorem seq_pos (k : ℕ) : 0 < seq k := by
  obtain ⟨r, s, hs, h⟩ := seq_mem k
  rw [h]
  exact Nat.mul_pos (B_pos r) (prod_primes_pos fun p hp => W_prime (hs hp))

/-- The ratio bound for a term in block `r`. -/
theorem ratio_le_block {r k : ℕ} (hk : InBlock r (seq k)) :
    (phiSeq seq k : ℝ) / seq k ≤ ∏ p ∈ (seq k / B r).primeFactors, (1 - (p : ℝ)⁻¹) := by
  obtain ⟨s, hs, hx⟩ := hk
  have hsp : ∀ p ∈ s, p.Prime := fun p hp => W_prime (hs hp)
  have hq : seq k / B r = ∏ p ∈ s, p := by rw [hx, Nat.mul_div_cancel_left _ (B_pos r)]
  rw [hq, Nat.primeFactors_prod hsp]
  refine ratio_le_prod seq k hsp (by rw [hx]; exact Dvd.intro_left _ rfl) (seq_pos k) ?_
  intro p hp
  have hp0 : 0 < p := (hsp p hp).pos
  have hy : seq k / p = B r * ∏ q ∈ s.erase p, q := by
    have hm : p * ∏ q ∈ s.erase p, q = ∏ q ∈ s, q := Finset.mul_prod_erase s (fun q : ℕ => q) hp
    rw [hx, ← hm, show B r * (p * ∏ q ∈ s.erase p, q) = p * (B r * ∏ q ∈ s.erase p, q) by ring,
      Nat.mul_div_cancel_left _ hp0]
  have hyA : InA (seq k / p) := ⟨r, s.erase p, (erase_subset _ _).trans hs, hy⟩
  have hlt : seq k / p < seq k := Nat.div_lt_self (seq_pos k) (hsp p hp).one_lt
  classical
  refine ⟨Nat.count InA (seq k / p), ?_, ?_⟩
  · have := Nat.count_strict_mono hyA hlt
    rwa [seq, Nat.count_nth_of_infinite infinite_A] at this
  · exact Nat.nth_count hyA

open Classical in
/-- The index of the first term `≥ B r`. -/
noncomputable def c (r : ℕ) : ℕ := Nat.count InA (B r)

theorem inBlock_of_index {r k : ℕ} (h1 : c r ≤ k) (h2 : k < c (r + 1)) : InBlock r (seq k) := by
  classical
  obtain ⟨j, hj⟩ := seq_mem k
  have a : B r ≤ seq k := (Nat.count_le_iff_le_nth infinite_A).1 h1
  have b : seq k < B (r + 1) := (Nat.lt_nth_iff_count_lt infinite_A).1 h2
  rwa [hj.unique a b] at hj

theorem one_sub_inv_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  linarith

theorem block_sum_le (r : ℕ) :
    ∑ k ∈ Ico (c r) (c (r + 1)), (phiSeq seq k : ℝ) / seq k ≤
      ∑ t ∈ (W r).powerset, ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
  have hblock : ∀ k ∈ Ico (c r) (c (r + 1)), InBlock r (seq k) := fun k hk => by
    rw [mem_Ico] at hk; exact inBlock_of_index hk.1 hk.2
  calc ∑ k ∈ Ico (c r) (c (r + 1)), (phiSeq seq k : ℝ) / seq k
      ≤ ∑ k ∈ Ico (c r) (c (r + 1)), ∏ p ∈ (seq k / B r).primeFactors, (1 - (p : ℝ)⁻¹) :=
        sum_le_sum fun k hk => ratio_le_block (hblock k hk)
    _ = ∑ t ∈ (Ico (c r) (c (r + 1))).image (fun k => (seq k / B r).primeFactors),
          ∏ p ∈ t, (1 - (p : ℝ)⁻¹) := by
        rw [sum_image]
        intro k hk k' hk' he
        apply seq_strictMono.injective
        have e1 := (hblock k hk).factor.2
        have e2 := (hblock k' hk').factor.2
        have he' : (seq k / B r).primeFactors = (seq k' / B r).primeFactors := he
        rw [e1, e2, he']
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro t ht
          obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
          exact mem_powerset.2 (hblock k hk).factor.1
        · intro t ht _
          exact prod_nonneg fun p hp => one_sub_inv_nonneg (W_prime ((mem_powerset.1 ht) hp))

theorem two_pow_le_c (r : ℕ) : 2 ^ #(W r) ≤ c (r + 1) := by
  classical
  unfold c
  rw [Nat.count_eq_card_filter_range]
  have hinj : Set.InjOn (fun t : Finset ℕ => B r * ∏ p ∈ t, p)
      ((W r).powerset : Set (Finset ℕ)) := by
    intro t ht t' ht' he
    have h1 : ∏ p ∈ t, p = ∏ p ∈ t', p := Nat.eq_of_mul_eq_mul_left (B_pos r) he
    have hp : ∀ p ∈ t, p.Prime := fun p hp => W_prime ((mem_powerset.1 ht) hp)
    have hp' : ∀ p ∈ t', p.Prime := fun p hp => W_prime ((mem_powerset.1 ht') hp)
    rw [← Nat.primeFactors_prod hp, ← Nat.primeFactors_prod hp', h1]
  calc 2 ^ #(W r) = #((W r).powerset) := (card_powerset _).symm
    _ = #((W r).powerset.image fun t => B r * ∏ p ∈ t, p) := (card_image_of_injOn hinj).symm
    _ ≤ _ := by
      apply card_le_card
      intro x hx
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hx
      have hb : InBlock r (B r * ∏ p ∈ t, p) := ⟨t, mem_powerset.1 ht, rfl⟩
      rw [mem_filter, mem_range]
      exact ⟨hb.bounds.2, ⟨r, hb⟩⟩

theorem ratio_nonneg (k : ℕ) : 0 ≤ (phiSeq seq k : ℝ) / seq k := by positivity

theorem ratio_le_one (k : ℕ) : (phiSeq seq k : ℝ) / seq k ≤ 1 := by
  have hpos : (0 : ℝ) < seq k := by exact_mod_cast seq_pos k
  rw [div_le_one hpos]
  have : phiSeq seq k ≤ seq k := by
    unfold phiSeq
    calc _ ≤ #(Icc 1 (seq k)) := card_filter_le _ _
      _ = seq k := by simp
  exact_mod_cast this

/-- `(r + 1) (B r + 1) ≤ 2 ^ #(W r)`. -/
theorem M_le_two_pow (r : ℕ) : ((r : ℝ) + 1) * ((B r : ℝ) + 1) ≤ 2 ^ #(W r) := by
  set w := #(W r)
  have hP := prod_W_le r
  have hP34 : (3 / 4 : ℝ) ^ w ≤ ∏ p ∈ W r, (1 - ((2 : ℝ) * p)⁻¹) := pow_le_prod fun p hp => W_prime hp
  have hMpos : (0 : ℝ) < ((r : ℝ) + 1) * ((B r : ℝ) + 1) := by positivity
  have h1 : (3 / 4 : ℝ) ^ w * (((r : ℝ) + 1) * ((B r : ℝ) + 1)) ≤ 1 := by
    rw [← le_div_iff₀ hMpos]; linarith
  have h2 : (4 / 3 : ℝ) ^ w * (3 / 4 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
  have h3 : (4 / 3 : ℝ) ^ w ≤ 2 ^ w := pow_le_pow_left₀ (by norm_num) (by norm_num) w
  have h4 : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ w := by positivity
  calc ((r : ℝ) + 1) * ((B r : ℝ) + 1)
      = (4 / 3 : ℝ) ^ w * ((3 / 4 : ℝ) ^ w * (((r : ℝ) + 1) * ((B r : ℝ) + 1))) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ (4 / 3 : ℝ) ^ w * 1 := mul_le_mul_of_nonneg_left h1 h4
    _ ≤ 2 ^ w := by rw [mul_one]; exact h3

theorem r_le_c (r : ℕ) : r + 1 ≤ c (r + 1) := by
  have h1 := M_le_two_pow r
  have h2 : ((2 : ℝ) ^ #(W r)) ≤ c (r + 1) := by exact_mod_cast two_pow_le_c r
  have h3 : ((r : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((B r : ℝ) + 1) := by
    nlinarith [(B r).cast_nonneg (α := ℝ)]
  exact_mod_cast h3.trans (h1.trans h2)

/-- The average up to the end of block `r` is at most `2 / (r + 1)`. -/
theorem phiAvg_c_le (r : ℕ) : phiAvg seq (c (r + 1)) ≤ 2 / ((r : ℝ) + 1) := by
  set w := #(W r)
  set P := ∏ p ∈ W r, (1 - ((2 : ℝ) * p)⁻¹)
  have hP := prod_W_le r
  have hP0 : 0 ≤ P := prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (W_prime hp).two_le
    have : ((2 : ℝ) * p)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
    linarith
  have hM := M_le_two_pow r
  have hN : (2 : ℝ) ^ w ≤ c (r + 1) := by exact_mod_cast two_pow_le_c r
  have hmono : c r ≤ c (r + 1) := by
    classical
    exact Nat.count_monotone _ (B_lt_succ r).le
  have hsplit := sum_range_add_sum_Ico (fun k => (phiSeq seq k : ℝ) / seq k) hmono
  have h1 : ∑ k ∈ range (c r), (phiSeq seq k : ℝ) / seq k ≤ B r := by
    calc _ ≤ ∑ k ∈ range (c r), (1 : ℝ) := sum_le_sum fun k _ => ratio_le_one k
      _ = c r := by simp
      _ ≤ B r := by
        have : c r ≤ B r := by classical unfold c; exact Nat.count_le _
        exact_mod_cast this
  have h2 := block_sum_le r
  rw [sum_powerset_prod] at h2
  have hPr : P * (((r : ℝ) + 1) * ((B r : ℝ) + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact hP
  have hBr : (B r : ℝ) * ((r : ℝ) + 1) ≤ 2 ^ w := by nlinarith
  have hPw : 2 ^ w * P * ((r : ℝ) + 1) ≤ 2 ^ w := by
    have : P * ((r : ℝ) + 1) ≤ 1 := by nlinarith [(B r).cast_nonneg (α := ℝ)]
    have h2w : (0 : ℝ) ≤ 2 ^ w := by positivity
    nlinarith
  unfold phiAvg
  rw [← hsplit]
  have hcpos : (0 : ℝ) < c (r + 1) := lt_of_lt_of_le (by positivity) hN
  rw [div_le_div_iff₀ hcpos (by positivity)]
  nlinarith

/-- **Cassels.** There is a sequence whose averages have `liminf` equal to `0`. -/
theorem liminf_eq_zero : type_of% @_root_.Erdos1000.erdos_1000.variants.liminf_eq_zero := by
  refine ⟨seq, seq_strictMono, seq_pos 0, ?_⟩
  have h0 : ∀ N, 0 ≤ phiAvg seq N := fun N =>
    div_nonneg (sum_nonneg fun k _ => ratio_nonneg k) (Nat.cast_nonneg _)
  have h1 : ∀ N, phiAvg seq N ≤ 1 := by
    intro N
    unfold phiAvg
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [div_le_one (by exact_mod_cast hN)]
      calc _ ≤ ∑ k ∈ range N, (1 : ℝ) := sum_le_sum fun k _ => ratio_le_one k
        _ = N := by simp
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine liminf_le_of_frequently_le ?_ ⟨0, eventually_map.2 (Eventually.of_forall h0)⟩
    rw [frequently_atTop]
    intro M
    obtain ⟨r, hr⟩ := exists_nat_gt (max (M : ℝ) (2 / ε))
    refine ⟨c (r + 1), ?_, ?_⟩
    · have := r_le_c r
      have : (M : ℝ) < r := lt_of_le_of_lt (le_max_left _ _) hr
      have : M < r := by exact_mod_cast this
      omega
    · refine (phiAvg_c_le r).trans ?_
      have h2 : 2 / ε < r := lt_of_le_of_lt (le_max_right _ _) hr
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at h2
      nlinarith
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop h1) (Eventually.of_forall h0)

end ErdosSwarm.Erdos1000Liminf
