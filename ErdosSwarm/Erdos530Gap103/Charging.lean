import ErdosSwarm.Erdos530Gap103.Data

/-!
# The charging lemmas of §3 for the 102/103 upper bound in Erdős #530

Lemmas 5 and 6 of the list in `ErdosSwarm/Erdos530Gap103/Assembly.lean` (§3 of
`experiments/erdos530/upper-new-cover/NOTES.md`, row `R = 32`). Both are unconditional; they
are inputs of `visible_gap_103` (`Main.lean`), not themselves bounds on `ℓ(N)`.

## `missing_energy`

For a Sidon set `S ⊆ [1, M]`,

`2 Q + ∑_{a, a' ∈ S} W(u_a − u_a') ≤ M/32 + |S| W(0)`,

where `Q` is the kernel weight of the positive integers up to `M` that are not differences
of `S`.

Proof. By Sidon uniqueness the ordered pairs `a' < a` of `S` correspond one to one to the
differences of `S`, so the double sum is `|S| W(0)` plus twice the kernel weight of the
differences, and the left side is `|S| W(0) + 2 ∑_{d = 1}^{M} W(32 d/M)`. Each of the two
tents of `W` is `max(0, 1 − d t)` at `d`, and `∑_{d = 1}^{n} max(0, 1 − d t) ≤ 1/(2t)`:
while `n t ≤ 1` the sum is `n − t n(n+1)/2`, and `1/(2t)` minus this is
`((1 − n t)² + n t²)/(2t)`; later terms vanish. So `∑_{d = 1}^{M} W(32 d/M) ≤ M/64`.

## `second_occurrence`

For `S ⊆ [1, M]`, outsiders `B ⊆ [1, M] \ S`, and a set `P ⊆ B × S` of incidences whose
lengths `|x − a|` are not differences of `S` and in which two distinct incidences of equal
length are `(x, a)` and `(g_x(a), g_x(x))`,

`∑_{x ∈ B} ∑_{a ∈ S} (z(u_a − u_x) − v(u_a − u_x) ψ(u_{g_x(a)})) ≤
  Q + c |B| (|B| − ∑_{y ∈ B} ψ(u_y)) + W(0) |(B × S) \ P|`.

Proof. An incidence outside `P` costs at most `z ≤ W ≤ W(0)`. Group `P` by length `d`. A
class has one or two elements, because a second incidence of the same length is determined
by the first. A class of one costs at most `z(d) ≤ W(d)`. In a class `{(x, a), (y, b)}`,
`y = g_x(a)` and `x = g_y(b)`, so its cost is
`2 z(d) − v(d) ψ(u_y) − v(d) ψ(u_x) = W(d) + v(d)(1 − ψ(u_y)) + v(d)(1 − ψ(u_x))`, at most
`W(d)` plus the charges `c (1 − ψ(u_y))` on `(x, a)` and `c (1 − ψ(u_x))` on `(y, b)`
(`0 ≤ v ≤ c`, `ψ ≤ 1`). The lengths of `P` are not differences of `S` and lie in `[1, M]`,
so the `W(d)` sum to at most `Q`. For a fixed `x` the charged points `g_x(a)` are distinct
points of `B` (`g_x` is injective), so the charges on the row of `x` sum to at most
`∑_{y ∈ B} c (1 − ψ(u_y))`, and there are `|B|` rows. The hypothesis `0 < M` is not used.
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap

/-- The right-endpoint sum of a tent while its last term is nonnegative. -/
private theorem tent_sum_closed (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : (n : ℝ) * t ≤ 1) :
    ∑ d ∈ Icc 1 n, max 0 (1 - (d : ℝ) * t) = n - t * (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn
    have hn' : (n : ℝ) * t ≤ 1 := by nlinarith
    rw [sum_Icc_succ_top (by omega), ih hn', max_eq_right (by push_cast; linarith)]
    push_cast
    ring

/-- The right-endpoint sum of the tent `max(0, 1 − y t)` is at most its integral `1/(2t)`
over the positive axis. -/
private theorem tent_sum_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∑ d ∈ Icc 1 n, max 0 (1 - (d : ℝ) * t) ≤ 1 / (2 * t) := by
  induction n with
  | zero => simpa using ht.le
  | succ n ih =>
    by_cases h : ((n + 1 : ℕ) : ℝ) * t ≤ 1
    · rw [tent_sum_closed t ht.le (n + 1) h, le_div_iff₀ (by positivity)]
      push_cast
      have h0 : (0 : ℝ) ≤ n + 1 := by positivity
      nlinarith [sq_nonneg (1 - ((n : ℝ) + 1) * t), mul_nonneg h0 (sq_nonneg t)]
    · rw [sum_Icc_succ_top (by omega), max_eq_left (by linarith), add_zero]
      exact ih

private theorem kernel_neg (y : ℝ) : kernel (-y) = kernel y := by
  unfold kernel
  rw [abs_neg]

/-- The right-endpoint sum of the kernel at step `32/M` is at most `(M/32)·∫₀^∞ W = M/64`. -/
private theorem kernel_sum_le {M : ℕ} (hM : 0 < M) :
    ∑ d ∈ Icc 1 M, kernel (32 * (d : ℝ) / M) ≤ (M : ℝ) / 64 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := tent_sum_le (32 / (7 * M)) (by positivity) M
  have h2 := tent_sum_le (768 / M) (by positivity) M
  have key : ∀ d ∈ Icc 1 M, kernel (32 * (d : ℝ) / M) =
      17 / 175 * max 0 (1 - (d : ℝ) * (32 / (7 * M))) +
        192 / 25 * max 0 (1 - (d : ℝ) * (768 / M)) := by
    intro d _
    have habs : |32 * (d : ℝ) / M| = 32 * (d : ℝ) / M := abs_of_nonneg (by positivity)
    have e1 : 32 * (d : ℝ) / M / 7 = (d : ℝ) * (32 / (7 * M)) := by
      field_simp
    have e2 : 24 * (32 * (d : ℝ) / M) = (d : ℝ) * (768 / M) := by
      field_simp
      ring
    unfold kernel
    rw [habs, e1, e2]
    ring
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum]
  have e1 : 1 / (2 * (32 / (7 * (M : ℝ)))) = 7 * M / 64 := by
    field_simp
    ring
  have e2 : 1 / (2 * (768 / (M : ℝ))) = M / 1536 := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- 6. §3 of the note, the energy bound `2Q/(τ²M) ≤ R − 𝓔_W(ν) + |S| W(0)/(τ²M)` multiplied
by `τ²M = M/1024`. By Sidon uniqueness the double sum is `|S| W(0)` plus twice the kernel
weight of the differences of `S`, and the right-endpoint sum of the decreasing kernel gives
`∑_{d ≥ 1} W(32 d/M) ≤ (M/32)·∫₀^∞ W = M/64`. -/
theorem missing_energy {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missingWeight M S + ∑ a ∈ S, ∑ a' ∈ S, kernel (coord M a - coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  set g : ℕ → ℝ := fun d => kernel (32 * (d : ℝ) / M) with hg
  set f : ℕ × ℕ → ℝ := fun p => kernel (coord M p.1 - coord M p.2) with hf
  -- the kernel at a coordinate difference, in either order
  have hval : ∀ a a' : ℕ, a' ≤ a →
      kernel (coord M a - coord M a') = g (a - a') ∧
        kernel (coord M a' - coord M a) = g (a - a') := by
    intro a a' h
    have e : coord M (a : ℤ) - coord M (a' : ℤ) = 32 * ((a - a' : ℕ) : ℝ) / M := by
      unfold coord
      push_cast [Nat.cast_sub h]
      ring
    have e' : coord M (a' : ℤ) - coord M (a : ℤ) = -(32 * ((a - a' : ℕ) : ℝ) / M) := by
      rw [← e]
      ring
    exact ⟨by rw [e], by rw [e', kernel_neg]⟩
  -- the differences of `S` and the ordered pairs `a' < a`
  have hpairs : ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), g (p.1 - p.2) =
      ∑ d ∈ (Icc 1 M).filter
        (fun d => ¬ ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d), g d := by
    refine sum_nbij (fun p => p.1 - p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have hle := (mem_Icc.mp (hS h1)).2
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, fun h => ?_⟩
      exact h p.1 h1 p.2 h2 (by omega)
    · intro p hp q hq hpq
      rw [mem_coe] at hp hq
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      obtain ⟨hq, hlt'⟩ := mem_filter.mp hq
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      obtain ⟨hq1, hq2⟩ := mem_product.mp hq
      have hpq' : p.1 - p.2 = q.1 - q.2 := hpq
      rcases hsid p.1 (mem_coe.mpr hp1) q.1 (mem_coe.mpr hq1) q.2 (mem_coe.mpr hq2)
        p.2 (mem_coe.mpr hp2) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2.symm
      · omega
    · intro d hd
      rw [mem_coe] at hd
      obtain ⟨hd, hne⟩ := mem_filter.mp hd
      have hd1 := (mem_Icc.mp hd).1
      push Not at hne
      obtain ⟨a, ha, a', ha', hdiff⟩ := hne
      rcases lt_or_ge a' a with h | h
      · exact ⟨(a, a'), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha'⟩, h⟩),
          by simp only; omega⟩
      · exact ⟨(a', a), mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha', ha⟩, by omega⟩),
          by simp only; omega⟩
  have hQ : missingWeight M S + ∑ d ∈ (Icc 1 M).filter
      (fun d => ¬ ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d), g d =
        ∑ d ∈ Icc 1 M, g d := by
    unfold missingWeight
    exact sum_filter_add_sum_filter_not _ _ _
  -- split the double sum into `a' < a`, `a < a'` and the diagonal
  have h1 := sum_filter_add_sum_filter_not (S ×ˢ S) (fun p : ℕ × ℕ => p.2 < p.1) f
  have h2 := sum_filter_add_sum_filter_not ((S ×ˢ S).filter (fun p : ℕ × ℕ => ¬ p.2 < p.1))
    (fun p : ℕ × ℕ => p.1 < p.2) f
  have hA : ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), f p =
      ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), g (p.1 - p.2) :=
    sum_congr rfl fun p hp => (hval p.1 p.2 (mem_filter.mp hp).2.le).1
  have hB : ∑ p ∈ ((S ×ˢ S).filter (fun p : ℕ × ℕ => ¬ p.2 < p.1)).filter
      (fun p : ℕ × ℕ => p.1 < p.2), f p =
        ∑ p ∈ (S ×ˢ S).filter (fun p => p.2 < p.1), g (p.1 - p.2) := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hlt⟩
    · intro p hp
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩,
        by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩, hlt⟩
    · intro p hp
      exact (hval p.2 p.1 (mem_filter.mp hp).2.le).2
  have hC : ∑ p ∈ ((S ×ˢ S).filter (fun p : ℕ × ℕ => ¬ p.2 < p.1)).filter
      (fun p : ℕ × ℕ => ¬ p.1 < p.2), f p = S.card * kernel 0 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_nbij' (fun p => p.1) (fun a => (a, a)) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro a ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, lt_irrefl a⟩,
        lt_irrefl a⟩
    · intro p hp
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      have hlt' := (mem_filter.mp hp).2
      exact Prod.ext rfl (by simp only; omega)
    · intro p hp
      obtain ⟨hp, hlt⟩ := mem_filter.mp hp
      have hlt' := (mem_filter.mp hp).2
      have heq : p.1 = p.2 := by omega
      simp only [hf, heq, sub_self]
  have hsum := kernel_sum_le hM
  rw [← sum_product' S S fun a a' => kernel (coord M a - coord M a')]
  change 2 * missingWeight M S + ∑ p ∈ S ×ˢ S, f p ≤ _
  linarith

/-! ## The second occurrence -/

private theorem kernel_le_zero (y : ℝ) : kernel y ≤ kernel 0 := by
  have h1 : max 0 (1 - |y| / 7) ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg y])
  have h2 : max 0 (1 - 24 * |y|) ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg y])
  have h0 : kernel 0 = 17 / 25 / 7 + 8 / 25 * 24 := by norm_num [kernel]
  rw [h0]
  unfold kernel
  linarith only [h1, h2]

private theorem vCharge_nonneg (y : ℝ) : 0 ≤ vCharge y :=
  le_min (by linarith only [kernel_nonneg y]) (by norm_num [cCharge])

private theorem vCharge_le (y : ℝ) : vCharge y ≤ cCharge := min_le_right _ _

private theorem zScore_le_kernel (y : ℝ) : zScore y ≤ kernel y := by
  unfold zScore
  linarith only [show vCharge y ≤ kernel y / 2 from min_le_left _ _]

/-- The kernel at the coordinate difference of an incidence depends only on its length. -/
private theorem kernel_coord_sub (M : ℕ) (a x : ℕ) :
    kernel (coord M a - coord M x) = kernel (32 * (((x : ℤ) - a).natAbs : ℝ) / M) := by
  have e : coord M (a : ℤ) - coord M (x : ℤ) = 32 * ((a : ℝ) - x) / M := by
    unfold coord
    push_cast
    ring
  have habs : (((x : ℤ) - a).natAbs : ℝ) = |(a : ℝ) - x| := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_sub_comm]
    push_cast
    rfl
  have h : |32 * ((a : ℝ) - x) / M| = |32 * |(a : ℝ) - x| / M| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_abs]
  unfold kernel
  rw [e, habs, h]

private theorem iso_injective (g : Bool × ℤ) : Function.Injective (iso g) := by
  intro z z' h
  unfold iso at h
  split_ifs at h <;> omega

/-- The cost of the incidence `p = (x, a)`. -/
private noncomputable def cost (M : ℕ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) : ℝ :=
  zScore (coord M p.2 - coord M p.1) -
    vCharge (coord M p.2 - coord M p.1) * psi (coord M (iso (g p.1) p.2))

/-- The charge `c (1 − ψ(u_y))` put on the incidence `(x, a)` when `y = g_x(a)` is a point
of `B`. -/
private noncomputable def partnerCharge (M : ℕ) (g : ℕ → Bool × ℤ) (B : Finset ℕ)
    (p : ℕ × ℕ) : ℝ :=
  if ∃ y ∈ B, (y : ℤ) = iso (g p.1) p.2 then
    cCharge * (1 - psi (coord M (iso (g p.1) p.2))) else 0

private theorem partnerCharge_nonneg (M : ℕ) (g : ℕ → Bool × ℤ) (B : Finset ℕ) (p : ℕ × ℕ) :
    0 ≤ partnerCharge M g B p := by
  unfold partnerCharge
  split_ifs
  · exact mul_nonneg (by norm_num [cCharge]) (sub_nonneg.mpr (psi_le_one _))
  · exact le_rfl

/-- An incidence costs at most the kernel at its length. -/
private theorem cost_le_kernel (M : ℕ) (g : ℕ → Bool × ℤ) (p : ℕ × ℕ) :
    cost M g p ≤ kernel (32 * (((p.1 : ℤ) - p.2).natAbs : ℝ) / M) := by
  rw [← kernel_coord_sub]
  unfold cost
  linarith only [zScore_le_kernel (coord M p.2 - coord M p.1),
    mul_nonneg (vCharge_nonneg (coord M p.2 - coord M p.1))
      (psi_nonneg (coord M (iso (g p.1) p.2)))]

/-- An incidence whose partner's outsider is in `B` costs at most half the kernel at its
length plus the partner charge. -/
private theorem cost_le_half (M : ℕ) (g : ℕ → Bool × ℤ) (B : Finset ℕ) (p : ℕ × ℕ)
    (h : ∃ y ∈ B, (y : ℤ) = iso (g p.1) p.2) :
    cost M g p ≤ kernel (32 * (((p.1 : ℤ) - p.2).natAbs : ℝ) / M) / 2 +
      partnerCharge M g B p := by
  rw [← kernel_coord_sub]
  unfold cost partnerCharge zScore
  rw [if_pos h]
  have h1 := mul_le_mul_of_nonneg_right (vCharge_le (coord M p.2 - coord M p.1))
    (sub_nonneg.mpr (psi_le_one (coord M (iso (g p.1) p.2))))
  linarith only [h1]

/-- For a fixed outsider `x` the partner charges are carried by distinct points of `B`. -/
private theorem partnerCharge_row (M : ℕ) (g : ℕ → Bool × ℤ) (B S : Finset ℕ) (x : ℕ) :
    ∑ a ∈ S, partnerCharge M g B (x, a) ≤ ∑ y ∈ B, cCharge * (1 - psi (coord M y)) := by
  classical
  unfold partnerCharge
  rw [← sum_filter]
  have hcongr : ∀ a ∈ S.filter (fun a : ℕ => ∃ y ∈ B, (y : ℤ) = iso (g x) a),
      cCharge * (1 - psi (coord M (iso (g x) a))) =
        cCharge * (1 - psi (coord M ((iso (g x) a).toNat : ℤ))) := by
    intro a ha
    obtain ⟨y, -, hy⟩ := (mem_filter.mp ha).2
    rw [Int.toNat_of_nonneg (by omega)]
  rw [sum_congr rfl hcongr,
    ← sum_image (f := fun y : ℕ => cCharge * (1 - psi (coord M (y : ℤ))))
      (g := fun a : ℕ => (iso (g x) a).toNat)]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ =>
      mul_nonneg (by norm_num [cCharge]) (sub_nonneg.mpr (psi_le_one _))
    intro y hy
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
    obtain ⟨y, hyB, hy⟩ := (mem_filter.mp ha).2
    have : (iso (g x) a).toNat = y := by omega
    rw [this]
    exact hyB
  · intro a ha a' ha' h
    obtain ⟨y, -, hy⟩ := (mem_filter.mp ha).2
    obtain ⟨y', -, hy'⟩ := (mem_filter.mp ha').2
    have h' : (iso (g x) a).toNat = (iso (g x) a').toNat := h
    have : iso (g x) a = iso (g x) a' := by omega
    exact_mod_cast iso_injective (g x) this

/-- 5. §3 of the note, the second occurrence. No graph and no Sidon hypothesis: only the
two conclusions of the incidence lemma. An incidence outside `P` costs at most `W(0)`. In
`P` a length occurs once (cost `z ≤ W`, paid by `Q`) or twice (cost `W + 2v`: `W` paid by
`Q`, and `v − vψ(u_y) ≤ c(1 − ψ(u_y))` at each of the two incidences, where `y = g_x(a)` is
the partner's outsider). For fixed `x` the partners are distinct points of `B`, since `g_x`
is injective. -/
theorem second_occurrence {M : ℕ} {S B : Finset ℕ} {P : Finset (ℕ × ℕ)} {g : ℕ → Bool × ℤ}
    (hM : 0 < M) (hS : S ⊆ host M) (hB : B ⊆ host M \ S) (hP : P ⊆ B ×ˢ S)
    (hD : ∀ p ∈ P, ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ ((p.1 : ℤ) - p.2).natAbs)
    (hg : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' →
      ((p.1 : ℤ) - p.2).natAbs = ((p'.1 : ℤ) - p'.2).natAbs →
        (p'.1 : ℤ) = iso (g p.1) p.2 ∧ (p'.2 : ℤ) = iso (g p.1) p.1) :
    ∑ x ∈ B, ∑ a ∈ S, (zScore (coord M a - coord M x) -
        vCharge (coord M a - coord M x) * psi (coord M (iso (g x) a))) ≤
      missingWeight M S + cCharge * B.card * (B.card - ∑ y ∈ B, psi (coord M y)) +
        kernel 0 * ((B ×ˢ S) \ P).card := by
  classical
  -- `hM` is in the plan's statement but is not needed
  have _ := hM
  set len : ℕ × ℕ → ℕ := fun p => ((p.1 : ℤ) - p.2).natAbs with hlen
  set W : ℕ → ℝ := fun d => kernel (32 * (d : ℝ) / M) with hW
  -- incidences outside `P`
  have hout : ∑ p ∈ (B ×ˢ S) \ P, cost M g p ≤ kernel 0 * ((B ×ˢ S) \ P).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => (cost_le_kernel M g p).trans (kernel_le_zero _)
  -- incidences in `P`, one length at a time
  have hfibre : ∀ d ∈ P.image len,
      ∑ p ∈ P.filter (fun p => len p = d), cost M g p ≤
        W d + ∑ p ∈ P.filter (fun p => len p = d), partnerCharge M g B p := by
    intro d hd
    obtain ⟨p, hp, hpd⟩ := mem_image.mp hd
    by_cases h : ∃ p' ∈ P, p' ≠ p ∧ len p' = d
    · obtain ⟨p', hp', hne, hpd'⟩ := h
      have h12 := hg p hp p' hp' hne.symm (hpd.trans hpd'.symm)
      have h21 := hg p' hp' p hp hne (hpd'.trans hpd.symm)
      have hfib : P.filter (fun q => len q = d) = {p, p'} := by
        ext q
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hq, hqd⟩
          by_contra hcon
          rw [not_or] at hcon
          have h1 := hg p hp q hq (Ne.symm hcon.1) (hpd.trans hqd.symm)
          exact hcon.2 (Prod.ext (by exact_mod_cast h1.1.trans h12.1.symm)
            (by exact_mod_cast h1.2.trans h12.2.symm))
        · rintro (rfl | rfl)
          · exact ⟨hp, hpd⟩
          · exact ⟨hp', hpd'⟩
      rw [hfib, sum_pair hne.symm, sum_pair hne.symm]
      have c1 := cost_le_half M g B p ⟨p'.1, (mem_product.mp (hP hp')).1, h12.1⟩
      have c2 := cost_le_half M g B p' ⟨p.1, (mem_product.mp (hP hp)).1, h21.1⟩
      have e1 : kernel (32 * (((p.1 : ℤ) - p.2).natAbs : ℝ) / M) = W d := by
        rw [hW, ← hpd]
      have e2 : kernel (32 * (((p'.1 : ℤ) - p'.2).natAbs : ℝ) / M) = W d := by
        rw [hW, ← hpd']
      rw [e1] at c1
      rw [e2] at c2
      linarith only [c1, c2]
    · have hfib : P.filter (fun q => len q = d) = {p} := by
        ext q
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hq, hqd⟩
          by_contra hcon
          exact h ⟨q, hq, hcon, hqd⟩
        · rintro rfl
          exact ⟨hp, hpd⟩
      rw [hfib, sum_singleton, sum_singleton]
      have c1 := cost_le_kernel M g p
      have e1 : kernel (32 * (((p.1 : ℤ) - p.2).natAbs : ℝ) / M) = W d := by
        rw [hW, ← hpd]
      rw [e1] at c1
      linarith only [c1, partnerCharge_nonneg M g B p]
  have hin : ∑ p ∈ P, cost M g p ≤
      ∑ d ∈ P.image len, W d + ∑ p ∈ P, partnerCharge M g B p := by
    rw [← sum_fiberwise_of_maps_to (g := len) (t := P.image len)
        (fun p hp => mem_image_of_mem _ hp) (cost M g),
      ← sum_fiberwise_of_maps_to (g := len) (t := P.image len)
        (fun p hp => mem_image_of_mem _ hp) (partnerCharge M g B), ← sum_add_distrib]
    exact sum_le_sum hfibre
  -- the lengths of `P` are not differences of `S`
  have hQ : ∑ d ∈ P.image len, W d ≤ missingWeight M S := by
    unfold missingWeight
    refine sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => kernel_nonneg _
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨h1, h2⟩ := mem_product.mp (hP hp)
    obtain ⟨h1M, h1S⟩ := mem_sdiff.mp (hB h1)
    have hne : p.1 ≠ p.2 := fun h => h1S (h ▸ h2)
    have b1 := mem_Icc.mp h1M
    have b2 := mem_Icc.mp (hS h2)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp only [hlen]; omega, by simp only [hlen]; omega⟩,
      hD p hp⟩
  -- the partner charges
  have hcharge : ∑ p ∈ P, partnerCharge M g B p ≤
      cCharge * B.card * (B.card - ∑ y ∈ B, psi (coord M y)) := by
    calc ∑ p ∈ P, partnerCharge M g B p
        ≤ ∑ p ∈ B ×ˢ S, partnerCharge M g B p :=
          sum_le_sum_of_subset_of_nonneg hP fun p _ _ => partnerCharge_nonneg M g B p
      _ = ∑ x ∈ B, ∑ a ∈ S, partnerCharge M g B (x, a) := sum_product _ _ _
      _ ≤ ∑ _x ∈ B, ∑ y ∈ B, cCharge * (1 - psi (coord M y)) :=
          sum_le_sum fun x _ => partnerCharge_row M g B S x
      _ = cCharge * B.card * (B.card - ∑ y ∈ B, psi (coord M y)) := by
          rw [sum_const, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, nsmul_eq_mul,
            mul_one]
          ring
  have hsplit : ∑ x ∈ B, ∑ a ∈ S, (zScore (coord M a - coord M x) -
      vCharge (coord M a - coord M x) * psi (coord M (iso (g x) a))) =
        ∑ p ∈ (B ×ˢ S) \ P, cost M g p + ∑ p ∈ P, cost M g p := by
    rw [sum_sdiff hP, sum_product]
    rfl
  rw [hsplit]
  linarith only [hout, hin, hQ, hcharge]

end ErdosSwarm.Erdos530Gap103
