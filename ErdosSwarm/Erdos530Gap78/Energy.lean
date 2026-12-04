import ErdosSwarm.Erdos530Gap78.Data

/-!
# The missing energy for the 77/78 kernel (brief A2 of `Erdos530Gap78/PLAN.md`)

`upper-smaller-k2/NOTES.md` §1, the display before (2): for a Sidon set `S ⊆ [1, M]`,

`2 Q + ∑_{a, a' ∈ S} W(u_a − u_{a'}) ≤ M/32 + |S| W(0)`.

The proof of `Erdos530Gap103.missing_energy` is generalised here over the kernel
(`missing_energy_of_kernel`): it uses only that `W` is even and that the right-endpoint sum
`∑_{d=1}^{M} W(32 d/M)` is at most `M/64`. By Sidon uniqueness the double sum is `|S| W(0)`
plus twice the kernel weight of the differences of `S`, and together with the weight `Q` of
the non-differences this is twice the right-endpoint sum. For the new kernel (two tents,
`7/10` of width `5` and `3/10` of width `1/24`) the right-endpoint sums of the tents are at
most their integrals, `(M/32)(7/20 + 3/20) = M/64` (`kernel_sum_le`).
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset ErdosSwarm.Erdos530Gap

/-- The right-endpoint sum of a tent while its last term is nonnegative. -/
theorem tent_sum_closed (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : (n : ℝ) * t ≤ 1) :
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
theorem tent_sum_le (t : ℝ) (ht : 0 < t) (n : ℕ) :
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

/-- The missing energy for any even kernel `W` whose right-endpoint sum at step `32/M` is at
most `M/64`: the proof of `Erdos530Gap103.missing_energy`, with the weight `Q` of the
non-differences written out. -/
theorem missing_energy_of_kernel (W : ℝ → ℝ) (hW : ∀ y, W (-y) = W y) {M : ℕ}
    {S : Finset ℕ} (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ))
    (hsum : ∑ d ∈ Icc 1 M, W (32 * (d : ℝ) / M) ≤ (M : ℝ) / 64) :
    2 * ∑ d ∈ (Icc 1 M).filter (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d),
          W (32 * (d : ℝ) / M) +
        ∑ a ∈ S, ∑ a' ∈ S, W (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a') ≤
      (M : ℝ) / 32 + S.card * W 0 := by
  set g : ℕ → ℝ := fun d => W (32 * (d : ℝ) / M) with hg
  set f : ℕ × ℕ → ℝ :=
    fun p => W (Erdos530Gap103.coord M p.1 - Erdos530Gap103.coord M p.2) with hf
  -- the kernel at a coordinate difference, in either order
  have hval : ∀ a a' : ℕ, a' ≤ a →
      W (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a') = g (a - a') ∧
        W (Erdos530Gap103.coord M a' - Erdos530Gap103.coord M a) = g (a - a') := by
    intro a a' h
    have e : Erdos530Gap103.coord M (a : ℤ) - Erdos530Gap103.coord M (a' : ℤ) =
        32 * ((a - a' : ℕ) : ℝ) / M := by
      unfold Erdos530Gap103.coord
      push_cast [Nat.cast_sub h]
      ring
    have e' : Erdos530Gap103.coord M (a' : ℤ) - Erdos530Gap103.coord M (a : ℤ) =
        -(32 * ((a - a' : ℕ) : ℝ) / M) := by
      rw [← e]
      ring
    exact ⟨by rw [e], by rw [e', hW]⟩
  set Q := ∑ d ∈ (Icc 1 M).filter
    (fun d => ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d), g d with hQd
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
  have hQ : Q + ∑ d ∈ (Icc 1 M).filter
      (fun d => ¬ ∀ a ∈ S, ∀ a' ∈ S, ((a : ℤ) - a').natAbs ≠ d), g d =
        ∑ d ∈ Icc 1 M, g d := by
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
      (fun p : ℕ × ℕ => ¬ p.1 < p.2), f p = S.card * W 0 := by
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
  rw [← sum_product' S S fun a a' => W (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a')]
  change 2 * Q + ∑ p ∈ S ×ˢ S, f p ≤ _
  linarith

/-- The even kernel. -/
theorem kernel_neg (y : ℝ) : kernel (-y) = kernel y := by
  unfold kernel
  rw [abs_neg]

/-- The right-endpoint sum of the new kernel at step `32/M` is at most
`(M/32)·∫₀^∞ W = (M/32)(7/20 + 3/20) = M/64`. -/
theorem kernel_sum_le {M : ℕ} (hM : 0 < M) :
    ∑ d ∈ Icc 1 M, kernel (32 * (d : ℝ) / M) ≤ (M : ℝ) / 64 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := tent_sum_le (32 / (5 * M)) (by positivity) M
  have h2 := tent_sum_le (768 / M) (by positivity) M
  have key : ∀ d ∈ Icc 1 M, kernel (32 * (d : ℝ) / M) =
      7 / 50 * max 0 (1 - (d : ℝ) * (32 / (5 * M))) +
        36 / 5 * max 0 (1 - (d : ℝ) * (768 / M)) := by
    intro d _
    have habs : |32 * (d : ℝ) / M| = 32 * (d : ℝ) / M := abs_of_nonneg (by positivity)
    have e1 : 32 * (d : ℝ) / M / 5 = (d : ℝ) * (32 / (5 * M)) := by
      field_simp
    have e2 : 24 * (32 * (d : ℝ) / M) = (d : ℝ) * (768 / M) := by
      field_simp
      ring
    unfold kernel
    rw [habs, e1, e2]
    ring
  rw [sum_congr rfl key, sum_add_distrib, ← mul_sum, ← mul_sum]
  have e1 : 1 / (2 * (32 / (5 * (M : ℝ)))) = 5 * M / 64 := by
    field_simp
    ring
  have e2 : 1 / (2 * (768 / (M : ℝ))) = M / 1536 := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- **Brief A2** (`Plan.lean`, the statement unchanged). `upper-smaller-k2/NOTES.md` §1, the
display before (2): each positive difference of the Sidon set occurs once, and the
right-endpoint sum of the decreasing kernel over the positive integers is at most `M/64`. -/
theorem missing_energy {M : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) :
    2 * missingWeight M S +
        ∑ a ∈ S, ∑ a' ∈ S, kernel (Erdos530Gap103.coord M a - Erdos530Gap103.coord M a') ≤
      (M : ℝ) / 32 + S.card * kernel 0 :=
  missing_energy_of_kernel kernel kernel_neg hS hsid (kernel_sum_le hM)

end ErdosSwarm.Erdos530Gap78
