import FormalConjectures.ErdosProblems.«775»

/-!
# Erdős Problem 775: Moon–Moser, at most `n - log₂ n + O(1)` maximal-clique sizes

FC's `SimpleGraph.cliqueSizes G` is the set of sizes of the maximal cliques of `G`. FC states
the Moon–Moser bound as `erdos_775.variants.moon_moser`: there is `C` with
`#cliqueSizes G ≤ n - log₂ n + C` for every graph `G` on `Fin n`. We prove it with `C = 3`.

* `eq_of_sdiff_eq`: fix a clique `Q`. A maximal clique `S` is determined by `S \ Q`. If
  `S₁ \ Q = S₂ \ Q` and `x ∈ S₁ ∩ Q`, then `x` is adjacent to every vertex of `S₂`: to those in
  `Q` because `Q` is a clique, and to the others because they lie in `S₁`. Maximality then puts
  `x` in `S₂`.
* `card_cliqueSizes_le_min`: let `Q` be a maximum clique, of size `ω`. Every clique has at most
  `ω` vertices, so the sizes lie in `[0, ω]`. The map `S ↦ S \ Q` is injective from the maximal
  cliques into the subsets of the `n - ω` vertices outside `Q`. So
  `#cliqueSizes G ≤ min (ω + 1) (2 ^ (n - ω))`.
* `card_cliqueSizes_le_log`: write `L = ⌊log₂ n⌋` and `r = n - ω`. If `r + 1 ≥ L`, then
  `ω + 1 ≤ n - L + 2`. Otherwise `4 · 2 ^ r ≤ 2 ^ L ≤ n` and `4L ≤ 3 · 2 ^ L + 8`, so
  `2 ^ r + L ≤ n + 2`. Either way `#cliqueSizes G + L ≤ n + 2`.
* `moon_moser`: `log₂ n < L + 1`, which gives `C = 3`.
-/

namespace ErdosSwarm.Erdos775

open Finset

variable {n : ℕ}

/-- Two maximal cliques that agree outside a clique `Q` are equal. -/
theorem eq_of_sdiff_eq (G : SimpleGraph (Fin n)) {Q S₁ S₂ : Finset (Fin n)}
    (hQ : G.IsClique (Q : Set (Fin n)))
    (h₁ : Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S₁)
    (h₂ : Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) S₂)
    (h : S₁ \ Q = S₂ \ Q) : S₁ = S₂ := by
  -- One inclusion, used both ways.
  have key : ∀ {A B : Finset (Fin n)},
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) A →
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) B →
      A \ Q = B \ Q → A ⊆ B := by
    intro A B hA hB hAB x hxA
    by_cases hxQ : x ∈ Q
    · have hcl : G.IsClique ((insert x B : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_insert]
        refine hB.prop.insert ?_
        intro y hyB hxy
        by_cases hyQ : y ∈ Q
        · exact hQ hxQ hyQ hxy
        · have hyA : y ∈ A := by
            have : y ∈ B \ Q := Finset.mem_sdiff.2 ⟨hyB, hyQ⟩
            rw [← hAB] at this
            exact (Finset.mem_sdiff.1 this).1
          exact hA.prop hxA hyA hxy
      exact hB.2 hcl (Finset.subset_insert x B) (Finset.mem_insert_self x B)
    · have : x ∈ A \ Q := Finset.mem_sdiff.2 ⟨hxA, hxQ⟩
      rw [hAB] at this
      exact (Finset.mem_sdiff.1 this).1
  exact Finset.Subset.antisymm (key h₁ h₂ h) (key h₂ h₁ h.symm)

/-- The number of maximal-clique sizes is at most `ω + 1` and at most `2 ^ (n - ω)`, where `ω`
is the size of a maximum clique. -/
theorem card_cliqueSizes_le_min (G : SimpleGraph (Fin n)) :
    ∃ ω ≤ n, (SimpleGraph.cliqueSizes G).ncard ≤ ω + 1 ∧
      (SimpleGraph.cliqueSizes G).ncard ≤ 2 ^ (n - ω) := by
  classical
  -- A maximum clique `Q`.
  obtain ⟨Q, hQmem, hQmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Fin n))).filter
      (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n)))) Finset.card ⟨∅, by simp⟩
  have hQ : G.IsClique (Q : Set (Fin n)) := (Finset.mem_filter.1 hQmem).2
  have hle : ∀ T : Finset (Fin n), G.IsClique (T : Set (Fin n)) → T.card ≤ Q.card :=
    fun T hT => hQmax T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)
  set M := (Finset.univ : Finset (Finset (Fin n))).filter
    (fun T : Finset (Fin n) =>
      Maximal (fun T : Finset (Fin n) => G.IsClique (T : Set (Fin n))) T) with hM
  have hsizes : SimpleGraph.cliqueSizes G = ((M.image Finset.card : Finset ℕ) : Set ℕ) := by
    ext k
    simp [SimpleGraph.cliqueSizes, hM]
  rw [hsizes, Set.ncard_coe_finset]
  refine ⟨Q.card, ?_, ?_, ?_⟩
  · simpa using Finset.card_le_univ Q
  · calc (M.image Finset.card).card ≤ (Finset.range (Q.card + 1)).card := by
          apply Finset.card_le_card
          intro k hk
          obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hk
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (hle T (Finset.mem_filter.1 hT).2.prop))
      _ = Q.card + 1 := Finset.card_range _
  · calc (M.image Finset.card).card ≤ M.card := Finset.card_image_le
      _ ≤ (Finset.univ \ Q).powerset.card := by
          apply Finset.card_le_card_of_injOn (fun T => T \ Q)
          · intro T _
            simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
              Finset.coe_subset]
            exact Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl
          · intro T₁ hT₁ T₂ hT₂ h
            exact eq_of_sdiff_eq G hQ (Finset.mem_filter.1 hT₁).2 (Finset.mem_filter.1 hT₂).2 h
      _ = 2 ^ (n - Q.card) := by
          rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ Q),
            Finset.card_univ, Fintype.card_fin]

/-- `4 L ≤ 3 · 2 ^ L + 8` for every `L`. -/
theorem four_mul_le (L : ℕ) : 4 * L ≤ 3 * 2 ^ L + 8 := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- `#cliqueSizes G + ⌊log₂ n⌋ ≤ n + 2`. -/
theorem card_cliqueSizes_le_log (G : SimpleGraph (Fin n)) :
    (SimpleGraph.cliqueSizes G).ncard + Nat.log 2 n ≤ n + 2 := by
  obtain ⟨ω, hω, h1, h2⟩ := card_cliqueSizes_le_min G
  set L := Nat.log 2 n with hL
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [L] at *
    omega
  have hLn : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn.ne'
  by_cases hr : L ≤ n - ω + 1
  · omega
  · have hpow : 2 ^ (n - ω) * 4 ≤ 2 ^ L := by
      have : 2 ^ (n - ω) * 2 ^ 2 = 2 ^ (n - ω + 2) := (pow_add 2 _ 2).symm
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, this]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 := four_mul_le L
    omega

/-- **Moon–Moser.** A graph on `n` vertices has at most `n - log₂ n + 3` distinct sizes of
maximal cliques. -/
theorem moon_moser :
    ∃ C : ℝ, ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      ((SimpleGraph.cliqueSizes G).ncard : ℝ) ≤ (n : ℝ) - Real.logb 2 (n : ℝ) + C := by
  refine ⟨3, fun n G => ?_⟩
  have h := card_cliqueSizes_le_log G
  have hcast : ((SimpleGraph.cliqueSizes G).ncard : ℝ) + (Nat.log 2 n : ℝ) ≤ (n : ℝ) + 2 := by
    exact_mod_cast h
  have hlog : Real.logb 2 (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt : (n : ℝ) < (2 : ℝ) ^ ((Nat.log 2 n : ℝ) + 1) := by
        rw [show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
      exact ((Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast hn)).2 hlt).le
  linarith

end ErdosSwarm.Erdos775
