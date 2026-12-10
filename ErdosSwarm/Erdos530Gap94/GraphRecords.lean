import ErdosSwarm.Erdos530Gap94.SeedFacts
import ErdosSwarm.Erdos530Gap94.SeedDegree

/-!
# Graph records for the first covering step in Erdős #530

This file proves brief S2 of `PLAN.md`, following the first reduction in
`experiments/erdos530/upper-slope/NOTES.md` §1. Fix a Sidon seed `T` of size
`h = ⌈w^14⌉`. The replay starts from the live set `host M \ T`. While
`h * |U| > 4 * M`, it queries a vertex of maximum degree in the seed graph on
`U`, breaking ties by a choice that depends only on `U`. A positive answer
removes that vertex and its neighbours. A negative answer removes the vertex
alone.

The decoder replays the run with membership in the positive-answer set `F` as
the answers, so it is fixed before the target. For an independent target `J`,
the run with answers from `J` gives the same remainder, and `J` lies in `F`
together with that remainder. The collision bound of S1 makes every queried
vertex have at least `h^2 |U| / (4M) ≥ |U| / (4 w^4)` neighbours. So each
positive answer shrinks the live set by the factor `1 - 1/(4 w^4)`, and at most
`1 + 4 w^4 log M` answers are positive.
-/

namespace ErdosSwarm.Erdos530Gap94

open Finset ErdosSwarm.Erdos530Gap
open ErdosSwarm.Erdos530Gap103 (adjacentPairs)
open scoped Classical

noncomputable section

/-- S2. A single decoder per seed works for all independent targets in its graph.
The terminal remainder and the positive answers suffice to reconstruct a container. -/
def GraphRecords : Prop :=
  ∀ {M : ℕ}, LargeHost M → ∀ T ⊆ host M, IsSidon (T : Set ℕ) → T.card = firstSize M →
    ∃ decode : Finset ℕ → Finset ℕ, ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ decode F ∧ decode F ⊆ host M \ T ∧
        ((decode F).card : ℝ) ≤ 4 * M / (T.card : ℝ)

namespace SeedReplay

/-- The degree of `x` in the seed graph on the live set `U`. -/
def deg (T U : Finset ℕ) (x : ℕ) : ℕ := (U.filter ((seedGraph T).Adj x)).card

/-- A vertex of maximum degree. The choice depends only on `T` and `U`. -/
def pick (T U : Finset ℕ) : ℕ :=
  if h : U.Nonempty then Classical.choose (exists_max_image U (deg T U) h) else 0

theorem pick_mem {T U : Finset ℕ} (h : U.Nonempty) : pick T U ∈ U := by
  rw [pick, dif_pos h]
  exact (Classical.choose_spec (exists_max_image U (deg T U) h)).1

theorem deg_le_pick {T U : Finset ℕ} (h : U.Nonempty) {x : ℕ} (hx : x ∈ U) :
    deg T U x ≤ deg T U (pick T U) := by
  rw [pick, dif_pos h]
  exact (Classical.choose_spec (exists_max_image U (deg T U) h)).2 x hx

/-- One query: a positive answer (membership in `S`) removes the vertex and its
neighbours, a negative answer removes the vertex alone. -/
def next (T S U : Finset ℕ) : Finset ℕ :=
  if pick T U ∈ S then U \ insert (pick T U) (U.filter ((seedGraph T).Adj (pick T U)))
  else U.erase (pick T U)

theorem next_subset_erase (T S U : Finset ℕ) : next T S U ⊆ U.erase (pick T U) := by
  unfold next
  split_ifs
  · intro x hx
    obtain ⟨hxU, hxv⟩ := mem_sdiff.mp hx
    exact mem_erase.mpr ⟨fun h => hxv (h ▸ mem_insert_self _ _), hxU⟩
  · exact subset_rfl

theorem next_ssubset {T S U : Finset ℕ} (h : U.Nonempty) : next T S U ⊂ U :=
  (next_subset_erase T S U).trans_ssubset (erase_ssubset (pick_mem h))

theorem nonempty_of_cut {M : ℕ} {T U : Finset ℕ} (h : 4 * M < T.card * U.card) :
    U.Nonempty := by
  rw [← card_pos]
  rcases Nat.eq_zero_or_pos U.card with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    exact absurd h (Nat.not_lt_zero _)
  · exact h0

/-- Query until `|T| * |U| ≤ 4 * M`, answering by membership in `S`. -/
def run (M : ℕ) (T S U : Finset ℕ) : Finset ℕ :=
  if _h : 4 * M < T.card * U.card then run M T S (next T S U) else U
termination_by U.card
decreasing_by exact card_lt_card (next_ssubset (nonempty_of_cut _h))

theorem run_of_cut {M : ℕ} {T S U : Finset ℕ} (h : 4 * M < T.card * U.card) :
    run M T S U = run M T S (next T S U) := by
  rw [run, dif_pos h]

theorem run_of_stop {M : ℕ} {T S U : Finset ℕ} (h : ¬4 * M < T.card * U.card) :
    run M T S U = U := by
  rw [run, dif_neg h]

theorem run_subset (M : ℕ) (T S U : Finset ℕ) : run M T S U ⊆ U := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : 4 * M < T.card * U.card
    · rw [run_of_cut h]
      exact (ih _ (next_ssubset (nonempty_of_cut h))).trans (next_ssubset (nonempty_of_cut h)).1
    · rw [run_of_stop h]

theorem run_stop (M : ℕ) (T S U : Finset ℕ) : T.card * (run M T S U).card ≤ 4 * M := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : 4 * M < T.card * U.card
    · rw [run_of_cut h]
      exact ih _ (next_ssubset (nonempty_of_cut h))
    · rw [run_of_stop h]
      exact Nat.le_of_not_lt h

/-- Replaying with any answer set that agrees with `J` on the queried vertices
gives the same remainder. -/
theorem run_congr {M : ℕ} {T J F : Finset ℕ} :
    ∀ U : Finset ℕ, (J ∩ U) \ run M T J U ⊆ F → F ∩ U ⊆ J → run M T F U = run M T J U := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hJ hF
    by_cases h : 4 * M < T.card * U.card
    · have hU := nonempty_of_cut h
      have hv := pick_mem (T := T) hU
      have hiff : pick T U ∈ F ↔ pick T U ∈ J := by
        constructor
        · intro hvF
          exact hF (mem_inter.mpr ⟨hvF, hv⟩)
        · intro hvJ
          apply hJ
          refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ, hv⟩, fun hr => ?_⟩
          rw [run_of_cut h] at hr
          have := next_subset_erase T J U (run_subset M T J _ hr)
          exact (mem_erase.mp this).1 rfl
      have hnext : next T F U = next T J U := by
        simp only [next, hiff]
      have hsub := next_ssubset (T := T) (S := J) hU
      rw [run_of_cut h, run_of_cut h, hnext]
      apply ih _ hsub
      · intro x hx
        obtain ⟨hxJU, hxr⟩ := mem_sdiff.mp hx
        obtain ⟨hxJ, hxU⟩ := mem_inter.mp hxJU
        refine hJ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ, hsub.1 hxU⟩, ?_⟩)
        rwa [run_of_cut h]
      · intro x hx
        obtain ⟨hxF, hxU⟩ := mem_inter.mp hx
        exact hF (mem_inter.mpr ⟨hxF, hsub.1 hxU⟩)
    · rw [run_of_stop h, run_of_stop h]

theorem card_adjacentPairs (T U : Finset ℕ) :
    (adjacentPairs (seedGraph T) U).card = ∑ x ∈ U, deg T U x := by
  unfold adjacentPairs deg
  rw [card_filter, sum_product]
  simp only [card_filter]

/-- Under the collision bound of S1, every query at the cut removes at least a
fraction `c` of the live set when `c * 4M ≤ h^2`. -/
theorem shrink {M : ℕ} {T U : Finset ℕ} (hS : SeedFacts) (hM : 0 < M) (hT : T ⊆ host M)
    (hs : IsSidon (T : Set ℕ)) (hU : U ⊆ host M \ T) (h : 4 * M < T.card * U.card)
    {c : ℝ} (hc : c * (4 * M) ≤ (T.card : ℝ) ^ 2) :
    c * U.card ≤ deg T U (pick T U) := by
  have hne := nonempty_of_cut h
  have hu : (0 : ℝ) < U.card := by exact_mod_cast hne.card_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hcut : 4 * (M : ℝ) ≤ (T.card : ℝ) * U.card := by exact_mod_cast h.le
  have havg := seed_average_degree_lower hM' hu hcut (hS.collisions hT hs hU)
  have hpairs : ((adjacentPairs (seedGraph T) U).card : ℝ) ≤ U.card * deg T U (pick T U) := by
    have : (adjacentPairs (seedGraph T) U).card ≤ U.card * deg T U (pick T U) := by
      rw [card_adjacentPairs, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => deg_le_pick hne hx
    exact_mod_cast this
  have h1 : c * U.card ≤ (T.card : ℝ) ^ 2 * U.card / (4 * M) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2 : ((adjacentPairs (seedGraph T) U).card : ℝ) / U.card ≤ deg T U (pick T U) := by
    rw [div_le_iff₀ hu]
    linarith
  linarith

/-- Each query removes at most one vertex of an independent answer set `J`:
the neighbours of a positive answer lie outside `J`. -/
theorem card_sdiff_next_le {T J U : Finset ℕ} (hind : (seedGraph T).IsIndepSet (J : Set ℕ)) :
    (J \ next T J U).card ≤ (J \ U).card + 1 := by
  by_cases hvJ : pick T U ∈ J
  · have hJn : J \ next T J U ⊆ insert (pick T U) (J \ U) := by
      intro x hx
      obtain ⟨hxJ, hxn⟩ := mem_sdiff.mp hx
      by_cases hxU : x ∈ U
      · have hx' : x ∈ insert (pick T U) (U.filter ((seedGraph T).Adj (pick T U))) := by
          by_contra hno
          apply hxn
          simp only [next, if_pos hvJ]
          exact mem_sdiff.mpr ⟨hxU, hno⟩
        rcases mem_insert.mp hx' with rfl | hxX
        · exact mem_insert_self _ _
        · have hadj := (mem_filter.mp hxX).2
          exact absurd hadj (hind (mem_coe.mpr hvJ) (mem_coe.mpr hxJ)
            ((seedGraph T).ne_of_adj hadj))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxJ, hxU⟩)
    exact (card_le_card hJn).trans (card_insert_le _ _)
  · have hJn : J \ next T J U ⊆ J \ U := by
      intro x hx
      obtain ⟨hxJ, hxn⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨hxJ, fun hxU => hxn ?_⟩
      simp only [next, if_neg hvJ]
      exact mem_erase.mpr ⟨fun hxv => hvJ (hxv ▸ hxJ), hxU⟩
    exact (card_le_card hJn).trans (Nat.le_succ _)

/-- The number of positive answers along the run with answers from an
independent `J`, through the invariant `|U| ≤ M exp(-c n)` with `n = |J \ U|`. -/
theorem run_count {M : ℕ} {T J : Finset ℕ} (hS : SeedFacts) (hM : 0 < M) (hT : T ⊆ host M)
    (hs : IsSidon (T : Set ℕ)) (hind : (seedGraph T).IsIndepSet (J : Set ℕ))
    {c B : ℝ} (hc0 : 0 ≤ c) (hc : c * (4 * M) ≤ (T.card : ℝ) ^ 2)
    (hB : ∀ n : ℕ, 4 * (M : ℝ) < T.card * (M * Real.exp (-(c * n))) → (n : ℝ) + 1 ≤ B) :
    ∀ U ⊆ host M \ T, (U.card : ℝ) ≤ M * Real.exp (-(c * (J \ U).card)) →
      ((J \ U).card : ℝ) ≤ B → ((J \ run M T J U).card : ℝ) ≤ B := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
    intro hU hu hn
    by_cases h : 4 * M < T.card * U.card
    · have hne := nonempty_of_cut h
      have hv := pick_mem (T := T) hne
      have hsub := next_ssubset (T := T) (S := J) hne
      rw [run_of_cut h]
      have hstep : (4 : ℝ) * M < T.card * (M * Real.exp (-(c * (J \ U).card))) := by
        have hcut : (4 * M : ℝ) < (T.card : ℝ) * U.card := by exact_mod_cast h
        exact hcut.trans_le (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
      apply ih _ hsub (hsub.1.trans hU)
      · by_cases hvJ : pick T U ∈ J
        · -- positive answer: the live set shrinks by the factor `1 - c`
          set v := pick T U
          set X := U.filter ((seedGraph T).Adj v)
          have hnext : next T J U = U \ insert v X := by simp only [next, if_pos hvJ, v, X]
          have hcount := card_sdiff_next_le (U := U) hind
          have hvX : v ∉ X := fun hvX => (seedGraph T).loopless.irrefl v (mem_filter.mp hvX).2
          have hXU : insert v X ⊆ U := insert_subset hv (filter_subset _ _)
          have hcard : ((next T J U).card : ℝ) + (X.card + 1) = U.card := by
            rw [hnext]
            have := card_sdiff_add_card_eq_card hXU
            rw [card_insert_of_notMem hvX] at this
            exact_mod_cast this
          have hdeg : c * U.card ≤ X.card := shrink hS hM hT hs hU h hc
          have hexp : 1 - c ≤ Real.exp (-c) := by
            have := Real.add_one_le_exp (-c)
            linarith
          have hmono : Real.exp (-(c * ((J \ U).card + 1 : ℕ))) ≤
              Real.exp (-(c * (J \ next T J U).card)) := by
            apply Real.exp_le_exp.mpr
            have : ((J \ next T J U).card : ℝ) ≤ ((J \ U).card + 1 : ℕ) := by exact_mod_cast hcount
            nlinarith
          have hsplit : Real.exp (-(c * ((J \ U).card + 1 : ℕ))) =
              Real.exp (-(c * (J \ U).card)) * Real.exp (-c) := by
            rw [← Real.exp_add]
            congr 1
            push_cast
            ring
          have hupos : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
          have hMpos : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          calc ((next T J U).card : ℝ) ≤ U.card * (1 - c) := by linarith
            _ ≤ U.card * Real.exp (-c) := mul_le_mul_of_nonneg_left hexp hupos
            _ ≤ M * Real.exp (-(c * (J \ U).card)) * Real.exp (-c) :=
                mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
            _ = M * Real.exp (-(c * ((J \ U).card + 1 : ℕ))) := by rw [hsplit, mul_assoc]
            _ ≤ M * Real.exp (-(c * (J \ next T J U).card)) :=
                mul_le_mul_of_nonneg_left hmono hMpos
        · -- negative answer: the remaining part of `J` is unchanged
          have hnext : next T J U = U.erase (pick T U) := by simp only [next, if_neg hvJ]
          have hJn : J \ next T J U = J \ U := by
            rw [hnext]
            ext x
            simp only [mem_sdiff, mem_erase]
            constructor
            · rintro ⟨hxJ, hx⟩
              exact ⟨hxJ, fun hxU => hx ⟨fun hxv => hvJ (hxv ▸ hxJ), hxU⟩⟩
            · rintro ⟨hxJ, hxU⟩
              exact ⟨hxJ, fun hx => hxU hx.2⟩
          rw [hJn]
          have : ((next T J U).card : ℝ) ≤ U.card := by exact_mod_cast card_le_card hsub.1
          linarith
      · -- the count goes up by at most one, and only at the cut
        have hcount := card_sdiff_next_le (U := U) hind
        have := hB _ hstep
        have : ((J \ next T J U).card : ℝ) ≤ (J \ U).card + 1 := by exact_mod_cast hcount
        linarith
    · rw [run_of_stop h]
      exact hn

/-- The explicit decoder `F ↦ run M T F (host M \ T)` depends only on the seed
and the positive answers. It meets the S2 bounds for every independent target. -/
theorem run_records (hS : SeedFacts) {M : ℕ} (hm : LargeHost M) {T : Finset ℕ}
    (hT : T ⊆ host M) (hs : IsSidon (T : Set ℕ)) (hcard : T.card = firstSize M) :
    ∀ J ⊆ host M \ T, (seedGraph T).IsIndepSet (J : Set ℕ) →
      ∃ F ⊆ J, (F.card : ℝ) ≤ 1 + 4 * w M ^ 4 * Real.log M ∧
        J ⊆ F ∪ run M T F (host M \ T) ∧ run M T F (host M \ T) ⊆ host M \ T ∧
        ((run M T F (host M \ T)).card : ℝ) ≤ 4 * M / (T.card : ℝ) := by
  obtain ⟨hw14, hw16⟩ := scale_facts hm
  have hw : 0 < w M := lt_of_lt_of_le (by norm_num) hw14
  have hMpos : 0 < M := by
    by_contra h0
    have : m M = 0 := by simp [Nat.eq_zero_of_not_pos h0]
    have := hm
    rw [LargeHost, ‹m M = 0›] at this
    exact absurd this (by norm_num)
  have hM : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMw : (M : ℝ) = w M ^ 32 := by
    rw [show (32 : ℕ) = 16 * 2 by rfl, pow_mul, hw16, Real.sq_sqrt hM.le]
  have hhost : (host M).card = M := by simp [host]
  have hTM : (T.card : ℝ) ≤ M := by exact_mod_cast hhost ▸ card_le_card hT
  have hTw : w M ^ 14 ≤ (T.card : ℝ) := by rw [hcard, firstSize]; exact Nat.le_ceil _
  have hT0 : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hTw
  intro J hJ hind
  set R := run M T J (host M \ T) with hR
  have hrun : run M T (J \ R) (host M \ T) = R := by
    apply run_congr
    · intro x hx
      obtain ⟨hxJU, hxR⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hxJU).1, hxR⟩
    · intro x hx
      exact (mem_sdiff.mp (mem_inter.mp hx).1).1
  refine ⟨J \ R, sdiff_subset, ?_, ?_, ?_, ?_⟩
  · -- at most `1 + 4 w^4 log M` positive answers
    have hc0 : (0 : ℝ) ≤ 1 / (4 * w M ^ 4) := by positivity
    have hc : 1 / (4 * w M ^ 4) * (4 * M) ≤ (T.card : ℝ) ^ 2 := by
      have hlhs : 1 / (4 * w M ^ 4) * (4 * (M : ℝ)) = (w M ^ 14) ^ 2 := by
        rw [hMw]
        field_simp
      rw [hlhs]
      exact pow_le_pow_left₀ (by positivity) hTw 2
    have hB : ∀ n : ℕ, 4 * (M : ℝ) < T.card * (M * Real.exp (-(1 / (4 * w M ^ 4) * n))) →
        (n : ℝ) + 1 ≤ 1 + 4 * w M ^ 4 * Real.log M := by
      intro n hn
      have h4 : 4 * (M : ℝ) < M * (M * Real.exp (-(1 / (4 * w M ^ 4) * n))) :=
        hn.trans_le (mul_le_mul_of_nonneg_right hTM (by positivity))
      have h5 : 4 < M * Real.exp (-(1 / (4 * w M ^ 4) * n)) := by
        by_contra hno
        push Not at hno
        nlinarith
      have h6 : 1 / (4 * w M ^ 4) * n < Real.log M := by
        have hM1 : 1 < M * Real.exp (-(1 / (4 * w M ^ 4) * n)) := by linarith
        have := Real.log_lt_log (by norm_num) hM1
        rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_one] at this
        linarith
      have hw4 : 0 < 4 * w M ^ 4 := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hw4] at h6
      linarith
    have hJ0 : J \ (host M \ T) = ∅ := sdiff_eq_empty_iff_subset.mpr hJ
    have hlog : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hMpos)
    apply run_count hS hMpos hT hs hind hc0 hc hB _ subset_rfl
    · rw [hJ0, card_empty, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact_mod_cast hhost ▸ card_le_card sdiff_subset
    · rw [hJ0, card_empty, Nat.cast_zero]
      positivity
  · rw [hrun]
    intro x hx
    by_cases hxR : x ∈ R
    · exact mem_union_right _ hxR
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hxR⟩)
  · rw [hrun]
    exact run_subset M T J _
  · rw [hrun, le_div_iff₀ hT0]
    have := run_stop M T J (host M \ T)
    rw [← hR] at this
    have : ((T.card * R.card : ℕ) : ℝ) ≤ ((4 * M : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith

end SeedReplay

/-- S2. Replay the maximum-degree queries from the positive answers alone. -/
theorem graph_records (hS : SeedFacts) : GraphRecords :=
  fun hm _ hT hs hcard => ⟨_, SeedReplay.run_records hS hm hT hs hcard⟩

end

end ErdosSwarm.Erdos530Gap94
