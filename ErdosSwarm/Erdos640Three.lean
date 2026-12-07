import Mathlib
import FormalConjectures.ErdosProblems.«640»

/-!
# Erdős #640: the case k = 3

FC `Erdos640.erdos_640.variants.three`: every finite graph of chromatic number at least 3 has an
odd cycle whose vertices induce a graph of chromatic number at least 3.

The missing ingredient (a TODO in Mathlib's `Bipartite.lean`) is that an odd closed walk contains
an odd cycle (`exists_odd_cycle_of_odd_loop`). Proof by strong induction on the length. If the
tail of `cons h₀ q` is a path, the walk is a cycle (it has length ≥ 3 because the graph has no
loops). Otherwise some vertex `x` occurs twice in `q`, and splitting `q` at its first two
occurrences of `x` cuts the walk into two shorter nonempty closed walks whose lengths add up to the
original. One of them is odd.

Then `χ G ≥ 3` means `G` is not 2-colourable, so `two_colorable_iff_forall_loop_even` gives an odd
closed walk and hence an odd cycle `c`. Lifting `c` to `G.induce c.support` keeps it an odd closed
walk, so `three_le_chromaticNumber_of_odd_loop` gives the induced bound. The argument works for
any vertex type; the FC statement is the case `Fin n`.
-/

namespace ErdosSwarm.Erdos640

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `q` is not a path, the closed walk `cons h₀ q` splits into two nonempty closed walks whose
lengths add up to its length. -/
theorem exists_split_of_not_isPath {s u : V} (h₀ : G.Adj u s) (q : G.Walk s u)
    (hq : ¬ q.IsPath) :
    ∃ (x : V) (C : G.Walk x x) (A : G.Walk u u), 0 < C.length ∧ 0 < A.length ∧
      C.length + A.length = (Walk.cons h₀ q).length := by
  classical
  rw [Walk.isPath_def, List.nodup_iff_count_le_one] at hq
  push Not at hq
  obtain ⟨x, hx⟩ := hq
  have hxq : x ∈ q.support := List.count_pos_iff.mp (by omega)
  have hspec : (q.takeUntil x hxq).append (q.dropUntil x hxq) = q := q.take_spec hxq
  have hcountT : (q.takeUntil x hxq).support.count x = 1 :=
    q.count_support_takeUntil_eq_one hxq
  have hcount : q.support.count x =
      (q.takeUntil x hxq).support.count x + (q.dropUntil x hxq).support.tail.count x := by
    conv_lhs => rw [← hspec]
    rw [Walk.support_append, List.count_append]
  have hD : x ∈ (q.dropUntil x hxq).support.tail := List.count_pos_iff.mp (by omega)
  have hlen : q.length = (q.takeUntil x hxq).length + (q.dropUntil x hxq).length := by
    conv_lhs => rw [← hspec]
    rw [Walk.length_append]
  generalize q.takeUntil x hxq = T at hlen
  generalize q.dropUntil x hxq = D at hD hlen
  cases D with
  | nil => simp at hD
  | cons h r =>
    simp only [Walk.support_cons, List.tail_cons] at hD
    have hr : r.length = (r.takeUntil x hD).length + (r.dropUntil x hD).length := by
      conv_lhs => rw [← r.take_spec hD]
      rw [Walk.length_append]
    refine ⟨x, Walk.cons h (r.takeUntil x hD), Walk.cons h₀ (T.append (r.dropUntil x hD)),
      by simp, by simp, ?_⟩
    simp only [Walk.length_cons, Walk.length_append] at hlen ⊢
    omega

/-- An odd closed walk contains an odd cycle. -/
theorem exists_odd_cycle_of_odd_loop :
    ∀ (n : ℕ) {u : V} (w : G.Walk u u), w.length = n → Odd n →
      ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hw hodd
  cases w with
  | nil =>
    simp only [Walk.length_nil] at hw
    subst hw
    simp at hodd
  | cons h₀ q =>
    by_cases hq : q.IsPath
    · refine ⟨u, Walk.cons h₀ q, ?_, hw ▸ hodd⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨by simpa using hq, ?_⟩
      simp only [Walk.length_cons] at hw ⊢
      rcases Nat.lt_or_ge q.length 2 with hlt | hge
      · interval_cases hq0 : q.length
        · exact absurd (Walk.eq_of_length_eq_zero hq0 ▸ h₀) (G.loopless.irrefl _)
        · subst hw
          exact absurd hodd (by decide)
      · omega
    · obtain ⟨x, C, A, hC, hA, hsum⟩ := exists_split_of_not_isPath h₀ q hq
      rw [hw] at hsum
      rcases Nat.even_or_odd C.length with he | ho
      · have hAo : Odd A.length := by
          rcases he with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          exact ⟨b - a, by omega⟩
        exact ih A.length (by omega) A rfl hAo
      · exact ih C.length (by omega) C rfl ho

theorem length_induce {s : Set V} {u v : V} (w : G.Walk u v) (hw : ∀ x ∈ w.support, x ∈ s) :
    (w.induce s hw).length = w.length := by
  rw [← Walk.length_map (Embedding.induce s).toHom, Walk.map_induce]; rfl

/-- Every graph of chromatic number at least 3 has an odd cycle whose vertices induce a graph of
chromatic number at least 3. -/
theorem hasHighChromaticOddCycle_three (G : SimpleGraph V)
    (hG : (3 : ℕ∞) ≤ G.chromaticNumber) : Erdos640.HasHighChromaticOddCycle G 3 := by
  have hnc : ¬ G.Colorable 2 := by
    intro h2
    have h := hG.trans h2.chromaticNumber_le
    norm_num at h
  rw [two_colorable_iff_forall_loop_even] at hnc
  push Not at hnc
  obtain ⟨u, w, hw⟩ := hnc
  obtain ⟨v, c, hc, hodd⟩ := exists_odd_cycle_of_odd_loop _ w rfl (Nat.not_even_iff_odd.mp hw)
  refine ⟨v, c, hc, hodd, ?_⟩
  have h3 := (c.induce {x | x ∈ c.support} (fun _ hx => hx)).three_le_chromaticNumber_of_odd_loop
    (by rwa [length_induce])
  exact_mod_cast h3

/-- FC `Erdos640.erdos_640.variants.three`. -/
theorem three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : (3 : ℕ∞) ≤ G.chromaticNumber) : Erdos640.HasHighChromaticOddCycle G 3 :=
  hasHighChromaticOddCycle_three G hG

end ErdosSwarm.Erdos640
