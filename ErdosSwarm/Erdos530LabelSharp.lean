import ErdosSwarm.Erdos530HPerfect
import ErdosSwarm.Erdos530M1

/-!
# Four label sets that do not force h-perfection (Erdős #530)

`experiments/erdos530/upper-marginal-sharp/terminal/THREE_SUMS.md` lists label sets of sums and
differences for which every labelled graph on integer sites is h-perfect. This module checks that
the numbers of sums and differences in that list cannot be increased. `ForcesHPerfect a b` says
that every graph on a finite set of integers whose edges `uv` all have `u + v` in a set of at most
`a` sums, or `|u - v|` in a set of at most `b` differences, is h-perfect.

* `not_hPerfect_m1`: the graph `m1` of `ErdosSwarm.Erdos530M1` (`M1` of REALIZE.md) is not
  h-perfect.
* `not_forcesHPerfect_four_zero`, `not_forcesHPerfect_three_one`, `not_forcesHPerfect_one_two`,
  `not_forcesHPerfect_zero_three`: four sums, three sums and a difference, one sum and two
  differences, and three differences do not force h-perfection. Each is shown by placing `m1` on
  six integer sites.
* `ForcesHPerfect.bounds`: if `ForcesHPerfect a b` holds, then `a ≤ 3` and `b = 0`, or `a ≤ 2`
  and `b ≤ 1`, or `a = 0` and `b ≤ 2`.

The converse of `ForcesHPerfect.bounds` is not proved in this module. Nothing here says which
labels occur on terminal graphs, and no bound for Erdős #530 changes.
-/

namespace ErdosSwarm.Erdos530HPerfect

open SimpleGraph ErdosSwarm.Erdos530M1

/-- Every edge of `G` has its sum in `S` or its absolute difference in `D`. -/
def Labelled (S D : Finset ℤ) {U : Finset ℤ} (G : SimpleGraph U) : Prop :=
  ∀ u v : U, G.Adj u v → (u : ℤ) + v ∈ S ∨ |(u : ℤ) - v| ∈ D

/-- Every graph on integer sites labelled by at most `a` sums and at most `b` differences is
h-perfect. -/
def ForcesHPerfect (a b : ℕ) : Prop :=
  ∀ S D : Finset ℤ, S.card ≤ a → D.card ≤ b →
    ∀ (U : Finset ℤ) (G : SimpleGraph U), Labelled S D G → HPerfect G

/-- `M1` is not h-perfect: the point with `2/3` at vertex `0` and `1/3` elsewhere satisfies the
clique and odd-cycle rows, but has mass `7/3`, while stable sets have at most two vertices. -/
theorem not_hPerfect_m1 : ¬ HPerfect m1 := by
  refine not_hPerfect_of_cert (x := fun v => if v = 0 then 2 / 3 else 1 / 3) ⟨?_, ?_, ?_⟩
    (fun _ => 1) ?_
  · intro v; split_ifs <;> norm_num
  · intro K hK
    have h : ∀ K : Finset (Fin 6), (∀ a ∈ K, ∀ b ∈ K, a ≠ b → m1.Adj a b) →
        ∑ v ∈ K, (if v = 0 then 2 else 1) ≤ 3 := by decide +kernel
    have h1 := h K fun a ha b hb hab => hK ha hb hab
    have h2 : (∑ v ∈ K, (if v = 0 then 2 / 3 else 1 / 3 : ℚ)) =
        ((∑ v ∈ K, (if v = 0 then 2 else 1) : ℕ) : ℚ) / 3 := by
      push_cast; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun v _ => by split_ifs <;> norm_num
    rw [h2]
    have : ((∑ v ∈ K, (if v = 0 then 2 else 1) : ℕ) : ℚ) ≤ 3 := by exact_mod_cast h1
    linarith
  · intro v c hc ho
    have key : ∀ l : List (Fin 6), (l.map fun v => (if v = 0 then 2 / 3 else 1 / 3 : ℚ)).sum =
        (l.length + l.count 0) / 3 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.count_cons]
        by_cases h : a = 0 <;> simp [h] <;> ring
    rw [key]
    have hl : c.support.tail.length = c.length := by simp
    have hn : c.support.tail.count 0 ≤ 1 := List.nodup_iff_count_le_one.1 hc.support_nodup 0
    have h3 := hc.three_le_length
    rw [hl]
    rcases h3.eq_or_lt with h3 | h3
    · have h0 : c.support.tail.count 0 = 0 := by
        clear key hl hn hc ho
        match c, h3 with
        | .cons (v := a) h1 (.cons (v := b) h2 (.cons h4 .nil)), _ =>
          have : ∀ v a b : Fin 6, m1.Adj v a → m1.Adj a b → m1.Adj b v →
              [a, b, v].count 0 = 0 := by decide +kernel
          simpa using this _ _ _ h1 h2 h4
      rw [h0, ← h3]; norm_num
    · have h5 : 5 ≤ c.length := by obtain ⟨k, hk⟩ := ho; omega
      have h5' : (5 : ℚ) ≤ c.length := by exact_mod_cast h5
      have hn' : (c.support.tail.count 0 : ℚ) ≤ 1 := by exact_mod_cast hn
      linarith
  · intro S hS
    have h1 : S.card ≤ 2 := m1_alpha S hS
    have h2 : (S.card : ℚ) ≤ 2 := by exact_mod_cast h1
    simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
    linarith

/-- If `m1` can be placed injectively on integer sites with at most `a` sums and `b` differences
labelling its edges, then `ForcesHPerfect a b` fails. -/
theorem not_forces_of_sites {a b : ℕ} (S D : Finset ℤ) (hS : S.card ≤ a) (hD : D.card ≤ b)
    (p : Fin 6 → ℤ) (hp : Function.Injective p)
    (h : ∀ u v, m1.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D) : ¬ ForcesHPerfect a b := by
  intro H
  let U : Finset ℤ := Finset.univ.image p
  let q : Fin 6 ↪ U := ⟨fun i => ⟨p i, by simp [U]⟩, fun i j e => hp (congrArg Subtype.val e)⟩
  refine not_hPerfect_m1 ((H S D hS hD U (m1.map q) ?_).of_embedding (Embedding.map q m1))
  rintro _ _ ⟨-, u, v, huv, rfl, rfl⟩
  exact h u v huv

/-- Four sums do not force h-perfection: `m1` with sums `3, 5, 6, 7`. -/
theorem not_forcesHPerfect_four_zero : ¬ ForcesHPerfect 4 0 :=
  not_forces_of_sites {3, 5, 6, 7} ∅ (by decide +kernel) (by decide +kernel)
    ![0, 1, 4, 3, 5, 2] (by decide +kernel) (by decide +kernel)

/-- Three sums and a difference do not force h-perfection: `m1` with sums `3, 5, 6` and
difference `1`. -/
theorem not_forcesHPerfect_three_one : ¬ ForcesHPerfect 3 1 :=
  not_forces_of_sites {3, 5, 6} {1} (by decide +kernel) (by decide +kernel)
    ![0, 1, 2, 3, 5, 4] (by decide +kernel) (by decide +kernel)

/-- One sum and two differences do not force h-perfection: `m1` with sum `5` and differences
`1, 2`. -/
theorem not_forcesHPerfect_one_two : ¬ ForcesHPerfect 1 2 :=
  not_forces_of_sites {5} {1, 2} (by decide +kernel) (by decide +kernel)
    ![0, 1, 3, 5, 2, 4] (by decide +kernel) (by decide +kernel)

/-- Three differences do not force h-perfection: `m1` with differences `1, 2, 4`. -/
theorem not_forcesHPerfect_zero_three : ¬ ForcesHPerfect 0 3 :=
  not_forces_of_sites ∅ {1, 2, 4} (by decide +kernel) (by decide +kernel)
    ![0, 1, 5, 4, 2, 3] (by decide +kernel) (by decide +kernel)

/-- `ForcesHPerfect` passes to smaller numbers of labels. -/
theorem ForcesHPerfect.mono {a b a' b' : ℕ} (h : ForcesHPerfect a b) (ha : a' ≤ a)
    (hb : b' ≤ b) : ForcesHPerfect a' b' :=
  fun S D hS hD => h S D (hS.trans ha) (hD.trans hb)

/-- If `a` sums and `b` differences force h-perfection, then `(a, b)` lies below `(3, 0)`,
`(2, 1)` or `(0, 2)`. The converse is not proved here. -/
theorem ForcesHPerfect.bounds {a b : ℕ} (h : ForcesHPerfect a b) :
    (a ≤ 3 ∧ b = 0) ∨ (a ≤ 2 ∧ b ≤ 1) ∨ (a = 0 ∧ b ≤ 2) := by
  by_contra hne
  have hcases : 4 ≤ a ∨ (3 ≤ a ∧ 1 ≤ b) ∨ (1 ≤ a ∧ 2 ≤ b) ∨ 3 ≤ b := by omega
  rcases hcases with h4 | ⟨h3, h1⟩ | ⟨h1, h2⟩ | h3
  · exact not_forcesHPerfect_four_zero (h.mono h4 (Nat.zero_le b))
  · exact not_forcesHPerfect_three_one (h.mono h3 h1)
  · exact not_forcesHPerfect_one_two (h.mono h1 h2)
  · exact not_forcesHPerfect_zero_three (h.mono (Nat.zero_le a) h3)

end ErdosSwarm.Erdos530HPerfect
