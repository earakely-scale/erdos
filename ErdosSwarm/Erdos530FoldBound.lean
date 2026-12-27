import ErdosSwarm.Erdos530CliqueSum
import ErdosSwarm.Erdos530HPerfectPieces

/-!
# Erdős #530 BOUND P9dt: the fold bound

Paper: `experiments/erdos530/upper-terminal-hperfect/EP.md`, §2 and §5. The definition `HPerfect` is
that of `Erdos530HPerfect`, and the gluing lemma `HPerfect.of_clique_cover` is that of
`Erdos530CliqueSum`.

**Setting.** `V` is finite, `p : V → ℤ` is injective, and every edge `uv` of `G` has
`p u + p v ∈ S` or `|p u - p v| ∈ D`. The natural number `B ≥ 1` satisfies `|s - s₁| ≤ B` for
`s ∈ S` and `d ≤ B` for `d ∈ D`.

**Lean-checked here:**

* `exists_packing_cover_of_labels`: every finite family `F` of vertex sets that induce connected
  subgraphs has a pairwise disjoint subfamily `P` and a set `C` of at most `2 * B * |P|` vertices
  that meets every member of `F`.
* `exists_hPerfect_deletion`: there are pairwise disjoint vertex sets, each inducing a connected
  graph that is not h-perfect, and a set `C` of at most `2 * B` vertices per set, such that `G`
  minus `C` is h-perfect.
* `exists_packing_cover_of_window` and `exists_hPerfect_deletion_of_window`: the same with `2 * B`
  replaced by any bound `w` on the number of vertices in a window `r - 2 * B < fold p s₁ x ≤ r`.

**The proof.** The function `fold p s₁ x = |2 * p x - s₁|` is twice the paper's `f`. It moves by at
most `2 * B` along an edge, and a window of length `2 * B` holds at most `2 * B` vertices. Take the
set `A` in `F` whose largest value `r` is least, and put the window that ends at `r` into the cover.
A member of `F` that misses the window has all its values above `r`, so it is disjoint from `A`.
Repeat on those members. For the deletion bound, take for `F` all connected induced subgraphs that
are not h-perfect: a graph that is not h-perfect contains one, because disjoint unions of h-perfect
graphs are h-perfect.

**The hypothesis `B ≥ 1` is needed.** With `S = {s₁}` and `D = ∅` the value `B = 0` is allowed by the
other hypotheses, but a single edge already needs a cover of size 1.

**Not Lean-checked here:** any bound in terms of the packing number and the maximum degree alone,
which is open. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

/-- Let `f` move by at most `L` along each edge. A connected set with a value at most `r` and a value
at least `r` has a value in the window `(r - L, r]`. -/
lemma meets_window {G : SimpleGraph V} {f : V → ℤ} {L r : ℤ}
    (hL : ∀ u v, G.Adj u v → |f u - f v| ≤ L) {A : Set V}
    (hA : (G.induce A).Connected) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxr : f x ≤ r)
    (hL0 : 0 < L) (hyr : r ≤ f y) : ∃ z ∈ A, r - L < f z ∧ f z ≤ r := by
  by_contra hn
  push Not at hn
  have key : ∀ p q : A, (G.induce A).Walk p q → f p ≤ r → f q ≤ r - L := by
    intro p q w
    induction w with
    | @nil p => intro h; by_contra h'; exact absurd h (not_le.2 (hn p p.2 (not_le.1 h')))
    | @cons p q s h w ih =>
      intro hp
      have h1 : f p ≤ r - L := by
        by_contra h'; exact absurd hp (not_le.2 (hn p p.2 (not_le.1 h')))
      have h2 := abs_le.1 (hL p q h)
      exact ih (by linarith [h2.1])
  obtain ⟨w⟩ := hA.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have := key _ _ w hxr
  simp only at this
  linarith

/-- The greedy step for any function `f` that moves by at most `L` along each edge and has at most `w`
vertices in each window of length `L`. -/
theorem exists_packing_cover [Fintype V] [DecidableEq V] {G : SimpleGraph V} {f : V → ℤ} {L : ℤ}
    {w : ℕ} (hL : ∀ u v, G.Adj u v → |f u - f v| ≤ L) (hL0 : 0 < L)
    (hw : ∀ r, (Finset.univ.filter fun x => r - L < f x ∧ f x ≤ r).card ≤ w)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | _ n ih =>
  subst hn
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp, by simp, ∅, by simp, by simp⟩
  have hU : ∀ U ∈ F, U.Nonempty := fun U h => by
    obtain ⟨⟨x, hx⟩⟩ := (hF U h).nonempty
    exact ⟨x, hx⟩
  have hmax : ∀ U : Finset V, ∃ r : ℤ, U.Nonempty → (∀ x ∈ U, f x ≤ r) ∧ ∃ x ∈ U, f x = r := by
    intro U
    by_cases h : U.Nonempty
    · obtain ⟨x, hx, h'⟩ := U.exists_max_image f h
      exact ⟨f x, fun _ => ⟨h', x, hx, rfl⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hmax
  obtain ⟨A, hA, hmin⟩ := F.exists_min_image m hne
  obtain ⟨hA1, a, haA, ha⟩ := hm A (hU A hA)
  set W := Finset.univ.filter fun x => m A - L < f x ∧ f x ≤ m A with hW
  set F' := F.filter (Disjoint · W) with hF'
  have haW : a ∈ W := by simp [hW, ha, hL0]
  have hAF' : A ∉ F' := fun h =>
    Finset.disjoint_left.1 (Finset.mem_filter.1 h).2 haA haW
  have hlt : F'.card < F.card :=
    Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h => hAF' (h hA)⟩
  obtain ⟨P, hP, hPd, C, hC, hCF⟩ := ih _ hlt F' (fun U h => hF U (Finset.mem_filter.1 h).1) rfl
  have hdis : ∀ U ∈ F', Disjoint A U := by
    intro U hUF
    obtain ⟨hUF, hUW⟩ := Finset.mem_filter.1 hUF
    refine Finset.disjoint_left.2 fun x hxA hxU => ?_
    obtain ⟨-, y, hy, hy'⟩ := hm U (hU U hUF)
    obtain ⟨z, hz, h1, h2⟩ := meets_window hL (hF U hUF) hxU hy (hA1 x hxA) hL0
      (hy' ▸ hmin U hUF)
    exact Finset.disjoint_left.1 hUW hz (by simp [hW, h1, h2])
  refine ⟨insert A P, Finset.insert_subset hA (hP.trans (Finset.filter_subset _ _)), ?_,
    W ∪ C, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hPd.insert fun U h _ => hdis U (hP h)
  · rw [Finset.card_insert_of_notMem fun h => hAF' (hP h)]
    calc (W ∪ C).card ≤ W.card + C.card := Finset.card_union_le _ _
      _ ≤ w + w * P.card := Nat.add_le_add (hw _) hC
      _ = w * (P.card + 1) := by ring
  · intro U h hd
    rw [Finset.disjoint_union_right] at hd
    exact hCF U (Finset.mem_filter.2 ⟨h, hd.1⟩) hd.2

/-- A vertex set whose induced graph is not h-perfect contains one whose induced graph is connected
and not h-perfect. -/
lemma exists_connected_of_not_hPerfect [Fintype V] {G : SimpleGraph V} (U : Finset V)
    (hU : ¬ HPerfect (G.induce (U : Set V))) :
    ∃ A ⊆ U, (G.induce (A : Set V)).Connected ∧ ¬ HPerfect (G.induce (A : Set V)) := by
  classical
  induction hn : U.card using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  subst hn
  by_cases hc : (G.induce (U : Set V)).Connected
  · exact ⟨U, subset_rfl, hc, hU⟩
  have hne : Nonempty (U : Set V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hU (hPerfect_of_coloring_bool (Coloring.mk (fun _ => true) fun {v} => h.elim v))
  have hnp : ¬ (G.induce (U : Set V)).Preconnected := fun h => hc ⟨h⟩
  unfold SimpleGraph.Preconnected at hnp
  push Not at hnp
  obtain ⟨a, b, hab⟩ := hnp
  let A : Set (U : Set V) := {v | (G.induce (U : Set V)).Reachable a v}
  have : ¬ (HPerfect ((G.induce (U : Set V)).induce A) ∧
      HPerfect ((G.induce (U : Set V)).induce Aᶜ)) := fun h =>
    hU (.of_clique_cover (A := A) (B := Aᶜ) (by simp) (fun x hx => absurd hx.1 hx.2)
      (fun x hx y hy hxy => hy.1 (hx.1.trans hxy.reachable)) h.1 h.2)
  have step : ∀ (B : Set (U : Set V)) (c : (U : Set V)), c ∉ B →
      ¬ HPerfect ((G.induce (U : Set V)).induce B) →
      ∃ A ⊆ U, (G.induce (A : Set V)).Connected ∧ ¬ HPerfect (G.induce (A : Set V)) := by
    intro B c hcB hB
    let U' : Finset V := U.filter fun v => ∃ h : v ∈ (U : Set V), (⟨v, h⟩ : (U : Set V)) ∈ B
    have hlt : U'.card < U.card := Finset.card_lt_card
      ⟨Finset.filter_subset _ _, fun h => hcB (Finset.mem_filter.1 (h c.2)).2.2⟩
    obtain ⟨A, hA, h⟩ := ih _ hlt U' (fun h => hB (h.of_embedding
      ⟨⟨fun x => ⟨x.1.1, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨x.1.2, x.1.2, x.2⟩)⟩,
        fun x y hxy => Subtype.ext (Subtype.ext (by simpa using hxy))⟩, Iff.rfl⟩)) rfl
    exact ⟨A, hA.trans (Finset.filter_subset _ _), h⟩
  rcases not_and_or.1 this with h | h
  · exact step A b hab h
  · exact step Aᶜ a (fun h => h (Reachable.refl a)) h

/-- Twice the distance from the site `p x` to the centre `s₁ / 2`. -/
def fold (p : V → ℤ) (s₁ : ℤ) (x : V) : ℤ := |2 * p x - s₁|

/-- Along an edge with a label in `S` or `D` the fold moves by at most `2 * B`. -/
lemma abs_fold_sub_le {G : SimpleGraph V} {p : V → ℤ} {S D : Set ℤ} {s₁ : ℤ} {B : ℕ}
    (hS : ∀ s ∈ S, |s - s₁| ≤ B) (hD : ∀ d ∈ D, d ≤ B)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D) (u v : V) (h : G.Adj u v) :
    |fold p s₁ u - fold p s₁ v| ≤ 2 * B := by
  unfold fold
  rcases hG u v h with h | h
  · have := abs_le.1 (hS _ h)
    rw [abs_le]
    rcases abs_cases (2 * p u - s₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (2 * p v - s₁) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> constructor <;> linarith
  · have := abs_le.1 (hD _ h)
    rw [abs_le]
    rcases abs_cases (2 * p u - s₁) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases (2 * p v - s₁) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> constructor <;> linarith

/-- A window of length `2 * B` holds at most `2 * B` vertices. -/
lemma window_card [Fintype V] {p : V → ℤ} (hp : Function.Injective p) (s₁ : ℤ) (B : ℕ) (r : ℤ) :
    (Finset.univ.filter fun x => r - 2 * B < fold p s₁ x ∧ fold p s₁ x ≤ r).card ≤ 2 * B := by
  classical
  have h1 : (Finset.univ.filter fun x => r - 2 * B < fold p s₁ x ∧ fold p s₁ x ≤ r).image p ⊆
      Finset.Ioc ((r + s₁) / 2 - B) ((r + s₁) / 2) ∪
        Finset.Ico (-((r - s₁) / 2)) (-((r - s₁) / 2) + B) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have hx := (Finset.mem_filter.1 hx).2
    unfold fold at hx
    rw [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Ico]
    rcases abs_cases (2 * p x - s₁) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
  rw [← Finset.card_image_of_injective _ hp]
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  simp only [Int.card_Ioc, Int.card_Ico]
  omega

section Labels

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {p : V → ℤ} {S D : Set ℤ} {s₁ : ℤ} {B : ℕ}

/-- The fold bound with the window count `w` (EP.md §2). -/
theorem exists_packing_cover_of_window {w : ℕ} (hB : 0 < B)
    (hS : ∀ s ∈ S, |s - s₁| ≤ B) (hD : ∀ d ∈ D, d ≤ B)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D)
    (hw : ∀ r, (Finset.univ.filter fun x => r - 2 * B < fold p s₁ x ∧ fold p s₁ x ≤ r).card ≤ w)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C :=
  exists_packing_cover (abs_fold_sub_le hS hD hG) (by positivity) hw F hF

/-- **Result 1, the fold bound.** Every finite family of connected vertex sets has a pairwise disjoint
subfamily `P` and a cover of at most `2 * B * |P|` vertices. -/
theorem exists_packing_cover_of_labels (hp : Function.Injective p) (hB : 0 < B)
    (hS : ∀ s ∈ S, |s - s₁| ≤ B) (hD : ∀ d ∈ D, d ≤ B)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D)
    (F : Finset (Finset V)) (hF : ∀ U ∈ F, (G.induce (U : Set V)).Connected) :
    ∃ P ⊆ F, (P : Set (Finset V)).PairwiseDisjoint id ∧
      ∃ C : Finset V, C.card ≤ 2 * B * P.card ∧ ∀ U ∈ F, ¬ Disjoint U C :=
  exists_packing_cover_of_window hB hS hD hG (window_card hp s₁ B) F hF

/-- The deletion bound with the window count `w` (EP.md §5). -/
theorem exists_hPerfect_deletion_of_window {w : ℕ} (hB : 0 < B)
    (hS : ∀ s ∈ S, |s - s₁| ≤ B) (hD : ∀ d ∈ D, d ≤ B)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D)
    (hw : ∀ r, (Finset.univ.filter fun x => r - 2 * B < fold p s₁ x ∧ fold p s₁ x ≤ r).card ≤ w) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ P, (G.induce (U : Set V)).Connected ∧ ¬ HPerfect (G.induce (U : Set V))) ∧
      ∃ C : Finset V, C.card ≤ w * P.card ∧ HPerfect (G.induce {v | v ∉ C}) := by
  classical
  obtain ⟨P, hP, hd, C, hC, h⟩ := exists_packing_cover_of_window hB hS hD hG hw
    (Finset.univ.filter fun U : Finset V =>
      (G.induce (U : Set V)).Connected ∧ ¬ HPerfect (G.induce (U : Set V)))
    fun U hU => (Finset.mem_filter.1 hU).2.1
  refine ⟨P, hd, fun U hU => (Finset.mem_filter.1 (hP hU)).2, C, hC, ?_⟩
  by_contra hn
  have e : {v | v ∉ C} = ((Cᶜ : Finset V) : Set V) := by ext; simp
  rw [e] at hn
  obtain ⟨A, hA, hA'⟩ := exists_connected_of_not_hPerfect _ hn
  exact h A (Finset.mem_filter.2 ⟨Finset.mem_univ _, hA'⟩)
    (Finset.disjoint_left.2 fun x hx => Finset.mem_compl.1 (hA hx))

/-- **Result 2, the deletion bound.** Deleting at most `2 * B` vertices for each set of a packing of
connected, not h-perfect induced subgraphs leaves an h-perfect graph. -/
theorem exists_hPerfect_deletion (hp : Function.Injective p) (hB : 0 < B)
    (hS : ∀ s ∈ S, |s - s₁| ≤ B) (hD : ∀ d ∈ D, d ≤ B)
    (hG : ∀ u v, G.Adj u v → p u + p v ∈ S ∨ |p u - p v| ∈ D) :
    ∃ P : Finset (Finset V), (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ U ∈ P, (G.induce (U : Set V)).Connected ∧ ¬ HPerfect (G.induce (U : Set V))) ∧
      ∃ C : Finset V, C.card ≤ 2 * B * P.card ∧ HPerfect (G.induce {v | v ∉ C}) :=
  exists_hPerfect_deletion_of_window hB hS hD hG (window_card hp s₁ B)

end Labels

end ErdosSwarm.Erdos530HPerfect
