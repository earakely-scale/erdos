import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import ErdosSwarm.Erdos530Occupancy

/-!
# Monochromatic subsets and quadruples with a marked triple, for Erdős problem 530

The finite counting step before the triple-conditioned projection estimate of
`experiments/erdos530/lower-middle-energy2/box-occupancy/NOTES.md`. For a finite set `A` and a
map `f` (in the application, a random linear map into a plane over a finite field), the
colliding `k`-subsets are the `k`-subsets of `A` on which `f` takes a single value; they are
`monoSubsets A f k`, the `C_k` of the task.

* `card_monoSubsets`: for `k > 0`, `|C_k| = ∑ b ∈ A.image f, C(|f⁻¹(b) ∩ A|, k)`. So the numbers
  of colliding pairs, triples and quadruples are the sums of `C(m, 2)`, `C(m, 3)`, `C(m, 4)`
  over the fibre sizes `m`: the `T` and `Q` of the fibre inequality `3T² ≤ U(3T + 4Q)`.
* `succ_mul_card_monoSubsets_succ`: for `k > 0`,
  `(k + 1)·|C_{k+1}| = ∑ V ∈ C_k, |{a ∈ A \ V : f a ∈ f(V)}|`: a colliding `(k+1)`-subset with
  one marked point is a colliding `k`-subset together with a further point of its fibre.
* `four_mul_card_monoSubsets_four`: the case `k = 3`, which is the identity that the
  conditioning on a colliding triple starts from: `4·Q` is the sum, over colliding triples,
  of the number of fourth points that fall into the triple's cell.

Both statements need `k > 0`: `C_0` is empty (the image of `∅` has no element), while
`1·|C_1| = |A|`; see `card_monoSubsets_zero` and `card_monoSubsets_one`.

Everything here is a finite count. No random map, no Sidon property and no estimate is used
or proved.
-/

namespace ErdosSwarm.Erdos530Monochromatic

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The colliding `k`-subsets of `A`: the `k`-element subsets on which `f` takes exactly one
value. This is `C_k`. -/
def monoSubsets (A : Finset α) (f : α → β) (k : ℕ) : Finset (Finset α) :=
  (A.powersetCard k).filter fun V => (V.image f).card = 1

/-- The fibre of `f` over `b` inside `A`. -/
def fibre (A : Finset α) (f : α → β) (b : β) : Finset α := A.filter fun a => f a = b

/-- The points of `A` outside `V` that `f` sends into `f(V)`: the ways to extend a colliding
subset `V` by one more point of the same cell. -/
def extensions (A : Finset α) (f : α → β) (V : Finset α) : Finset α :=
  (A \ V).filter fun a => f a ∈ V.image f

omit [DecidableEq α] in
theorem mem_monoSubsets {A : Finset α} {f : α → β} {k : ℕ} {V : Finset α} :
    V ∈ monoSubsets A f k ↔ (V ⊆ A ∧ V.card = k) ∧ (V.image f).card = 1 := by
  simp [monoSubsets, mem_powersetCard]

omit [DecidableEq α] in
/-- A nonempty subset of the fibre over `b` has image `{b}`. -/
private theorem image_eq_singleton {A : Finset α} {f : α → β} {b : β} {V : Finset α}
    (hV : V ⊆ fibre A f b) (hne : V.Nonempty) : V.image f = {b} := by
  ext y
  simp only [mem_image, mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_filter.mp (hV hx)).2
  · rintro rfl
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, ha, (mem_filter.mp (hV ha)).2⟩

omit [DecidableEq α] in
private theorem nonempty_of_card {k : ℕ} (hk : 0 < k) {V : Finset α} (hV : V.card = k) :
    V.Nonempty := by
  rw [← card_pos]
  omega

/-- For `k > 0`, a colliding `k`-subset is a `k`-subset of one fibre. -/
theorem monoSubsets_eq_biUnion (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) :
    monoSubsets A f k = (A.image f).biUnion fun b => (fibre A f b).powersetCard k := by
  ext V
  simp only [mem_monoSubsets, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨⟨hVA, hVk⟩, h1⟩
    obtain ⟨b, hb⟩ := card_eq_one.mp h1
    have hmem : ∀ x ∈ V, f x = b := by
      intro x hx
      have : f x ∈ V.image f := mem_image_of_mem f hx
      rw [hb] at this
      exact mem_singleton.mp this
    obtain ⟨a, ha⟩ := nonempty_of_card hk hVk
    exact ⟨b, mem_image.mpr ⟨a, hVA ha, hmem a ha⟩,
      fun x hx => mem_filter.mpr ⟨hVA hx, hmem x hx⟩, hVk⟩
  · rintro ⟨b, -, hVb, hVk⟩
    refine ⟨⟨fun x hx => (mem_filter.mp (hVb hx)).1, hVk⟩, ?_⟩
    rw [image_eq_singleton hVb (nonempty_of_card hk hVk), card_singleton]

omit [DecidableEq α] in
/-- For `k > 0`, the families of `k`-subsets of distinct fibres are disjoint. -/
theorem pairwiseDisjoint_powersetCard_fibre (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k)
    (S : Set β) : S.PairwiseDisjoint fun b => (fibre A f b).powersetCard k := by
  intro b _ c _ hbc
  rw [Function.onFun, disjoint_left]
  intro V hVb hVc
  rw [mem_powersetCard] at hVb hVc
  have hne := nonempty_of_card hk hVb.2
  have h := (image_eq_singleton hVb.1 hne).symm.trans (image_eq_singleton hVc.1 hne)
  exact hbc (singleton_injective h)

/-- **Counting colliding subsets.** For `k > 0`, the number of `k`-subsets of `A` on which `f`
is constant is the sum of `C(m, k)` over the sizes `m` of the fibres of `f` on `A`. -/
theorem card_monoSubsets (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) :
    (monoSubsets A f k).card = ∑ b ∈ A.image f, ((fibre A f b).card).choose k := by
  rw [monoSubsets_eq_biUnion A f hk,
    card_biUnion (pairwiseDisjoint_powersetCard_fibre A f hk _)]
  simp only [card_powersetCard]

/-- The same count over any set of cells that contains the image: empty cells count zero.
This is the form that matches a profile `m : ι → ℕ` of cell sizes summed over all cells. -/
theorem card_monoSubsets_of_subset (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k)
    {S : Finset β} (hS : A.image f ⊆ S) :
    (monoSubsets A f k).card = ∑ b ∈ S, ((fibre A f b).card).choose k := by
  rw [card_monoSubsets A f hk]
  refine sum_subset hS fun b _ hb => ?_
  have h0 : fibre A f b = ∅ := by
    rw [fibre, filter_eq_empty_iff]
    intro a ha hab
    exact hb (mem_image.mpr ⟨a, ha, hab⟩)
  rw [h0, card_empty, Nat.choose_eq_zero_of_lt hk]

/-- The count over all cells of a finite target. -/
theorem card_monoSubsets_univ [Fintype β] (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) :
    (monoSubsets A f k).card = ∑ b, ((fibre A f b).card).choose k :=
  card_monoSubsets_of_subset A f hk (subset_univ _)

omit [DecidableEq α] in
/-- No `0`-subset is colliding: the image of the empty set has no element. -/
theorem card_monoSubsets_zero (A : Finset α) (f : α → β) : (monoSubsets A f 0).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro V hV
  obtain ⟨⟨-, hV0⟩, h1⟩ := mem_monoSubsets.mp hV
  rw [card_eq_zero.mp hV0] at h1
  simp at h1

/-- Every singleton is colliding. -/
theorem card_monoSubsets_one (A : Finset α) (f : α → β) : (monoSubsets A f 1).card = A.card := by
  rw [card_monoSubsets A f Nat.one_pos]
  simp only [Nat.choose_one_right]
  exact (card_eq_sum_card_image f A).symm

omit [DecidableEq α] in
/-- There is no colliding `k`-subset when `k` exceeds the size of `A`. -/
theorem card_monoSubsets_of_card_lt (A : Finset α) (f : α → β) {k : ℕ} (hk : A.card < k) :
    (monoSubsets A f k).card = 0 := by
  rw [monoSubsets, powersetCard_eq_empty.mpr hk, filter_empty, card_empty]

/-- A colliding subset inside the fibre over `b` is extended exactly by the other points of
that fibre. -/
private theorem card_extensions {A : Finset α} {f : α → β} {b : β} {k : ℕ} (hk : 0 < k)
    {V : Finset α} (hV : V ∈ (fibre A f b).powersetCard k) :
    (extensions A f V).card = (fibre A f b).card - k := by
  rw [mem_powersetCard] at hV
  have hext : extensions A f V = fibre A f b \ V := by
    ext a
    simp only [extensions, fibre, image_eq_singleton hV.1 (nonempty_of_card hk hV.2), mem_filter,
      mem_sdiff, mem_singleton]
    tauto
  rw [hext, card_sdiff_of_subset hV.1, hV.2]

/-- The extension count of one colliding subset: together with the `k` points of `V` the
extensions fill the cell of `V`, which is the fibre through any point `a` of `V`. -/
theorem card_extensions_add (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) {V : Finset α}
    (hV : V ∈ monoSubsets A f k) {a : α} (ha : a ∈ V) :
    (extensions A f V).card + k = (fibre A f (f a)).card := by
  rw [monoSubsets_eq_biUnion A f hk, mem_biUnion] at hV
  obtain ⟨b, -, hVb⟩ := hV
  have hab : f a = b := (mem_filter.mp ((mem_powersetCard.mp hVb).1 ha)).2
  have hle : k ≤ (fibre A f b).card := by
    rw [← (mem_powersetCard.mp hVb).2]
    exact card_le_card (mem_powersetCard.mp hVb).1
  rw [card_extensions hk hVb, hab]
  omega

/-- **A colliding `(k+1)`-subset with a marked point.** For `k > 0`, `k + 1` times the number
of colliding `(k+1)`-subsets is the sum, over the colliding `k`-subsets `V`, of the number of
points of `A` outside `V` that fall into the cell of `V`. (Marking a point `a` of a colliding
`(k+1)`-subset `W` and erasing it gives the pair `(W.erase a, a)`; inserting `a` inverts this.
The proof below counts both sides fibre by fibre instead.) -/
theorem succ_mul_card_monoSubsets_succ (A : Finset α) (f : α → β) {k : ℕ} (hk : 0 < k) :
    (k + 1) * (monoSubsets A f (k + 1)).card =
      ∑ V ∈ monoSubsets A f k, (extensions A f V).card := by
  rw [card_monoSubsets A f k.succ_pos, monoSubsets_eq_biUnion A f hk,
    sum_biUnion (pairwiseDisjoint_powersetCard_fibre A f hk _), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun V hV => card_extensions hk hV, sum_const, card_powersetCard,
    Nat.nsmul_eq_mul, mul_comm, Nat.choose_succ_right_eq]

/-- **Quadruples with a marked triple.** Four times the number of colliding quadruples is the
sum, over the colliding triples, of the number of fourth points in the triple's cell. -/
theorem four_mul_card_monoSubsets_four (A : Finset α) (f : α → β) :
    4 * (monoSubsets A f 4).card = ∑ V ∈ monoSubsets A f 3, (extensions A f V).card :=
  succ_mul_card_monoSubsets_succ A f (by norm_num : 0 < 3)

/-! ### The two identities in unfolded form

The statements of the task, written without the definitions above. -/

/-- `card_monoSubsets` with `C_k` and the fibres written out. -/
theorem card_filter_powersetCard_image_card_eq_one (A : Finset α) (f : α → β) {k : ℕ}
    (hk : 0 < k) :
    ((A.powersetCard k).filter fun V => (V.image f).card = 1).card =
      ∑ b ∈ A.image f, ((A.filter fun a => f a = b).card).choose k :=
  card_monoSubsets A f hk

/-- `four_mul_card_monoSubsets_four` with `C_3`, `C_4` and the extension sets written out. -/
theorem four_mul_card_colliding_quadruples (A : Finset α) (f : α → β) :
    4 * ((A.powersetCard 4).filter fun V => (V.image f).card = 1).card =
      ∑ V ∈ (A.powersetCard 3).filter fun V => (V.image f).card = 1,
        ((A \ V).filter fun a => f a ∈ V.image f).card :=
  four_mul_card_monoSubsets_four A f

/-! ### The collision moments of the fibre inequality

With `m b` the size of the cell `b`, the colliding triples and quadruples are counted by
`T = ∑ C(m b, 3)` and `Q = ∑ C(m b, 4)`, and the colliding pairs by `∑ C(m b, 2)`; the
accepted `Erdos530Occupancy.three_mul_choose_three` then gives `3T = ∑ m b · surplus (m b)`. -/

/-- Three times the number of colliding triples, through the surplus of each cell. -/
theorem three_mul_card_monoSubsets_three (A : Finset α) (f : α → β) :
    3 * (monoSubsets A f 3).card =
      ∑ b ∈ A.image f, (fibre A f b).card * Erdos530Occupancy.surplus (fibre A f b).card := by
  rw [card_monoSubsets A f (by norm_num : 0 < 3), mul_sum]
  exact sum_congr rfl fun b _ => Erdos530Occupancy.three_mul_choose_three _

/-! ### Instances -/

/-- The empty set: both sides of both identities are zero, for every `k > 0`. -/
example (f : α → β) {k : ℕ} (hk : 0 < k) : (monoSubsets (∅ : Finset α) f k).card = 0 := by
  rw [card_monoSubsets _ f hk]
  simp

example (f : α → β) :
    ∑ V ∈ monoSubsets (∅ : Finset α) f 3, (extensions ∅ f V).card = 0 := by
  rw [← four_mul_card_monoSubsets_four, card_monoSubsets_of_card_lt _ f (by simp)]

/-- `range 7` in two cells, `{0, 1, 2}` and `{3, 4, 5, 6}`: five colliding triples (one in the
first cell, four in the second), one colliding quadruple, and four extensions in total. -/
example : (monoSubsets (range 7) (fun a => decide (a < 3)) 3).card = 5 := by decide

example : (monoSubsets (range 7) (fun a => decide (a < 3)) 4).card = 1 := by decide

example :
    ∑ V ∈ monoSubsets (range 7) (fun a => decide (a < 3)) 3,
      (extensions (range 7) (fun a => decide (a < 3)) V).card = 4 := by
  rw [← four_mul_card_monoSubsets_four]
  decide

/-- The same three numbers from the fibre sizes `3` and `4`:
`C(3,3) + C(4,3) = 5`, `C(3,4) + C(4,4) = 1`. -/
example : (Nat.choose 3 3 + Nat.choose 4 3, Nat.choose 3 4 + Nat.choose 4 4) = (5, 1) := by decide

/-- The constant map on five points: `4·C(5,4) = 20`, and each of the `C(5,3) = 10` triples
has the two remaining points as extensions. -/
example : 4 * (monoSubsets (range 5) (fun _ => ()) 4).card = 20 := by decide

example :
    ∑ V ∈ monoSubsets (range 5) (fun _ => ()) 3, (extensions (range 5) (fun _ => ()) V).card
      = 20 := by
  decide

/-- An injective map has no colliding pair. -/
example (A : Finset α) (f : α → β) (hf : Set.InjOn f A) : (monoSubsets A f 2).card = 0 := by
  rw [card_monoSubsets A f (by norm_num : 0 < 2)]
  refine sum_eq_zero fun b _ => Nat.choose_eq_zero_of_lt ?_
  have : (fibre A f b).card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    rw [fibre, mem_filter] at hx hy
    exact hf hx.1 hy.1 (hx.2.trans hy.2.symm)
  omega

/-- The marked identity is false at `k = 0` on a nonempty set: the left side is `|A|` and the
right side is an empty sum. So the hypothesis `0 < k` cannot be dropped. -/
example :
    (0 + 1) * (monoSubsets (range 2) (fun _ => ()) (0 + 1)).card ≠
      ∑ V ∈ monoSubsets (range 2) (fun _ => ()) 0, (extensions (range 2) (fun _ => ()) V).card := by
  decide

end ErdosSwarm.Erdos530Monochromatic
