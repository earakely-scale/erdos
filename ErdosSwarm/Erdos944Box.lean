import ErdosSwarm.Erdos944LargeK
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-!
# Far pairs in integer boxes for Erdős #944

For `s ≥ 2`, label more than `s^(d+1)` sites injectively by integer vectors in dimension `d+1`.
At least `s^d` unordered pairs differ by at least `s` in some coordinate. Slice at a coordinate
of large span. The two outer pieces give all their cross pairs, and the middle piece has only
`(s-1)*s^d` possible codes from its slice level and the other coordinate residues.

This is the slice proof of the integer-box estimate used by the binary and square constructions
in `experiments/erdos944/large-k/large-k.tex` (swarm task t-57b9c4d87d, slice argument in
entry 18657). The final theorem applies the estimate after lifting around a clean vertex.
-/

namespace ErdosSwarm.Erdos944.LargeK

universe u

variable {V : Type*} {d s : ℕ}

/-- Two integer vectors differ by at least the tile side in some coordinate. -/
def Far (s : ℕ) (x y : Fin d → ℤ) : Prop := ∃ i, (s : ℤ) ≤ |x i - y i|

instance (s : ℕ) (x y : Fin d → ℤ) : Decidable (Far s x y) := by
  unfold Far
  infer_instance

private theorem far_symm (s : ℕ) (z : V → Fin d → ℤ) :
    Std.Symm (fun x y => Far s (z x) (z y)) where
  symm x y := by
    rintro ⟨i, hi⟩
    exact ⟨i, (abs_sub_comm (z x i) (z y i)) ▸ hi⟩

/-- The unordered far pairs spanned by a finset of labeled sites. -/
def farPairs (s : ℕ) (z : V → Fin d → ℤ) (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (· ∈ Sym2.fromRel (far_symm s z))

@[simp] theorem mem_farPairs {z : V → Fin d → ℤ} {S : Finset V} {x y : V} :
    s(x, y) ∈ farPairs s z S ↔ x ∈ S ∧ y ∈ S ∧ Far s (z x) (z y) := by
  simp only [farPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, and_assoc]
  rfl

open Classical in
/-- A computable far-pair finset agrees with the existential description of unordered pairs. -/
theorem farPairs_eq_filter (s : ℕ) (S : Finset (Fin d → ℤ)) :
    farPairs s id S = S.sym2.filter (fun e => ∃ x y : Fin d → ℤ,
      e = s(x, y) ∧ ∃ i, (s : ℤ) ≤ |x i - y i|) := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [farPairs, Finset.mem_filter]
    apply and_congr_right
    intro _
    change Far s x y ↔ _
    constructor
    · exact fun h => ⟨x, y, rfl, h⟩
    · rintro ⟨a, b, he, h⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (far_symm s id).symm _ _ h

private theorem far_of_same_residues {z : V → Fin d → ℤ} {S : Finset V}
    (hinj : Set.InjOn z S) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (heq : ∀ i, (z x i : ZMod s) = (z y i : ZMod s)) : Far s (z x) (z y) := by
  by_contra h
  apply hne (hinj hx hy (funext fun i => ?_))
  have hlt : |z x i - z y i| < (s : ℤ) := lt_of_not_ge (fun hge => h ⟨i, hge⟩)
  have hz : ((z x i - z y i : ℤ) : ZMod s) = 0 := by simp [heq i]
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz) hlt)

/-- If every pair of distinct sites with the same code is listed, removing one endpoint per
listed pair leaves a set on which the code is injective. -/
private theorem card_le_codes_add_pairs {C : Type*} (S : Finset V) (codes : Finset C)
    (f : V → C) (hf : Set.MapsTo f S codes) (E : Finset (Sym2 V))
    (hE : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → s(x, y) ∈ E) :
    S.card ≤ codes.card + E.card := by
  classical
  let endpoint (e : Sym2 V) := e.out.1
  let T := S \ E.image endpoint
  have hT : T ⊆ S := Finset.sdiff_subset
  have hinj : Set.InjOn f T := by
    intro x hx y hy heq
    by_contra hne
    have he := hE x (hT hx) y (hT hy) hne heq
    have hm := Finset.mem_image_of_mem endpoint he
    rcases Sym2.mem_iff.mp (Sym2.out_fst_mem s(x, y)) with h | h
    · exact (Finset.mem_sdiff.mp hx).2 (h ▸ hm)
    · exact (Finset.mem_sdiff.mp hy).2 (h ▸ hm)
  have hcard := Finset.card_le_card_of_injOn f (fun x hx => hf (hT hx)) hinj
  exact (Finset.card_le_card_sdiff_add_card (s := S) (t := E.image endpoint)).trans
    (Nat.add_le_add hcard Finset.card_image_le)

private theorem exists_wide_coordinate (hs : 2 ≤ s) {S : Finset V}
    (hS : s ^ (d + 1) < S.card) {z : V → Fin (d + 1) → ℤ} (hinj : Set.InjOn z S) :
    ∃ x ∈ S, ∃ y ∈ S, ∃ i, z x i + (s : ℤ) ≤ z y i := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  let residue (x : V) (i : Fin (d + 1)) : ZMod s := z x i
  have hc : (Finset.univ : Finset (Fin (d + 1) → ZMod s)).card < S.card := by
    simpa [Fintype.card_pi_const] using hS
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := residue) (fun _ _ => Finset.mem_univ _)
  obtain ⟨i, hi⟩ := far_of_same_residues hinj hx hy hne (congrFun heq)
  rcases le_total (z x i) (z y i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hi
    exact ⟨x, hx, y, hy, i, by omega⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    exact ⟨y, hy, x, hx, i, by omega⟩

/-- Any list of unordered pairs containing all the far pairs on more than `s^(d+1)` sites has
at least `s^d` elements. The labels need only be injective on the sites being counted. -/
private theorem le_card_of_far_pairs (hs : 2 ≤ s) (S : Finset V) (hS : s ^ (d + 1) < S.card)
    (z : V → Fin (d + 1) → ℤ) (hinj : Set.InjOn z S) (E : Finset (Sym2 V))
    (hE : ∀ x ∈ S, ∀ y ∈ S, Far s (z x) (z y) → s(x, y) ∈ E) :
    s ^ d ≤ E.card := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  obtain ⟨u, hu, v, hv, j, huv⟩ := exists_wide_coordinate hs hS hinj
  let a := z u j
  let L := S.filter fun x => z x j ≤ a
  let R := S.filter fun x => a + (s : ℤ) ≤ z x j
  let M := S \ (L ∪ R)
  have hL : 0 < L.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, le_rfl⟩⟩
  have hR : 0 < R.card := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, huv⟩⟩
  have separate {x y : V} (hx : x ∈ L) (hy : y ∈ R) : z x j + (s : ℤ) ≤ z y j := by
    exact (add_le_add_left (Finset.mem_filter.mp hx).2 _).trans (Finset.mem_filter.mp hy).2
  let pair (p : V × V) := s(p.1, p.2)
  let cross := (L ×ˢ R).image pair
  have hcross : cross ⊆ E := by
    intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    apply hE x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    exact ⟨j, by linarith [separate hx hy, neg_le_abs (z x j - z y j)]⟩
  have hcross_card : cross.card = L.card * R.card := by
    rw [show cross = (L ×ˢ R).image pair from rfl, Finset.card_image_of_injOn, Finset.card_product]
    rintro ⟨x, y⟩ hp ⟨w, t⟩ hq he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have h : z x j + (s : ℤ) ≤ z x j :=
        separate (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hq).2
      omega
  have middle {x : V} (hx : x ∈ M) : x ∈ S ∧ a < z x j ∧ z x j < a + (s : ℤ) := by
    have ⟨hm, hn⟩ := Finset.mem_sdiff.mp hx
    exact ⟨hm, lt_of_not_ge (fun h => hn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, h⟩))),
      lt_of_not_ge (fun h => hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, h⟩)))⟩
  let code (x : V) : ℤ × (Fin d → ZMod s) := (z x j, fun i => z x (j.succAbove i))
  let codes := Finset.Ioo a (a + (s : ℤ)) ×ˢ (Finset.univ : Finset (Fin d → ZMod s))
  have hM : M.card ≤ codes.card + (E \ cross).card := by
    apply card_le_codes_add_pairs M codes code
    · intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr (middle hx).2, Finset.mem_univ _⟩
    · intro x hx y hy hne heq
      have hres : ∀ i, (z x i : ZMod s) = (z y i : ZMod s) := by
        rw [Fin.forall_iff_succAbove j]
        exact ⟨congrArg (fun p : ℤ × (Fin d → ZMod s) => (p.1 : ZMod s)) heq,
          congrFun (congrArg Prod.snd heq)⟩
      refine Finset.mem_sdiff.mpr ⟨hE _ (middle hx).1 _ (middle hy).1
        (far_of_same_residues hinj (middle hx).1 (middle hy).1 hne hres), ?_⟩
      intro hxy
      obtain ⟨⟨l, r⟩, hlr, he⟩ := Finset.mem_image.mp hxy
      have hl := (Finset.mem_filter.mp (Finset.mem_product.mp hlr).1).2
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (middle hx).2.1.not_ge hl
      · exact (middle hy).2.1.not_ge hl
  have hc : codes.card = (s - 1) * s ^ d := by
    simp [codes, Int.card_Ioo]
  have hsplit := Finset.card_le_card_sdiff_add_card (s := S) (t := L ∪ R)
  have htotal : S.card ≤ M.card + (L.card + R.card) :=
    hsplit.trans (Nat.add_le_add_left (Finset.card_union_le L R) _)
  have hprod : L.card + R.card ≤ cross.card + 1 := by
    rw [hcross_card]
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
    rw [hl, hr]
    nlinarith
  have hecard := Finset.card_sdiff_add_card_eq_card hcross
  have hpow : s ^ (d + 1) = (s - 1) * s ^ d + s ^ d := by
    rw [pow_succ', ← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel (show 1 ≤ s by omega)]
  omega

open Classical in
/-- Every set of `s^D+1` distinct integer vectors in positive dimension `D` contains at least
`s^(D-1)` unordered pairs that differ by at least `s` in some coordinate. -/
theorem card_farPairs_ge {D s : ℕ} (hs : 2 ≤ s) (hD : 1 ≤ D) (S : Finset (Fin D → ℤ))
    (hS : S.card = s ^ D + 1) :
    s ^ (D - 1) ≤ (S.sym2.filter (fun e => ∃ x y : Fin D → ℤ,
      e = s(x, y) ∧ ∃ i, (s : ℤ) ≤ |x i - y i|)).card := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  change S.card = s ^ (d + 1) + 1 at hS
  rw [← farPairs_eq_filter]
  exact le_card_of_far_pairs hs S (by omega) id Function.injective_id.injOn _
    fun _ hx _ hy h => mem_farPairs.mpr ⟨hx, hy, h⟩

/-- If a vertex with no neighbor in the set yields an injective integer-coordinate lift that
sends far pairs to edges, then the set spans at least `s^(D-1)` graph edges. This count is the
input to `indep_le_of_edges` in the arbitrary-deletion criterion for Erdős #944. -/
theorem spanned_ge_of_lift {V : Type u} [Finite V] (G : SimpleGraph V) {D s : ℕ} (hs : 2 ≤ s)
    (hD : 1 ≤ D)
    (hlift : ∀ t : Finset V, t.card = s ^ D + 1 → ∀ u ∈ t, (∀ x ∈ t, ¬ G.Adj u x) →
      ∃ f : V → (Fin D → ℤ), Set.InjOn f t ∧
        ∀ x ∈ t, ∀ y ∈ t, (∃ i, (s : ℤ) ≤ |f x i - f y i|) → G.Adj x y)
    (t : Finset V) (ht : t.card = s ^ D + 1) :
    s ^ (D - 1) ≤ (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t}).ncard := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  change t.card = s ^ (d + 1) + 1 at ht
  let E := t.sym2.filter (· ∈ G.edgeSet)
  have hset : (E : Set (Sym2 V)) = G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t} := by
    ext e
    simp [E, Finset.mem_sym2_iff, and_comm]
  rw [← hset, Set.ncard_coe_finset]
  change s ^ d ≤ E.card
  by_contra! hfew
  let touched := E.biUnion Sym2.toFinset
  have htouched : touched.card ≤ E.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e he
    rw [Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (Finset.mem_filter.mp he).2)]
  have htwo : s ^ d * 2 ≤ s ^ (d + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ hs
  obtain ⟨u, hu, hclean⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := touched) (t := t)
    (by omega)
  have clean (v : V) (hv : v ∈ t) : ¬ G.Adj u v := by
    intro hadj
    have he : s(u, v) ∈ E := Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hu, hv⟩, hadj⟩
    exact hclean (Finset.mem_biUnion.mpr ⟨_, he,
      Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))⟩)
  obtain ⟨z, hinj, hz⟩ := hlift t ht u hu clean
  exact hfew.not_ge (le_card_of_far_pairs hs t (by omega) z hinj E fun x hx y hy h =>
    Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, hz x hx y hy h⟩)

end ErdosSwarm.Erdos944.LargeK
