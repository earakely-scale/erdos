import ErdosSwarm.Erdos944Box
import Mathlib.Combinatorics.Pigeonhole

/-!
# Far pairs in a strip of width two tiles for Erdős #944

In a square grid with horizontal radix `2*s`, short displacements are the integers
`i + 2*s*j` with `|i|, |j| < s`. Their absolute values are at most `(2*s+1)*(s-1)`,
and their residues modulo `2*s` omit the antipodal residue `s`.

For more than `s²` distinct integer labels, at least `s` unordered pairs violate one of
these conditions. The argument uses a residue class modulo `s` containing more than `s`
labels. Its two possible residues modulo `2*s` either give a complete bipartite set of
far pairs, or its extreme labels are at least `2*s²` apart.

In a finite graph, fewer than `s` edges cannot touch all `s²+1` vertices. If the sites
near an untouched vertex lift injectively to such a strip, with far pairs sent to edges,
the integer bound applies. This is the strip counterpart of `spanned_ge_of_lift` in
`Erdos944Box` for the cyclic square construction of `Erdos944Square`.
-/

namespace ErdosSwarm.Erdos944.LargeK

universe u

variable {V : Type*}

/-- Two integer labels cannot be a short displacement in the strip if they exceed its
range or occupy opposite residues modulo `2*s`. -/
def StripFar (s : ℕ) (x y : ℤ) : Prop :=
  (2 * (s : ℤ) + 1) * (s - 1) < |x - y| ∨
    (x ≡ y [ZMOD (s : ℤ)] ∧ ¬ x ≡ y [ZMOD 2 * (s : ℤ)])

instance (s : ℕ) (x y : ℤ) : Decidable (StripFar s x y) := by
  unfold StripFar
  infer_instance

/-- In displacement coordinates, the excluded residue is precisely `s` modulo `2*s`. -/
theorem stripFar_iff_emod {s : ℕ} (hs : 0 < s) (x y : ℤ) :
    StripFar s x y ↔ (2 * (s : ℤ) + 1) * (s - 1) < |x - y| ∨
      (x - y) % (2 * (s : ℤ)) = s := by
  apply or_congr_right
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  have rem (n : ℤ) : (x ≡ y [ZMOD n]) ↔ (x - y) % n = 0 :=
    Int.modEq_comm.trans (Int.modEq_iff_dvd.trans Int.dvd_iff_emod_eq_zero)
  rw [rem, rem]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨j, hj⟩ := Int.dvd_of_emod_eq_zero h
    rw [hj, mul_comm 2 (s : ℤ), Int.mul_emod_mul_of_pos j 2 hs'] at hn ⊢
    have hodd : j % 2 = 1 := by
      by_contra he
      have he' : j % 2 = 0 := by omega
      exact hn (by rw [he', mul_zero])
    rw [hodd, mul_one]
  · intro h
    refine ⟨?_, by omega⟩
    rw [← Int.emod_emod_of_dvd (x - y) (dvd_mul_left (s : ℤ) 2), h, Int.emod_self]

/-- After fixing a listed pair, discard its endpoints and at most one further endpoint
per other pair. The survivors avoid all listed pairs with one another or the fixed pair. -/
private theorem common_survivors (S : Finset V) (E : Finset (Sym2 V)) {u v : V}
    (huv : s(u, v) ∈ E) :
    ∃ T ⊆ S, S.card ≤ T.card + E.card + 1 ∧
      ∀ x ∈ T, ∀ y, y = u ∨ y = v ∨ y ∈ T → s(x, y) ∉ E := by
  classical
  let outside (e : Sym2 V) := ∃ w ∈ e, w ≠ u ∧ w ≠ v
  let pick (e : Sym2 V) := if h : outside e then h.choose else e.out.1
  let rest := (E.erase s(u, v)).image pick
  let removed := insert u (insert v rest)
  let T := S \ removed
  have disjoint {x : V} (hx : x ∈ T) : x ≠ u ∧ x ≠ v ∧ x ∉ rest := by
    simpa [removed] using (Finset.mem_sdiff.mp hx).2
  refine ⟨T, Finset.sdiff_subset, ?_, ?_⟩
  · have h₁ := Finset.card_le_card_sdiff_add_card (s := S) (t := removed)
    have h₂ := Finset.card_insert_le u (insert v rest)
    have h₃ := Finset.card_insert_le v rest
    have h₄ : rest.card ≤ (E.erase s(u, v)).card := Finset.card_image_le
    have h₅ := Finset.card_erase_add_one huv
    change S.card ≤ (S \ removed).card + E.card + 1
    dsimp only [removed] at h₁ ⊢
    omega
  · intro x hx y hy he
    obtain ⟨hxu, hxv, hxr⟩ := disjoint hx
    have hne : s(x, y) ≠ s(u, v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> contradiction
    have hp := Finset.mem_image_of_mem pick (Finset.mem_erase.mpr ⟨hne, he⟩)
    have hout : outside s(x, y) := ⟨x, Sym2.mem_iff.mpr (Or.inl rfl), hxu, hxv⟩
    have hspec : pick s(x, y) ∈ s(x, y) ∧ pick s(x, y) ≠ u ∧ pick s(x, y) ≠ v := by
      simpa only [pick, dif_pos hout] using hout.choose_spec
    rcases Sym2.mem_iff.mp hspec.1 with h | h
    · exact hxr (h ▸ hp)
    · rcases hy with rfl | rfl | hy
      · exact hspec.2.1 h
      · exact hspec.2.2 h
      · exact (disjoint hy).2.2 (h ▸ hp)

/-- More than `s` labels in a single residue modulo `2*s` have span at least `2*s²`. -/
private theorem exists_wide_pair {s : ℕ} (hs : 2 ≤ s) (U : Finset V) (hU : s < U.card)
    (z : V → ℤ) (hinj : Set.InjOn z U)
    (hsame : ∀ x ∈ U, ∀ y ∈ U, z x ≡ z y [ZMOD 2 * (s : ℤ)]) :
    ∃ u ∈ U, ∃ v ∈ U, z u + 2 * (s : ℤ) ^ 2 ≤ z v := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  let w := 2 * (s : ℤ)
  let code (x : V) : ZMod s := (z x / w : ℤ)
  obtain ⟨x, hx, y, hy, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := U) (t := Finset.univ) (f := code) (by simpa using hU) (fun _ _ => Finset.mem_univ _)
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ s).mp heq
  have hr : z x % w = z y % w := hsame x hx y hy
  have hd : 2 * (s : ℤ) ^ 2 ∣ z y - z x := by
    refine ⟨j, ?_⟩
    calc z y - z x = w * (z y / w - z x / w) := by
           linear_combination Int.emod_add_mul_ediv (z x) w -
             Int.emod_add_mul_ediv (z y) w - hr
         _ = _ := by rw [hj]; dsimp [w]; ring
  have hxy : z x ≠ z y := fun h => hne (hinj hx hy h)
  rcases lt_or_gt_of_ne hxy with h | h
  · have := Int.le_of_dvd (sub_pos.mpr h) hd
    exact ⟨x, hx, y, hy, by omega⟩
  · have hd' : 2 * (s : ℤ) ^ 2 ∣ z x - z y := by simpa using dvd_neg.mpr hd
    have := Int.le_of_dvd (sub_pos.mpr h) hd'
    exact ⟨y, hy, x, hx, by omega⟩

/-- Each block of `2*s` consecutive integers supplies at most one surviving label
per residue modulo `s`. -/
private theorem card_le_strip_window {s : ℕ} (hs : 2 ≤ s) (T : Finset V) (z : V → ℤ)
    (hinj : Set.InjOn z T) (lo : ℤ)
    (hwin : ∀ x ∈ T, lo ≤ z x ∧ z x < lo + (s - 1) * (2 * (s : ℤ)))
    (hsame : ∀ x ∈ T, ∀ y ∈ T, z x ≡ z y [ZMOD (s : ℤ)] →
      z x ≡ z y [ZMOD 2 * (s : ℤ)]) :
    T.card ≤ (s - 1) * s := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  let w := 2 * (s : ℤ)
  have hw : 0 < w := by dsimp [w]; omega
  let code (x : V) : ℤ × ZMod s := ((z x - lo) / w, (z x : ZMod s))
  let codes := Finset.Ico (0 : ℤ) ((s : ℤ) - 1) ×ˢ (Finset.univ : Finset (ZMod s))
  have hcard : T.card ≤ codes.card := by
    apply Finset.card_le_card_of_injOn code
    · intro x hx
      obtain ⟨hl, hu⟩ := hwin x hx
      refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩
      · exact Int.ediv_nonneg (sub_nonneg.mpr hl) hw.le
      · exact (Int.ediv_lt_iff_lt_mul hw).mpr (by dsimp [w]; omega)
    · intro x hx y hy he
      have hq : (z x - lo) / w = (z y - lo) / w := congrArg Prod.fst he
      have hcoarse := (ZMod.intCast_eq_intCast_iff _ _ s).mp (congrArg Prod.snd he)
      have hr : (z x - lo) % w = (z y - lo) % w := (hsame x hx y hy hcoarse).sub_right lo
      apply hinj hx hy
      have hx' := Int.emod_add_mul_ediv (z x - lo) w
      rw [hr, hq, Int.emod_add_mul_ediv] at hx'
      omega
  simpa [codes, Int.card_Ico] using hcard

/-- Any list of unordered pairs containing the far pairs among more than `s²` distinct
integer labels on a strip of width `2*s` has at least `s` elements. -/
theorem strip_far_pairs_ge {s : ℕ} (hs : 2 ≤ s) (S : Finset V) (hS : s ^ 2 < S.card)
    (z : V → ℤ) (hinj : Set.InjOn z S) (E : Finset (Sym2 V))
    (hE : ∀ x ∈ S, ∀ y ∈ S, StripFar s (z x) (z y) → s(x, y) ∈ E) :
    s ≤ E.card := by
  classical
  let _ : NeZero s := ⟨by omega⟩
  let res (x : V) : ZMod s := z x
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := S) (t := Finset.univ) (f := res) (n := s) (fun _ _ => Finset.mem_univ _)
    (by simpa [pow_two] using hS)
  let U := S.filter fun x => res x = c
  have hU : s < U.card := hc
  have hUS : U ⊆ S := Finset.filter_subset _ _
  have coarse {x y : V} (hx : x ∈ U) (hy : y ∈ U) : z x ≡ z y [ZMOD (s : ℤ)] :=
    (ZMod.intCast_eq_intCast_iff _ _ s).mp <|
      (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
  have fine {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hkeep : s(x, y) ∉ E)
      (hres : z x ≡ z y [ZMOD (s : ℤ)]) : z x ≡ z y [ZMOD 2 * (s : ℤ)] := by
    by_contra h
    exact hkeep (hE x hx y hy (Or.inr ⟨hres, h⟩))
  by_cases hop : ∃ u ∈ U, ∃ v ∈ U, ¬ z u ≡ z v [ZMOD 2 * (s : ℤ)]
  · obtain ⟨u, hu, v, hv, huv⟩ := hop
    have hedge := hE u (hUS hu) v (hUS hv) (Or.inr ⟨coarse hu hv, huv⟩)
    obtain ⟨T, hTU, hcard, hkeep⟩ := common_survivors U E hedge
    have hempty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxu := fine (hUS (hTU hx)) (hUS hu) (hkeep x hx u (Or.inl rfl)) (coarse (hTU hx) hu)
      have hxv := fine (hUS (hTU hx)) (hUS hv) (hkeep x hx v (Or.inr (Or.inl rfl)))
        (coarse (hTU hx) hv)
      exact huv (hxu.symm.trans hxv)
    rw [hempty, Finset.card_empty] at hcard
    omega
  · have hsame (x) (hx : x ∈ U) (y) (hy : y ∈ U) : z x ≡ z y [ZMOD 2 * (s : ℤ)] := by
      by_contra h
      exact hop ⟨x, hx, y, hy, h⟩
    obtain ⟨u, hu, v, hv, hspan⟩ := exists_wide_pair hs U hU z (hinj.mono hUS) hsame
    let D := (2 * (s : ℤ) + 1) * (s - 1)
    have hedge : s(u, v) ∈ E := by
      apply hE u (hUS hu) v (hUS hv) (Or.inl ?_)
      nlinarith [neg_le_abs (z u - z v)]
    obtain ⟨T, hTS, hcard, hkeep⟩ := common_survivors S E hedge
    have dist {x y : V} (hx : x ∈ T) (hy : y ∈ S) (hxy : s(x, y) ∉ E) :
        |z x - z y| ≤ D :=
      le_of_not_gt fun h => hxy (hE x (hTS hx) y hy (Or.inl h))
    have hbound : T.card ≤ (s - 1) * s := by
      apply card_le_strip_window hs T z (hinj.mono hTS) (z v - D)
      · intro x hx
        have ⟨_, hxu⟩ := abs_le.mp (dist hx (hUS hu) (hkeep _ hx _ (Or.inl rfl)))
        have ⟨hxv, _⟩ := abs_le.mp (dist hx (hUS hv) (hkeep _ hx _ (Or.inr (Or.inl rfl))))
        dsimp [D] at *
        constructor <;> nlinarith
      · intro x hx y hy hxy
        exact fine (hTS hx) (hTS hy) (hkeep x hx y (Or.inr (Or.inr hy))) hxy
    have hprod : (s - 1) * s + s = s ^ 2 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ s), pow_two]
    omega

private theorem stripFar_iff_modEq {s : ℕ} (hs : 0 < s) (x y : ℤ) :
    StripFar s x y ↔ (2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |x - y| ∨
      x - y ≡ (s : ℤ) [ZMOD 2 * s] := by
  rw [stripFar_iff_emod hs, Int.ModEq,
    Int.emod_eq_of_lt (a := (s : ℤ)) (by positivity) (by omega)]

open Classical in
/-- Among `s²+1` integers, at least `s` unordered pairs exceed the displacement range or
have displacement equal to the antipodal residue modulo `2*s`. -/
theorem card_stripFarPairs_ge {s : ℕ} (hs : 2 ≤ s) (S : Finset ℤ) (hS : S.card = s ^ 2 + 1) :
    s ≤ (S.sym2.filter (fun e => ∃ x y : ℤ, e = s(x, y) ∧
      ((2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |x - y| ∨ x - y ≡ (s : ℤ) [ZMOD 2 * s]))).card := by
  apply strip_far_pairs_ge hs S (by omega) id Function.injective_id.injOn
  intro x hx y hy hxy
  exact Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩,
    x, y, rfl, (stripFar_iff_modEq (by omega) x y).mp hxy⟩

/-- If there are fewer pairs than half the number of sites, some site lies on none
of the listed pairs. The list may include diagonal pairs. -/
private theorem exists_site_off_pairs (t : Finset V) (E : Finset (Sym2 V))
    (hsize : 2 * E.card < t.card) : ∃ u ∈ t, ∀ e ∈ E, u ∉ e := by
  classical
  have hend : (E.biUnion Sym2.toFinset).card ≤ E.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro e _
    rw [Sym2.card_toFinset]
    split <;> decide
  obtain ⟨u, hu, hoff⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := E.biUnion Sym2.toFinset) (t := t) (by omega)
  exact ⟨u, hu, fun e he hue => hoff (Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hue⟩)⟩

/-- A strip lift around a vertex with no neighbor in the selected set forces at least
`s` edges in every set of `s²+1` vertices. -/
theorem spanned_ge_of_strip_lift {V : Type u} [Finite V] (G : SimpleGraph V) {s : ℕ}
    (hs : 2 ≤ s)
    (hlift : ∀ t : Finset V, t.card = s ^ 2 + 1 → ∀ u ∈ t, (∀ x ∈ t, ¬ G.Adj u x) →
      ∃ f : V → ℤ, Set.InjOn f t ∧ ∀ x ∈ t, ∀ y ∈ t,
        ((2 * (s : ℤ) + 1) * ((s : ℤ) - 1) < |f x - f y| ∨
          f x - f y ≡ (s : ℤ) [ZMOD 2 * s]) → G.Adj x y)
    (t : Finset V) (ht : t.card = s ^ 2 + 1) :
    s ≤ (G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t}).ncard := by
  classical
  let edges := G.edgeSet ∩ {e : Sym2 V | ∀ x ∈ e, x ∈ t}
  let E := edges.toFinite.toFinset
  change s ≤ edges.ncard
  rw [Set.ncard_eq_toFinset_card]
  change s ≤ E.card
  have mem {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxy : G.Adj x y) : s(x, y) ∈ E := by
    change s(x, y) ∈ edges.toFinite.toFinset
    rw [Set.Finite.mem_toFinset]
    refine ⟨hxy, fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  by_contra! hfew
  have hsize : 2 * E.card < t.card := by
    have := Nat.mul_le_mul_right s hs
    rw [ht, pow_two]
    omega
  obtain ⟨u, hu, hoff⟩ := exists_site_off_pairs t E hsize
  obtain ⟨f, hinj, hfar⟩ := hlift t ht u hu fun x hx hux =>
    hoff _ (mem hu hx hux) (Sym2.mem_iff.mpr (Or.inl rfl))
  apply hfew.not_ge (strip_far_pairs_ge hs t (by omega) f hinj E ?_)
  intro x hx y hy hxy
  exact mem hx hy (hfar x hx y hy ((stripFar_iff_modEq (by omega) _ _).mp hxy))

end ErdosSwarm.Erdos944.LargeK
