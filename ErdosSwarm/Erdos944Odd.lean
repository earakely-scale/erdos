import ErdosSwarm.Erdos944Criterion
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# An explicit circulant for the odd parameters in Erdős #944

On the residues modulo `4*m+1`, declare the closed neighborhood of zero to be
`0, ±1, ±3, ±5, ±7, ±8, ±9, ±11`. The graph joins pairs outside those
neighborhoods. For every `m ≥ 7`, deleting one edge leaves every independent
set of size at most four. When `m` is odd, deleting a vertex leaves an
`m`-coloring by four-point tiles.

A five-point set with at most one graph edge has three points close to every
point of the set. Fix one of these as the origin. When `4*m+1 > 33`, a
relation between three displacements of absolute value at most eleven lifts
to integer equality. The fifteen integer offsets then give at most four
points in the common closed neighborhood of the three centers. For `m = 7`
and `m = 8` the count takes place modulo 29 and 33, respectively.

After puncturing the cycle at zero, pair the sites `8*j` for consecutive
indices `(1,2), (3,4), …, (4*m-1,4*m)`. These dominoes start at `8+16*t`.
Grouping their representatives into blocks of length sixteen gives one of
the two tables in `start`. Each row pairs starts whose difference is one or
three, so the four vertices are pairwise close. The bound `4*r < start` on
row `r` also places the last partial block within the available colors.

The pinned Formal Conjectures file for #944 credits T. R. Jensen, *Dense
critical and vertex-critical graphs* (2002), for the existence theorem for
all chromatic numbers at least five.
-/

open Erdos944

namespace ErdosSwarm.Erdos944.Odd

open SimpleGraph

universe u

/-- The finite cyclic vertex set of the odd-parameter circulant. -/
abbrev Site (m : ℕ) := ZMod (4 * m + 1)

/-- Signed displacements of the closed neighborhood, before reduction modulo the cycle. -/
def signedSteps : Finset ℤ := {-11, -9, -8, -7, -5, -3, -1, 0, 1, 3, 5, 7, 8, 9, 11}

/-- The closed neighborhood whose off-diagonal complement defines the graph. -/
def Near {m : ℕ} (u v : Site m) : Prop :=
  v - u ∈ signedSteps.image (fun d : ℤ => (d : Site m))

instance {m : ℕ} (u v : Site m) : Decidable (Near u v) := by
  unfold Near
  infer_instance

/-- Two sites are close exactly when their difference is one of the signed displacements. -/
theorem near_iff {m : ℕ} {u v : Site m} :
    Near u v ↔ ∃ d ∈ signedSteps, v - u = (d : Site m) := by
  simp only [Near, Finset.mem_image, eq_comm]

private theorem near_refl {m : ℕ} (u : Site m) : Near u u :=
  near_iff.mpr ⟨0, by decide, by simp⟩

private theorem near_symm {m : ℕ} {u v : Site m} (h : Near u v) : Near v u := by
  obtain ⟨d, hd, he⟩ := near_iff.mp h
  have hneg : ∀ a ∈ signedSteps, -a ∈ signedSteps := by decide
  exact near_iff.mpr ⟨-d, hneg d hd, by rw [Int.cast_neg, ← he, neg_sub]⟩

/-- The complement of the circulant with positive steps 1, 3, 5, 7, 8, 9, 11. -/
def graph (m : ℕ) : SimpleGraph (Site m) where
  Adj u v := ¬ Near u v
  symm := ⟨fun _ _ h hv => h (near_symm hv)⟩
  loopless := ⟨fun u h => h (near_refl u)⟩

instance (m : ℕ) : DecidableRel (graph m).Adj :=
  fun u v => inferInstanceAs (Decidable (¬ Near u v))

/- Common neighborhoods of triangles. -/

/-- At the two small moduli the offsets can wrap. Reduction modulo zero
retains the integer offset in the remaining cases. -/
private def offsetModulus (m : ℕ) : ℕ := if m ≤ 8 then 4 * m + 1 else 0

private def allowed (n : ℕ) (d : ℤ) : Prop :=
  d % (n : ℤ) ∈ signedSteps.image (· % (n : ℤ))

private instance (n : ℕ) (d : ℤ) : Decidable (allowed n d) := by
  unfold allowed
  infer_instance

private theorem common_steps : ∀ n ∈ ({0, 29, 33} : Finset ℕ),
    ∀ i ∈ signedSteps, ∀ j ∈ signedSteps, i ≠ 0 → j ≠ 0 → i ≠ j → allowed n (j - i) →
    (signedSteps.filter fun t => allowed n (t - i) ∧ allowed n (t - j)).card ≤ 4 := by
  decide +kernel

private theorem allowed_of_near {m : ℕ} (u : Site m)
    {i j : ℤ} (hi : i ∈ signedSteps) (hj : j ∈ signedSteps)
    (h : Near (u + (i : Site m)) (u + (j : Site m))) :
    allowed (offsetModulus m) (j - i) := by
  obtain ⟨d, hd, he⟩ := near_iff.mp h
  have heq : ((j - i : ℤ) : Site m) = (d : Site m) := by
    push_cast
    linear_combination he
  by_cases hsmall : m ≤ 8
  · simp only [offsetModulus, hsmall, if_true, allowed]
    exact Finset.mem_image.mpr ⟨d, hd, ((ZMod.intCast_eq_intCast_iff' _ _ _).mp heq).symm⟩
  · have hb : ∀ a ∈ signedSteps, -11 ≤ a ∧ a ≤ 11 := by decide
    have hi' := hb _ hi
    have hj' := hb _ hj
    have hd' := hb _ hd
    have hzero := Int.eq_zero_of_abs_lt_dvd
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq)
      (show |d - (j - i)| < ((4 * m + 1 : ℕ) : ℤ) by rw [abs_lt]; push_cast; omega)
    simpa [offsetModulus, hsmall, allowed, show j - i = d by omega] using hd

private theorem common_near {m : ℕ} (hm : 7 ≤ m) {S : Finset (Site m)}
    {u v w : Site m} (hv : v ∈ S) (hw : w ∈ S)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huS : ∀ z ∈ S, Near u z) (hvS : ∀ z ∈ S, Near v z)
    (hwS : ∀ z ∈ S, Near w z) : S.card ≤ 4 := by
  obtain ⟨i, hi, he⟩ := near_iff.mp (huS v hv)
  obtain ⟨j, hj, hf⟩ := near_iff.mp (huS w hw)
  have hei : v = u + (i : Site m) := by linear_combination he
  have hej : w = u + (j : Site m) := by linear_combination hf
  have hi0 : i ≠ 0 := by rintro rfl; exact huv (by simpa using hei.symm)
  have hj0 : j ≠ 0 := by rintro rfl; exact huw (by simpa using hej.symm)
  have hij : i ≠ j := by rintro rfl; exact hvw (hei.trans hej.symm)
  have had := allowed_of_near u hi hj (hei ▸ hej ▸ hvS w hw)
  let C := signedSteps.filter fun t => allowed (offsetModulus m) (t - i) ∧
    allowed (offsetModulus m) (t - j)
  have hsub : S ⊆ C.image (fun t : ℤ => u + (t : Site m)) := by
    intro z hz
    obtain ⟨t, ht, hez⟩ := near_iff.mp (huS z hz)
    have hez' : z = u + (t : Site m) := by linear_combination hez
    exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,
      allowed_of_near u hi ht (hei ▸ hez' ▸ hvS z hz),
      allowed_of_near u hj ht (hej ▸ hez' ▸ hwS z hz)⟩, hez'.symm⟩
  have hmod : offsetModulus m ∈ ({0, 29, 33} : Finset ℕ) := by
    simp only [offsetModulus, Finset.mem_insert, Finset.mem_singleton]
    split <;> omega
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
    (common_steps _ hmod i hi j hj hi0 hj0 hij had)

/-- Of five vertices independent after a single edge deletion, at least
three avoid both endpoints and are close to the whole set. The equivalence
allows any labeling of the cycle. -/
private theorem indep_bound {m : ℕ} (hm : 7 ≤ m) {V : Type*} (f : V ≃ Site m)
    (e : Sym2 V) (S : Finset V) (hS : (((graph m).comap f).deleteEdges {e}).IsIndepSet S) :
    S.card ≤ 4 := by
  classical
  induction e using Sym2.inductionOn with | _ x y =>
  by_contra! hsize
  let T := S \ {x, y}
  have hT : 2 < T.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := S) (t := {x, y})
    have : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
    dsimp [T]
    omega
  have close {z : V} (hz : z ∈ T) : ∀ a ∈ S.map f.toEmbedding, Near (f z) a := by
    obtain ⟨hzS, hout⟩ := Finset.mem_sdiff.mp hz
    intro a ha
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp ha
    by_contra hfar
    have hadj : ((graph m).comap f).Adj z w := hfar
    apply hS hzS hw hadj.ne
    refine deleteEdges_adj.mpr ⟨hadj, ?_⟩
    intro h
    have hpair : s(z, w) = s(x, y) := Set.mem_singleton_iff.mp h
    have hmem : z ∈ s(x, y) := hpair ▸ (Sym2.mem_iff.mpr (Or.inl rfl) : z ∈ s(z, w))
    exact hout (by simpa [Sym2.mem_iff] using hmem)
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hT
  have mem {z : V} (hz : z ∈ T) : f z ∈ S.map f.toEmbedding :=
    Finset.mem_map.mpr ⟨z, (Finset.mem_sdiff.mp hz).1, rfl⟩
  have hfour := common_near hm (mem hv) (mem hw) (f.injective.ne huv) (f.injective.ne huw)
    (f.injective.ne hvw) (close hu) (close hv) (close hw)
  exact hsize.not_ge (by simpa using hfour)

/-- Every independent set after deleting any one unordered pair has at most four vertices. -/
theorem card_le_four_of_indep_deleteEdge {m : ℕ} (hm : m = 7 ∨ 9 ≤ m)
    (e : Sym2 (Site m)) (S : Finset (Site m))
    (hS : ((graph m).deleteEdges {e}).IsIndepSet S) :
    S.card ≤ 4 := indep_bound (by omega) (Equiv.refl _) e S hS

/- The tiling of the punctured cycle. -/

/-- Representatives of the two domino starts in each of the four tile types
in a period of length sixteen. -/
private def start (b : Bool) : Fin 4 → Fin 2 → ℕ :=
  if b then ![![1, 4], ![7, 8], ![10, 11], ![13, 14]]
  else ![![3, 4], ![5, 8], ![9, 10], ![14, 15]]

private def periodResidue (b : Bool) : ℕ := if b then 13 else 5

private def kind (m : ℕ) : Bool := decide (m % 4 = 3)

private abbrev Spot := Fin 2 × Bool

private def endShift (e : Bool) : ℕ := if e then 8 else 0

private def row {m : ℕ} (i : Fin m) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

private def tileStart {m : ℕ} (i : Fin m) (c : Fin 2) : ℕ :=
  16 * (i.val / 4) + start (kind m) (row i) c

private def tile {m : ℕ} (i : Fin m) (p : Spot) : Site m :=
  ((tileStart i p.1 + endShift p.2 : ℕ) : Site m)

private theorem tile_near {m : ℕ} (i : Fin m) (p q : Spot) : Near (tile i p) (tile i q) := by
  have offsets : ∀ b : Bool, ∀ r : Fin 4, ∀ s t : Spot,
      ((start b r t.1 + endShift t.2 : ℕ) : ℤ) - ((start b r s.1 + endShift s.2 : ℕ) : ℤ)
        ∈ signedSteps := by decide
  refine near_iff.mpr ⟨_, offsets (kind m) (row i) p q, ?_⟩
  unfold tile tileStart
  push_cast
  ring

/-- Every domino starts in the selected pair of its block, including starts
in the short final block. The quotient counts the wraps in `8 + 16*t`. -/
private theorem exists_tileStart {m : ℕ} (ho : Odd m) (t : ℕ) (ht : t < 2 * m) :
    ∃ (i : Fin m) (c : Fin 2), tileStart i c = (8 + 16 * t) % (4 * m + 1) := by
  let n := 4 * m + 1
  let y := (8 + 16 * t) % n
  have hnpos : 0 < n := by dsimp [n]; omega
  let q : Fin 8 := ⟨(8 + 16 * t) / n, (Nat.div_lt_iff_lt_mul hnpos).mpr (by dsimp [n]; omega)⟩
  have hn : n ≡ periodResidue (kind m) [MOD 16] := by
    have hm := Nat.odd_iff.mp ho
    by_cases h : m % 4 = 3 <;> simp [n, kind, h, periodResidue, Nat.ModEq] <;> omega
  have periods : ∀ b : Bool, ∀ k : Fin 8, ∃ r : Fin 4, ∃ c : Fin 2,
      start b r c + periodResidue b * k.val ≡ 8 [MOD 16] := by decide
  obtain ⟨r, c, hc⟩ := periods (kind m) q
  have hy : y + n * q.val ≡ 8 [MOD 16] := by
    change ((8 + 16 * t) % n + n * ((8 + 16 * t) / n)) % 16 = 8 % 16
    rw [Nat.mod_add_div]
    omega
  have hres := (hn.mul_right q.val).add_right_cancel (hy.trans hc.symm)
  have bounds : ∀ b : Bool, ∀ r : Fin 4, ∀ c : Fin 2,
      4 * r.val < start b r c ∧ start b r c < 16 := by decide
  obtain ⟨hr, hlt⟩ := bounds (kind m) r c
  change y % 16 = (start (kind m) r c) % 16 at hres
  rw [Nat.mod_eq_of_lt hlt] at hres
  have hyrep : 16 * (y / 16) + start (kind m) r c = y := by omega
  have hyn : y < 4 * m + 1 := Nat.mod_lt _ hnpos
  let i : Fin m := ⟨4 * (y / 16) + r.val, by omega⟩
  have hi : i.val / 4 = y / 16 := by dsimp [i]; omega
  have hir : row i = r := Fin.ext (by dsimp [row, i]; omega)
  exact ⟨i, c, by simpa [tileStart, hi, hir] using hyrep⟩

/-- The translates by eight pair `8*j` for `j=1,2`, then for `j=3,4`,
and so on. Multiplication by eight permutes the cycle. -/
private theorem tile_cover {m : ℕ} (ho : Odd m) (z : Site m) (hz : z ≠ 0) :
    ∃ (i : Fin m) (p : Spot), tile i p = z := by
  have hm := Nat.odd_iff.mp ho
  have hnat : 8 * (3 * (m / 2) + 2) = 3 * (4 * m + 1) + 1 := by omega
  have hinv : (8 : Site m) * ((3 * (m / 2) + 2 : ℕ) : Site m) = 1 := by
    calc _ = ((8 * (3 * (m / 2) + 2) : ℕ) : Site m) := by push_cast; rfl
         _ = ((3 * (4 * m + 1) + 1 : ℕ) : Site m) := congrArg _ hnat
         _ = 1 := by rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]; simp
  let w : Site m := ((3 * (m / 2) + 2 : ℕ) : Site m) * z
  have he : (8 : Site m) * (w.val : Site m) = z := by
    rw [ZMod.natCast_zmod_val]
    dsimp only [w]
    rw [← mul_assoc, hinv, one_mul]
  have hw : w.val ≠ 0 := by
    intro hw
    rw [hw, Nat.cast_zero, mul_zero] at he
    exact hz he.symm
  have hlt := w.val_lt
  let t := (w.val - 1) / 2
  let e := decide (w.val % 2 = 0)
  have ht : t < 2 * m := by dsimp [t]; omega
  have hpos : 8 + 16 * t + endShift e = 8 * w.val := by
    by_cases h : w.val % 2 = 0 <;> simp [t, e, endShift, h] <;> omega
  obtain ⟨i, c, hi⟩ := exists_tileStart ho t ht
  refine ⟨i, (c, e), ?_⟩
  change ((tileStart i c + endShift e : ℕ) : Site m) = z
  rw [hi, Nat.cast_add, ZMod.natCast_mod, ← Nat.cast_add, hpos, Nat.cast_mul, Nat.cast_ofNat, he]

/-- Each vertex deletion of the circulant has a coloring by the `m` translated tiles. -/
theorem puncture_colorable {m : ℕ} (ho : Odd m) (v : Site m) :
    ((graph m).induce {v}ᶜ).Colorable m := by
  classical
  have hit (x : ({v}ᶜ : Set (Site m))) : ∃ i : Fin m, ∃ p : Spot, (x : Site m) = v + tile i p := by
    have hx : (x : Site m) ≠ v := x.property
    obtain ⟨i, p, hp⟩ := tile_cover ho ((x : Site m) - v) (sub_ne_zero.mpr hx)
    exact ⟨i, p, by linear_combination -hp⟩
  refine ⟨Coloring.mk (fun x => (hit x).choose) ?_⟩
  intro x y hxy hsame
  obtain ⟨p, hp⟩ := (hit x).choose_spec
  obtain ⟨q, hq⟩ := (hit y).choose_spec
  change ¬ Near (x : Site m) (y : Site m) at hxy
  apply hxy
  rw [hp, hq, ← hsame]
  simpa only [Near, add_sub_add_left_eq_sub] using tile_near (hit x).choose p q

private theorem isErdos944_comap {m : ℕ} (hm : 7 ≤ m) (ho : Odd m)
    {V : Type*} [Fintype V] (f : V ≃ Site m) :
    ((graph m).comap f).IsErdos944 (m + 1) 1 := by
  refine isErdos944_one_of_indep _ 4 m ((Fintype.card_congr f).trans (ZMod.card _))
    (indep_bound hm f) ?_
  intro v
  apply (puncture_colorable ho (f v)).of_hom
  exact { toFun := fun x => ⟨f x.val, f.injective.ne x.property⟩
          map_rel' := fun h => h }

/-- For every odd `m ≥ 7` the explicit graph is vertex-critical with chromatic
number `m+1`, and every critical edge set has more than one edge. -/
theorem graph_isErdos944 {m : ℕ} (hm : 7 ≤ m) (ho : Odd m) :
    (graph m).IsErdos944 (m + 1) 1 :=
  isErdos944_comap hm ho (Equiv.refl _)

/-- The circulant witness at any vertex universe, for use in Formal Conjectures statements. -/
theorem exists_isErdos944 {m : ℕ} (hm : 7 ≤ m) (ho : Odd m) :
    ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 (m + 1) 1 :=
  ⟨ULift.{u} (Site m), (graph m).comap Equiv.ulift, isErdos944_comap hm ho Equiv.ulift⟩

end ErdosSwarm.Erdos944.Odd

namespace ErdosSwarm.Erdos944

/-- The sites of the circulant with `4*m+1` vertices. -/
abbrev OddSite (m : ℕ) := Odd.Site m

/-- Closeness includes zero and the signed steps `1, 3, 5, 7, 8, 9, 11`. -/
abbrev OddNear (m : ℕ) (u v : OddSite m) := Odd.Near u v

/-- Two sites of the circulant are adjacent when they are outside each other's closed neighborhood. -/
abbrev oddGraph (m : ℕ) := Odd.graph m

/-- Deleting any one unordered pair leaves every independent set of size at most four. -/
theorem odd_card_le_four_of_indep_deleteEdge {m : ℕ} (hm : 7 ≤ m)
    (e : Sym2 (OddSite m)) (S : Finset (OddSite m))
    (hS : ((oddGraph m).deleteEdges {e}).IsIndepSet (S : Set (OddSite m))) :
    S.card ≤ 4 :=
  Odd.indep_bound hm (Equiv.refl _) e S hS

/-- Every independent set of the original circulant has at most four vertices. -/
theorem odd_card_le_four_of_indep {m : ℕ} (hm : 7 ≤ m) (S : Finset (OddSite m))
    (hS : (oddGraph m).IsIndepSet (S : Set (OddSite m))) : S.card ≤ 4 := by
  apply odd_card_le_four_of_indep_deleteEdge hm s(0, 0) S
  intro u hu v hv huv hadj
  exact hS hu hv huv (SimpleGraph.deleteEdges_adj.mp hadj).1

/-- The independence number stays at most four after one edge deletion. -/
theorem odd_indepNum_deleteEdge_le_four {m : ℕ} (hm : 7 ≤ m) (e : Sym2 (OddSite m)) :
    ((oddGraph m).deleteEdges {e}).indepNum ≤ 4 := by
  obtain ⟨S, hind, hcard⟩ := ((oddGraph m).deleteEdges {e}).exists_isNIndepSet_indepNum
  exact hcard ▸ odd_card_le_four_of_indep_deleteEdge hm e S hind

/-- The independence number of the circulant is at most four. -/
theorem indepNum_oddGraph_le_four {m : ℕ} (hm : 7 ≤ m) : (oddGraph m).indepNum ≤ 4 := by
  obtain ⟨S, hind, hcard⟩ := (oddGraph m).exists_isNIndepSet_indepNum
  exact hcard ▸ odd_card_le_four_of_indep hm S hind

end ErdosSwarm.Erdos944
