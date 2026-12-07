import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Independent sets in a cyclic grid complement for Erdős #944

On the residues modulo `4*a*b+1`, take horizontal step one and vertical step
`2*a`. Join two vertices when they are outside each other's closed king
neighborhood. For `a,b ≥ 2`, deleting a single edge still leaves every
independent set with at most four vertices. This supplies the color-class
bound in the composite case of Dirac's conjecture.

The pinned Formal Conjectures file for #944 credits J. J. Lattanzio,
*A note on a conjecture of Dirac* (2002), for the case with composite `k - 1`.
-/

namespace ErdosSwarm.Erdos944

/-- The cyclic vertex set has one more site than a `2*a` by `2*b` rectangle. -/
abbrev GridSite (a b : ℕ) := ZMod (4 * a * b + 1)

private abbrev Cell := Fin 3 × Fin 3

private def digit (i : Fin 3) : ℤ := (i.val : ℤ) - 1

private def offset (a b : ℕ) (p : Cell) : GridSite a b :=
  ((digit p.1 + 2 * (a : ℤ) * digit p.2 : ℤ) : GridSite a b)

/-- The closed king neighborhood, including its center. -/
def GridNear (a b : ℕ) (u v : GridSite a b) : Prop :=
  ∃ p : Fin 3 × Fin 3, v = u + offset a b p

instance (a b : ℕ) (u v : GridSite a b) : Decidable (GridNear a b u v) := by
  unfold GridNear
  infer_instance

private theorem abs_digit_le (i : Fin 3) : |digit i| ≤ 1 := by
  rw [abs_le]
  dsimp [digit]
  omega

private theorem exists_digit {i : ℤ} (hi : |i| ≤ 1) : ∃ k : Fin 3, digit k = i := by
  rw [abs_le] at hi
  exact ⟨⟨(i + 1).toNat, by omega⟩, by dsimp [digit]; omega⟩

/-- Integer-coordinate description of the nine possible displacements. -/
theorem gridNear_iff {a b : ℕ} {u v : GridSite a b} :
    GridNear a b u v ↔ ∃ i j : ℤ, |i| ≤ 1 ∧ |j| ≤ 1 ∧
      v - u = ((i + 2 * (a : ℤ) * j : ℤ) : GridSite a b) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, abs_digit_le p.1, abs_digit_le p.2, by simp [offset]⟩
  · rintro ⟨i, j, hi, hj, h⟩
    obtain ⟨k, rfl⟩ := exists_digit hi
    obtain ⟨l, rfl⟩ := exists_digit hj
    exact ⟨(k, l), by rw [sub_eq_iff_eq_add] at h; simpa [offset, add_comm] using h⟩

theorem gridNear_refl {a b : ℕ} (u : GridSite a b) : GridNear a b u u :=
  gridNear_iff.mpr ⟨0, 0, by decide, by decide, by simp⟩

theorem GridNear.symm {a b : ℕ} {u v : GridSite a b} (h : GridNear a b u v) :
    GridNear a b v u := by
  obtain ⟨i, j, hi, hj, he⟩ := gridNear_iff.mp h
  refine gridNear_iff.mpr ⟨-i, -j, by simpa using hi, by simpa using hj, ?_⟩
  push_cast at he ⊢
  linear_combination -he

/-- The complement of king adjacency on the cyclic grid. -/
def gridGraph (a b : ℕ) : SimpleGraph (GridSite a b) where
  Adj u v := ¬ GridNear a b u v
  symm := ⟨fun _ _ h hc => h hc.symm⟩
  loopless := ⟨fun u h => h (gridNear_refl u)⟩

instance (a b : ℕ) : DecidableRel (gridGraph a b).Adj :=
  fun u v => inferInstanceAs (Decidable (¬ GridNear a b u v))

/-- The close graph joins distinct sites separated by a single king move. -/
def closeGraph (a b : ℕ) : SimpleGraph (GridSite a b) := (gridGraph a b)ᶜ

theorem gridGraph_eq_compl_closeGraph (a b : ℕ) : gridGraph a b = (closeGraph a b)ᶜ := by
  simp [closeGraph]

/-- Adjacency in the close graph, with the displacement oriented from `v` to `u`. -/
theorem closeGraph_adj_iff {a b : ℕ} {u v : GridSite a b} :
    (closeGraph a b).Adj u v ↔ u ≠ v ∧
      ∃ i ∈ ({-1, 0, 1} : Finset ℤ), ∃ j ∈ ({-1, 0, 1} : Finset ℤ),
        u - v = ((i + 2 * (a : ℤ) * j : ℤ) : GridSite a b) := by
  have digit_mem (i : ℤ) : i ∈ ({-1, 0, 1} : Finset ℤ) ↔ |i| ≤ 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]
    omega
  rw [closeGraph, SimpleGraph.compl_adj]
  change (u ≠ v ∧ ¬¬GridNear a b u v) ↔ _
  rw [not_not]
  apply and_congr_right
  intro _
  constructor
  · intro h
    obtain ⟨i, j, hi, hj, he⟩ := gridNear_iff.mp h.symm
    exact ⟨i, (digit_mem i).mpr hi, j, (digit_mem j).mpr hj, he⟩
  · rintro ⟨i, hi, j, hj, he⟩
    exact (gridNear_iff.mpr ⟨i, j, (digit_mem i).mp hi, (digit_mem j).mp hj, he⟩).symm

/-- No nonzero grid displacement of at most three steps in each coordinate
wraps back to the origin. -/
private theorem short_relation {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {i j : ℤ}
    (hi : |i| ≤ 3) (hj : |j| ≤ 3)
    (h : ((i + 2 * (a : ℤ) * j : ℤ) : GridSite a b) = 0) : i = 0 ∧ j = 0 := by
  have ha' : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hb' : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hsize : |i + 2 * (a : ℤ) * j| < ((4 * a * b + 1 : ℕ) : ℤ) := calc
    _ ≤ |i| + 2 * (a : ℤ) * |j| := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide),
        abs_of_nonneg (Int.natCast_nonneg a)] using abs_add_le i (2 * (a : ℤ) * j)
    _ ≤ 3 + 2 * (a : ℤ) * 3 := by gcongr
    _ < _ := by push_cast; nlinarith [mul_nonneg (Int.natCast_nonneg a) (sub_nonneg.mpr hb')]
  have hz := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) hsize
  have hd : 2 * (a : ℤ) ∣ i := ⟨-j, by linear_combination hz⟩
  have hi0 := Int.eq_zero_of_abs_lt_dvd hd (show |i| < 2 * (a : ℤ) by omega)
  rw [hi0, zero_add, mul_eq_zero] at hz
  exact ⟨hi0, hz.resolve_left (by positivity)⟩

private def touching (p q : Cell) : Prop :=
  |digit q.1 - digit p.1| ≤ 1 ∧ |digit q.2 - digit p.2| ≤ 1

private instance (p q : Cell) : Decidable (touching p q) := by unfold touching; infer_instance

private theorem touching_of_close {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (u : GridSite a b) (p q : Cell)
    (h : GridNear a b (u + offset a b p) (u + offset a b q)) : touching p q := by
  obtain ⟨i, j, hi, hj, h⟩ := gridNear_iff.mp h
  have bound (k l : Fin 3) {t : ℤ} (ht : |t| ≤ 1) : |digit k - digit l - t| ≤ 3 := by
    have hk := abs_digit_le k
    have hl := abs_digit_le l
    rw [abs_le] at *
    omega
  have hz : (((digit q.1 - digit p.1 - i) + 2 * (a : ℤ) * (digit q.2 - digit p.2 - j) :
      ℤ) : GridSite a b) = 0 := by
    unfold offset at h
    push_cast at h ⊢
    linear_combination h
  obtain ⟨hx, hy⟩ := short_relation ha hb (bound _ _ hi) (bound _ _ hj) hz
  exact ⟨(sub_eq_zero.mp hx) ▸ hi, (sub_eq_zero.mp hy) ▸ hj⟩

private abbrev center : Cell := (1, 1)

private theorem offset_center (a b : ℕ) : offset a b center = 0 := by simp [offset, digit]

/-- In the three-by-three neighborhood of the center, at most four cells touch
two further distinct cells. The center already touches every cell in the box. -/
private theorem common_cells : ∀ p q : Cell, p ≠ center → q ≠ center → p ≠ q →
    (Finset.univ.filter fun t => touching p t ∧ touching q t).card ≤ 4 := by decide

/-- Three distinct centers, two in the king neighborhood of the first, have
at most four sites in their common closed neighborhood. -/
theorem card_le_four_of_gridNear_centers {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (GridSite a b)} {u v w : GridSite a b}
    (hv : GridNear a b u v) (hw : GridNear a b u w)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (huS : ∀ t ∈ S, GridNear a b u t) (hvS : ∀ t ∈ S, GridNear a b v t)
    (hwS : ∀ t ∈ S, GridNear a b w t) : S.card ≤ 4 := by
  classical
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, hq⟩ := hw
  have hp0 : p ≠ center := by rintro rfl; exact huv (by simpa [offset_center] using hp.symm)
  have hq0 : q ≠ center := by rintro rfl; exact huw (by simpa [offset_center] using hq.symm)
  have hpq : p ≠ q := by rintro rfl; exact hvw (hp.trans hq.symm)
  let C := Finset.univ.filter fun t => touching p t ∧ touching q t
  have hS : S ⊆ C.image (fun t => u + offset a b t) := by
    intro t ht
    obtain ⟨s, hs⟩ := huS t ht
    refine Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hs.symm⟩
    · exact touching_of_close ha hb u p s (hp ▸ hs ▸ hvS t ht)
    · exact touching_of_close ha hb u q s (hq ▸ hs ▸ hwS t ht)
  exact ((Finset.card_le_card hS).trans Finset.card_image_le).trans (common_cells p q hp0 hq0 hpq)

/-- Deleting any one unordered pair, including a nonedge or a diagonal, leaves
all color classes of size at most four. -/
theorem card_le_four_of_indep_deleteEdge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (e : Sym2 (GridSite a b)) (S : Finset (GridSite a b))
    (hS : ((gridGraph a b).deleteEdges {e}).IsIndepSet (S : Set (GridSite a b))) :
    S.card ≤ 4 := by
  classical
  induction e using Sym2.inductionOn with | _ x y =>
  by_contra! hsize
  let T := S \ {x, y}
  have hT : 2 < T.card := by
    have h := Finset.card_le_card_sdiff_add_card (s := S) (t := {x, y})
    have : ({x, y} : Finset (GridSite a b)).card ≤ 2 := Finset.card_le_two
    dsimp [T]
    omega
  have close {z : GridSite a b} (hz : z ∈ T) : ∀ t ∈ S, GridNear a b z t := by
    obtain ⟨hzS, hzxy⟩ := Finset.mem_sdiff.mp hz
    intro t ht
    by_cases heq : z = t
    · subst t; exact gridNear_refl z
    by_contra hfar
    apply hS hzS ht heq
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hfar, ?_⟩
    intro h
    have hpair : s(z, t) = s(x, y) := Set.mem_singleton_iff.mp h
    have hmem : z ∈ s(x, y) := hpair ▸ (Sym2.mem_iff.mpr (Or.inl rfl) : z ∈ s(z, t))
    exact hzxy (by simpa [Sym2.mem_iff] using hmem)
  obtain ⟨u, v, w, hu, hv, hw, huv, huw, hvw⟩ := Finset.two_lt_card_iff.mp hT
  exact hsize.not_ge (card_le_four_of_gridNear_centers ha hb (close hu v (Finset.mem_sdiff.mp hv).1)
    (close hu w (Finset.mem_sdiff.mp hw).1) huv huw hvw (close hu) (close hv) (close hw))

/-- Every independent set of the grid complement has size at most four. -/
theorem card_le_four_of_indep {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (GridSite a b)) (hS : (gridGraph a b).IsIndepSet (S : Set (GridSite a b))) :
    S.card ≤ 4 := by
  apply card_le_four_of_indep_deleteEdge ha hb s(0, 0) S
  intro u hu v hv huv hadj
  exact hS hu hv huv (SimpleGraph.deleteEdges_adj.mp hadj).1

/-- The independence-number bound for a single deletion, in the form used by
the chromatic-number criterion. -/
theorem indepNum_deleteEdge_le_four {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (e : Sym2 (GridSite a b)) : ((gridGraph a b).deleteEdges {e}).indepNum ≤ 4 := by
  obtain ⟨S, hind, hcard⟩ := ((gridGraph a b).deleteEdges {e}).exists_isNIndepSet_indepNum
  exact hcard ▸ card_le_four_of_indep_deleteEdge ha hb e S hind

/-- The independence number of the original grid complement is at most four. -/
theorem indepNum_gridGraph_le_four {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (gridGraph a b).indepNum ≤ 4 := by
  obtain ⟨S, hind, hcard⟩ := (gridGraph a b).exists_isNIndepSet_indepNum
  exact hcard ▸ card_le_four_of_indep ha hb S hind

end ErdosSwarm.Erdos944
