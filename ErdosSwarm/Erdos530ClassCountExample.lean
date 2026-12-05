import ErdosSwarm.Erdos530SymbolSpace

/-!
# Deleting one point can raise the modular class count from `p` to `p²`

For a prime `p`, encode a square grid by `2 * p * i + j` with `i, j < p`. The coordinates
separate all `p²` symbols modulo `p` and preserve pair-sum equalities. Adjoining the
single point `p` forces every sum-preserving map into an abelian group to be affine
in the encoded integer. The augmented grid has exactly `p` distinct symbols modulo `p`.

This Lean-checked finite example concerns the role of restrictions in §6 of
`experiments/erdos530/lower-middle-energy/NOTES.md`. The October 2026 sidon-palomar
report introduces the modular criterion in Proposition 7.2 and gives a related construction
with several added points in Theorem 7.4. The grid has high additive energy. The structural
implication from popular differences to a modular or row gain remains open.
-/

namespace ErdosSwarm.Erdos530SymbolSpace

open Finset

/-- The square grid encoded with stride `2 * p`, so sums of two offsets incur no carry. -/
def spreadGrid (p : ℕ) : Finset ℕ :=
  ((range p) ×ˢ (range p)).image fun ij => 2 * p * ij.1 + ij.2

theorem mem_spreadGrid {p n : ℕ} :
    n ∈ spreadGrid p ↔ ∃ i < p, ∃ j < p, n = 2 * p * i + j := by
  constructor
  · rintro hn
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := mem_image.mp hn
    exact ⟨i, mem_range.mp (mem_product.mp hij).1, j, mem_range.mp (mem_product.mp hij).2, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr hj⟩, rfl⟩

private def coords (p n : ℕ) : ℕ × ℕ := (n / (2 * p), n % (2 * p))

private theorem coords_encode {p : ℕ} (i j : ℕ) (hj : j < 2 * p) :
    coords p (2 * p * i + j) = (i, j) := by
  rw [Nat.add_comm (2 * p * i)]
  simp [coords, Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p), Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj]

theorem card_spreadGrid (p : ℕ) : (spreadGrid p).card = p ^ 2 := by
  unfold spreadGrid
  rw [card_image_of_injOn, card_product, card_range, pow_two]
  intro a ha b hb hab
  have ha' := mem_range.mp (mem_product.mp ha).2
  have hb' := mem_range.mp (mem_product.mp hb).2
  simpa only [coords_encode _ _ (by omega : a.2 < 2 * p),
    coords_encode _ _ (by omega : b.2 < 2 * p)] using congrArg (coords p) hab

theorem self_notMem_spreadGrid (p : ℕ) : p ∉ spreadGrid p := by
  intro h
  obtain ⟨i, _, j, hj, he⟩ := mem_spreadGrid.mp h
  rw [Nat.add_comm (2 * p * i)] at he
  have hm := congrArg (fun n => n % (2 * p)) he
  simp only [Nat.mod_eq_of_lt (by omega : p < 2 * p), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : j < 2 * p)] at hm
  omega

theorem card_insert_spreadGrid (p : ℕ) : (insert p (spreadGrid p)).card = p ^ 2 + 1 := by
  rw [card_insert_of_notMem (self_notMem_spreadGrid p), card_spreadGrid]

theorem erase_insert_spreadGrid (p : ℕ) : (insert p (spreadGrid p)).erase p = spreadGrid p :=
  erase_insert (self_notMem_spreadGrid p)

private theorem coords_add {p x y : ℕ} (hx : x ∈ spreadGrid p) (hy : y ∈ spreadGrid p) :
    coords p (x + y) = coords p x + coords p y := by
  obtain ⟨i, _, j, hj, rfl⟩ := mem_spreadGrid.mp hx
  obtain ⟨k, _, l, hl, rfl⟩ := mem_spreadGrid.mp hy
  rw [show 2 * p * i + j + (2 * p * k + l) = 2 * p * (i + k) + (j + l) by ring,
    coords_encode _ _ (by omega), coords_encode _ _ (by omega), coords_encode _ _ (by omega)]
  rfl

/-- Both grid coordinates preserve equal sums and distinguish the `p²` points modulo `p`. -/
theorem classCount_spreadGrid (p : ℕ) [Fact p.Prime] :
    classCount (ZMod p) (spreadGrid p) = p ^ 2 := by
  let f (x : spreadGrid p) : ZMod p × ZMod p := ((coords p x).1, (coords p x).2)
  rw [← card_spreadGrid]
  apply classCount_eq_card_of_injective (ZMod p) (spreadGrid p) f
  · intro a b c d habcd
    have e := congrArg (coords p) habcd
    rw [coords_add a.property b.property, coords_add c.property d.property] at e
    simpa only [f, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Nat.cast_add] using
      congrArg (fun z : ℕ × ℕ => ((z.1 : ZMod p), (z.2 : ZMod p))) e
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_spreadGrid.mp ha
    obtain ⟨k, hk, l, hl, rfl⟩ := mem_spreadGrid.mp hb
    simp only [f, coords_encode _ _ (by omega : j < 2 * p),
      coords_encode _ _ (by omega : l < 2 * p), Prod.mk.injEq] at e
    have h₁ := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff i k p).mp e.1) hi hk
    have h₂ := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff j l p).mp e.2) hj hl
    exact Subtype.ext (show 2 * p * i + j = 2 * p * k + l by rw [h₁, h₂])

private theorem mem_augmented_of_le {p j : ℕ} (hp : 0 < p) (hj : j ≤ p) :
    j ∈ insert p (spreadGrid p) := by
  rcases hj.eq_or_lt with rfl | hj
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_spreadGrid.mpr ⟨0, hp, j, hj, by simp⟩)

/-- Every sum-preserving map on the augmented grid is affine in the integer argument.
The midpoint and the relation `p + p = 2 * p + 0` determine the step between rows. -/
theorem eq_affine_of_preservesSums_insert_spreadGrid {p : ℕ} (hp : 2 ≤ p)
    {G : Type*} [AddCommGroup G]
    (f : ↥(insert p (spreadGrid p)) → G) (hf : PreservesSums (insert p (spreadGrid p)) f) :
    ∃ u v : G, ∀ a : ↥(insert p (spreadGrid p)), f a = u + (a : ℕ) • v := by
  have hsmall : ∀ j ≤ p, j ∈ insert p (spreadGrid p) := fun _ => mem_augmented_of_le (by omega)
  have h0 := hsmall 0 (Nat.zero_le p)
  let u := f ⟨0, h0⟩
  let g (n : ℕ) : G := if hn : n ∈ insert p (spreadGrid p) then f ⟨n, hn⟩ - u else 0
  have hg0 : g 0 = 0 := by simp [g, u]
  have hadd {x y : ℕ} (hx : x ∈ insert p (spreadGrid p)) (hy : y ∈ insert p (spreadGrid p))
      (hxy : x + y ∈ insert p (spreadGrid p)) : g (x + y) = g x + g y := by
    have e := hf ⟨x + y, hxy⟩ ⟨0, h0⟩ ⟨x, hx⟩ ⟨y, hy⟩ (Nat.add_zero (x + y))
    simp only [g, dif_pos hxy, dif_pos hx, dif_pos hy]
    rw [eq_sub_of_add_eq e]
    dsimp only [u]
    abel
  have along (d k : ℕ) (hd : d ∈ insert p (spreadGrid p))
      (hmem : ∀ i ≤ k, d * i ∈ insert p (spreadGrid p)) (i : ℕ) (hi : i ≤ k) :
      g (d * i) = i • g d := by
    induction i with
    | zero => simp [hg0]
    | succ i ih =>
      rw [Nat.mul_succ, hadd (hmem i (by omega)) hd (by simpa [Nat.mul_succ] using hmem _ hi),
        ih (by omega), succ_nsmul]
  have base (j : ℕ) (hj : j ≤ p) : g j = j • g 1 := by
    simpa using along 1 p (hsmall 1 (by omega)) (by simpa using hsmall) j hj
  have row (i : ℕ) (hi : i < p) : 2 * p * i ∈ insert p (spreadGrid p) :=
    mem_insert_of_mem (mem_spreadGrid.mpr ⟨i, hi, 0, by omega, by simp⟩)
  have hstride : 2 * p ∈ insert p (spreadGrid p) := by simpa using row 1 (by omega)
  have stride : g (2 * p) = (2 * p) • g 1 := by
    rw [two_mul, hadd (hsmall p le_rfl) (hsmall p le_rfl) (by simpa [two_mul] using hstride),
      base p le_rfl, add_nsmul]
  refine ⟨u, g 1, fun a => ?_⟩
  have normalized : g a = (a : ℕ) • g 1 := by
    obtain ⟨n, hn⟩ := a
    rcases mem_insert.mp hn with rfl | hgrid
    · exact base _ le_rfl
    · obtain ⟨i, hi, j, hj, rfl⟩ := mem_spreadGrid.mp hgrid
      have ri := along (2 * p) (p - 1) hstride (fun r hr => row r (by omega)) i (by omega)
      change g (2 * p * i + j) = (2 * p * i + j) • g 1
      rw [hadd (row i hi) (hsmall j hj.le) hn, base j hj.le, ri, stride, add_nsmul,
        ← mul_nsmul]
  simpa only [g, dif_pos a.property, sub_eq_iff_eq_add, add_comm ((a : ℕ) • g 1) u] using
    normalized

/-- When the symbol map is affine in the integer argument, its classes are exactly
the residue classes occupied by the set. -/
theorem classCount_eq_card_residues_of_affine {p : ℕ} [Fact p.Prime] (A : Finset ℕ)
    (haff : ∃ u v : SymbolSpace (ZMod p) A, ∀ a : A, symbol (ZMod p) A a = u + (a : ℕ) • v) :
    classCount (ZMod p) A = (A.image (Nat.cast : ℕ → ZMod p)).card := by
  classical
  obtain ⟨u, v, h⟩ := haff
  apply le_antisymm
  · have hs : univ.image (symbol (ZMod p) A) ⊆
        (A.image (Nat.cast : ℕ → ZMod p)).image (fun t => u + t • v) := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨((a : ℕ) : ZMod p), mem_image_of_mem _ a.property,
        by rw [h, Nat.cast_smul_eq_nsmul]⟩
    exact (card_le_card hs).trans card_image_le
  · let f (a : A) : ZMod p := (a : ℕ)
    have hf : PreservesSums A f := fun _ _ _ _ he => by
      simpa [f] using congrArg (Nat.cast (R := ZMod p)) he
    have hs : A.image (Nat.cast : ℕ → ZMod p) ⊆ univ.image f := by
      rintro y hy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨⟨a, ha⟩, mem_univ _, rfl⟩
    exact (card_le_card hs).trans (card_image_le_classCount (ZMod p) A f hf)

/-- The affine formula identifies the symbols of the augmented grid by their residue
modulo `p`. The first row realizes every residue. -/
theorem classCount_insert_spreadGrid (p : ℕ) [Fact p.Prime] :
    classCount (ZMod p) (insert p (spreadGrid p)) = p := by
  have hp : p.Prime := Fact.out
  rw [classCount_eq_card_residues_of_affine _ (eq_affine_of_preservesSums_insert_spreadGrid
    hp.two_le _ (symbol_preservesSums (ZMod p) (insert p (spreadGrid p))))]
  have residues : (insert p (spreadGrid p)).image (Nat.cast : ℕ → ZMod p) = univ :=
    eq_univ_of_forall fun r => mem_image.mpr ⟨r.val, mem_augmented_of_le hp.pos r.val_lt.le,
      ZMod.natCast_zmod_val r⟩
  rw [residues, card_univ, ZMod.card]

-- At p = 3 the midpoint is the tenth point. Deleting it restores all nine classes.
example : (insert 3 (spreadGrid 3)).card = 10 ∧ classCount (ZMod 3) (insert 3 (spreadGrid 3)) = 3 ∧
    (spreadGrid 3).card = 9 ∧ classCount (ZMod 3) (spreadGrid 3) = 9 :=
  ⟨card_insert_spreadGrid 3, classCount_insert_spreadGrid 3, card_spreadGrid 3, classCount_spreadGrid 3⟩

end ErdosSwarm.Erdos530SymbolSpace
