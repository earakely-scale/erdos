import ErdosSwarm.Erdos530
import ErdosSwarm.Erdos530BoxAverage

/-!
# Ruzsa's Sidon set in a short box (Erdős Problem 530)

Section 2 of `experiments/erdos530/dense-structured/NOTES.md` takes a box with
`L * w = p * (p - 1)` to use Ruzsa's construction in `ZMod (L * w)`. See also
§2 of Dohyun Park's paper (DOI 10.5281/zenodo.24528338). If `D` occupies `k` box points,
translate averaging gives a Sidon subset of size at least `k / p` in the box.
In the full box this gives at least `p - 1` points.
-/

open Finset

namespace ErdosSwarm.Erdos530

/-- Some Sidon subset of the part of `D` in the box has size at least the box count divided by `p`. -/
theorem exists_sidon_subset_of_box_ruzsa {p q w L : ℕ} [Fact p.Prime]
    (hLw : L * w = p * (p - 1)) (hw : 2 * (w - 1) < q) (D : Finset (ZMod (L * q))) :
    ∃ T ⊆ D, IsSidon (T : Set (ZMod (L * q))) ∧
      (∀ z ∈ T, (ZMod.castHom (dvd_mul_left q L) (ZMod q) z).val < w) ∧
      ((univ : Finset (Fin w × Fin L)).filter fun x => boxPoint q x ∈ D).card ≤ p * T.card := by
  classical
  obtain ⟨B, hBcard, hB⟩ : ∃ B : Finset (ZMod (L * w)),
      B.card = p - 1 ∧ IsSidon (B : Set (ZMod (L * w))) := by
    rw [hLw]
    obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
      (inferInstance : IsCyclic (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hu
    have hroot : IsPrimitiveRoot u (p - 1) := hu ▸ IsPrimitiveRoot.orderOf u
    exact ⟨_, ruzsa_sidon (hroot.map_of_injective (f := Units.coeHom (ZMod p))
      Units.val_injective)⟩
  let π := ZMod.castHom (dvd_mul_left q L) (ZMod q)
  have hwq : w ≤ q := by omega
  have hbox (x : Fin w × Fin L) : (π (boxPoint q x)).val < w := by
    simp [π, boxPoint, ZMod.val_natCast_of_lt (x.1.isLt.trans_le hwq)]
  obtain ⟨T, hTD, hT, hcard⟩ :=
    exists_sidon_subset_of_box hw (D.filter fun z => (π z).val < w) B hB
  refine ⟨T, hTD.trans (filter_subset _ D), hT, fun z hz => (mem_filter.mp (hTD hz)).2, ?_⟩
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  simpa only [mem_filter, hbox, and_true, hBcard, hLw, mul_right_comm p (p - 1) T.card]
    using hcard

/-- A full short box of `p * (p - 1)` points contains a Sidon set of at least `p - 1` points. -/
theorem exists_sidon_in_box_card_ge {p q w L : ℕ} [Fact p.Prime]
    (hLw : L * w = p * (p - 1)) (hw : 2 * (w - 1) < q) :
    ∃ T : Finset (ZMod (L * q)), IsSidon (T : Set (ZMod (L * q))) ∧
      (∀ z ∈ T, (ZMod.castHom (dvd_mul_left q L) (ZMod q) z).val < w) ∧ p - 1 ≤ T.card := by
  classical
  let D := (univ : Finset (Fin w × Fin L)).image (boxPoint q)
  obtain ⟨T, _, hT, hloc, hcard⟩ := exists_sidon_subset_of_box_ruzsa hLw hw D
  refine ⟨T, hT, hloc, Nat.le_of_mul_le_mul_left ?_ (Fact.out : p.Prime).pos⟩
  rw [filter_true_of_mem (fun x hx => mem_image_of_mem (boxPoint q) hx)] at hcard
  simpa only [card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm w L, hLw] using hcard

end ErdosSwarm.Erdos530
