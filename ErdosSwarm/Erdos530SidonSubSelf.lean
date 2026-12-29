import ErdosSwarm.Erdos530SidonDiff

/-!
# The difference set of a Sidon set (Erdős Problem 530)

With repeated summands allowed in the Sidon condition (Park, §1, Zenodo 10.5281/zenodo.24528338),
each nonzero difference determines an ordered pair of distinct elements. The diagonal contributes
just zero when the set is nonempty.
-/

open scoped Pointwise

namespace ErdosSwarm

/-- A nonempty finite Sidon set has one nonzero difference per ordered pair of distinct elements. -/
theorem card_sub_self_of_isSidon {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : IsSidon (A : Set G)) (hne : A.Nonempty) :
    (A - A).card = A.card * (A.card - 1) + 1 := by
  have herase : (A - A).erase 0 = A.offDiag.image (fun p => p.1 - p.2) := by
    ext x
    rw [Finset.mem_erase, Finset.mem_sub, Finset.mem_image]
    constructor
    · rintro ⟨hx, a, ha, b, hb, rfl⟩
      exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, sub_ne_zero.mp hx⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
      exact ⟨sub_ne_zero.mpr hab, a, ha, b, hb, rfl⟩
  rw [← Finset.card_erase_add_one hne.zero_mem_sub, herase, Finset.card_image_of_injOn,
    Finset.offDiag_card, Nat.mul_sub_one]
  rw [Finset.coe_offDiag]
  exact isSidon_iff_injOn_sub.mp hA

end ErdosSwarm
