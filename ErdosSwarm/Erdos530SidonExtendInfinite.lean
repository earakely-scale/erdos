import ErdosSwarm.Erdos530SidonMaximal
import ErdosSwarm.Erdos530SidonMaximalCard

/-!
# Infinite Sidon extensions (Erdős Problem 530)

In an abelian group with injective doubling, every Sidon subset of an infinite set `B` extends to an
infinite Sidon subset of `B`. A maximal Sidon subset of `B` cannot be finite, because the greedy
count `card_le_of_maximal_isSidon` would bound the size of every finite subset of `B`.
-/

namespace ErdosSwarm

/-- A Sidon subset of an infinite set `B` extends to an infinite Sidon subset of `B`. -/
theorem exists_infinite_isSidon_of_subset {G : Type*} [AddCommGroup G]
    (h2 : Function.Injective fun x : G => x + x) {S B : Set G}
    (hS : IsSidon S) (hSB : S ⊆ B) (hB : B.Infinite) :
    ∃ T, S ⊆ T ∧ T ⊆ B ∧ T.Infinite ∧ IsSidon T := by
  obtain ⟨T, hST, hT⟩ := exists_maximal_isSidon hS hSB
  refine ⟨T, hST, hT.prop.1, fun hfin => ?_, hT.prop.2⟩
  lift T to Finset G using hfin
  obtain ⟨C, hCB, hC⟩ := hB.exists_subset_card_eq (T.card + T.card ^ 2 + T.card ^ 3 + 1)
  have h := card_le_of_maximal_isSidon h2 (B := C) hT.prop.2 fun x hx hxT hs =>
    hxT (hT.le_of_ge ⟨Set.union_subset hT.prop.1 (Set.singleton_subset_iff.2 (hCB hx)), hs⟩
      Set.subset_union_left (Or.inr rfl))
  omega

end ErdosSwarm
