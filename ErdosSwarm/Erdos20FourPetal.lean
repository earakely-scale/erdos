import ErdosSwarm.Erdos20RankTwo
import ErdosSwarm.Erdos20Product

/-!
# Ten two-element sets with no four-petal sunflower

`tenEdges` is a graph on `Fin 9` with ten edges: the seven edges of `K₅` on `{0, 1, 2, 3, 4}`
left after removing `{0, 1}`, `{1, 2}` and `{3, 4}`, and the star `{5, 6}`, `{5, 7}`, `{5, 8}`.

* A four-petal sunflower of two-element sets has a kernel of at most one point. A nonempty
  kernel `{x}` needs four edges through `x`, but every vertex has degree at most 3. An empty
  kernel needs four pairwise disjoint edges, but a matching uses at most two edges on the five
  vertices `{0, …, 4}` and at most one edge of the star. The kernel checks every choice of four
  edges (`tenEdges_no_sunflower`).
* So `10 < Erdos20.f 2 4` (`ten_lt_f_two_four`), via the accepted
  `lt_f_iff_exists_sunflower_free`. The accepted transversal bound `pow_lt_f` gives `9`.
* The accepted product bound `pred_f_pow_le_pred_f_mul` then gives
  `10 ^ r < Erdos20.f (2 * r) 4` for every `r ≥ 1` (`ten_pow_lt_f_two_mul_four`).

The exact value of `Erdos20.f 2 4` is not determined here.
-/

namespace ErdosSwarm.Erdos20

open Finset

/-- Ten edges on `Fin 9`: `K₅` on `{0, …, 4}` minus `{0, 1}`, `{1, 2}`, `{3, 4}`, and the star
from `5` to `6`, `7`, `8`. -/
def tenEdges : Finset (Finset (Fin 9)) :=
  {{0, 2}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {5, 6}, {5, 7}, {5, 8}}

theorem tenEdges_card : tenEdges.card = 10 := by decide +kernel

theorem tenEdges_uniform : ∀ A ∈ tenEdges, A.card = 2 := by decide +kernel

/-- **Obstruction.** No four edges of `tenEdges` form a sunflower. -/
theorem tenEdges_no_sunflower :
    ¬ ∃ G ⊆ tenEdges, G.card = 4 ∧ ∃ K : Finset (Fin 9),
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
  rintro ⟨G, hGT, hG, K, hK⟩
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card_eq_four.mp hG
  have ha : a ∈ ({a, b, c, d} : Finset (Finset (Fin 9))) := by simp
  have hb : b ∈ ({a, b, c, d} : Finset (Finset (Fin 9))) := by simp
  have hc : c ∈ ({a, b, c, d} : Finset (Finset (Fin 9))) := by simp
  have hd : d ∈ ({a, b, c, d} : Finset (Finset (Fin 9))) := by simp
  -- Equal kernels for all six pairs fail for every four distinct edges. The hypotheses are
  -- ordered so that the kernel prunes early.
  have key : ∀ a ∈ tenEdges, ∀ b ∈ tenEdges, a ≠ b → ∀ c ∈ tenEdges, a ∩ c = a ∩ b →
      a ≠ c → b ∩ c = a ∩ b → b ≠ c → ∀ d ∈ tenEdges, a ∩ d = a ∩ b → b ∩ d = a ∩ b →
      c ∩ d = a ∩ b → a ≠ d → b ≠ d → c ≠ d → False := by
    decide +kernel
  have hab' := hK a ha b hb hab
  exact key a (hGT ha) b (hGT hb) hab c (hGT hc) ((hK a ha c hc hac).trans hab'.symm) hac
    ((hK b hb c hc hbc).trans hab'.symm) hbc d (hGT hd) ((hK a ha d hd had).trans hab'.symm)
    ((hK b hb d hd hbd).trans hab'.symm) ((hK c hc d hd hcd).trans hab'.symm) had hbd hcd

/-- **Obstruction**, for the `Set` families of `Erdos20.f`: ten two-element sets on `Fin 9` with
no four-petal sunflower. -/
theorem exists_two_uniform_ten_no_sunflower_four :
    ∃ F : Set (Set (Fin 9)), (∀ A ∈ F, A.ncard = 2) ∧ F.ncard = 10 ∧
      ¬ ∃ S ⊆ F, S.ncard = 4 ∧ IsSunflower S := by
  classical
  have hu : ∀ A ∈ ((↑) : Finset (Fin 9) → Set (Fin 9)) '' (tenEdges : Set (Finset (Fin 9))),
      A.ncard = 2 := by
    rintro _ ⟨A, hA, rfl⟩
    rw [Set.ncard_coe_finset]
    exact tenEdges_uniform A hA
  refine ⟨_, hu, ?_, ?_⟩
  · rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
      tenEdges_card]
  · rintro ⟨S, hSF, hScard, K, hK⟩
    -- Pull the petals and their common intersection back to finsets.
    obtain ⟨G, hGcard, hGmem⟩ := exists_finset_family (by decide : 0 < 2)
      (by omega : 0 < S.ncard) (fun A hA => hu A (hSF hA))
    apply tenEdges_no_sunflower
    refine ⟨G, ?_, hGcard.trans hScard, K.toFinset, ?_⟩
    · intro A hA
      obtain ⟨B, hB, heq⟩ := hSF ((hGmem A).mp hA)
      exact Finset.coe_injective heq ▸ hB
    · intro A hA B hB hne
      apply Finset.coe_injective
      simpa only [Finset.coe_inter, Set.coe_toFinset] using
        hK ((hGmem A).mp hA) ((hGmem B).mp hB) (Finset.coe_injective.ne hne)

/-- **Erdős #20, rank two, four petals.** `10 < Erdos20.f 2 4`: the ten edges of `tenEdges`
carry no four-petal sunflower. -/
theorem ten_lt_f_two_four : 10 < _root_.Erdos20.f 2 4 := by
  obtain ⟨F, hu, hcard, hfree⟩ := exists_two_uniform_ten_no_sunflower_four
  exact (lt_f_iff_exists_sunflower_free (by decide) (by decide)).mpr
    ⟨Fin 9, F, hu, hcard.ge, hfree⟩

/-- **Erdős #20, four petals, even ranks.** `10 ^ r < Erdos20.f (2 * r) 4` for every `r ≥ 1`,
from `ten_lt_f_two_four` and the product bound `pred_f_pow_le_pred_f_mul`. -/
theorem ten_pow_lt_f_two_mul_four : ∀ r : ℕ, 1 ≤ r → 10 ^ r < _root_.Erdos20.f (2 * r) 4 := by
  intro r hr
  have hpow := pred_f_pow_le_pred_f_mul (n := 2) (k := 4) (by decide) (by decide) hr
  have h10 : 10 ≤ _root_.Erdos20.f 2 4 - 1 := by
    have := ten_lt_f_two_four
    omega
  have hle : 10 ^ r ≤ (_root_.Erdos20.f 2 4 - 1) ^ r := Nat.pow_le_pow_left h10 r
  have hpos : 0 < 10 ^ r := by positivity
  omega

end ErdosSwarm.Erdos20
