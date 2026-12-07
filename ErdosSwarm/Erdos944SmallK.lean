import ErdosSwarm.Erdos944Strip2
import ErdosSwarm.Erdos944Uniform

/-!
# A uniform cutoff of 15 for Erdős #944

This Lean-checked construction gives a graph on `(k - 1) * (r + 1)^2 + 1` vertices
for every `r ≥ 1` and every `k ≥ 15`, as well as for `k = 7, 9, 10, 11, 13`.
A two-row strip realizes every even tile count at least six. The three-by-three
square realizes nine tiles. Gluing that square to a strip realizes every odd
tile count at least fifteen. This lowers the uniform cutoff of 28 in
`experiments/erdos944/large-k/large-k.tex` (Theorem `uniform`).
-/

open Erdos944 SimpleGraph

universe u

namespace ErdosSwarm.Erdos944.LargeK

/-- The strip and square constructions give the prescribed chromatic number on
`(k - 1) * (r + 1)^2 + 1` vertices. -/
theorem isErdos944_uniform_fifteen (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 15 ≤ k ∨ k ∈ ({7, 9, 10, 11, 13} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V),
      Nat.card V = (k - 1) * (r + 1) ^ 2 + 1 ∧ G.IsErdos944 k r := by
  cases k with
  | zero => norm_num at hk
  | succ m =>
    have hs : 2 ≤ r + 1 := Nat.succ_le_succ hr
    have strip (b : ℕ) (hb : 3 ≤ b) : Realizable ((r + 1) ^ 2) (2 * b) r :=
      ⟨SquareSite (r + 1) 2 b, inferInstance, squareGraph (r + 1) 2 b,
        squareGraph_two_hyp944 hs hb⟩
    have square : Realizable ((r + 1) ^ 2) 9 r :=
      realizable_square (a := 3) (b := 3) hs le_rfl le_rfl
    have blocks : Realizable ((r + 1) ^ 2) m r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      by_cases he : m % 2 = 0
      · simpa only [show 2 * (m / 2) = m by omega] using strip (m / 2) (by omega)
      by_cases h9 : m = 9
      · simpa only [h9] using square
      have hq : r + 2 ≤ (r + 1) ^ 2 := by nlinarith
      simpa only [show 9 + 2 * ((m - 9) / 2) = m by omega] using
        square.add hq (strip ((m - 9) / 2) (by omega))
    obtain ⟨V, _, G, hG⟩ := blocks
    have h := hG.comap (Equiv.ulift : ULift.{u} V ≃ V)
    exact ⟨_, inferInstance, _, by simpa only [Nat.succ_sub_one, Nat.mul_comm m] using h.1,
      isErdos944_of_hyp944 h⟩

/-- Every listed chromatic number admits a finite vertex-critical graph whose
chromatic number survives deletion of any set of at most `r` edges. -/
theorem isErdos944_strip (r : ℕ) (hr : 1 ≤ r) (k : ℕ)
    (hk : 15 ≤ k ∨ k ∈ ({7, 9, 10, 11, 13} : Finset ℕ)) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  obtain ⟨V, hV, G, _, hG⟩ := isErdos944_uniform_fifteen.{u} r hr k hk
  exact ⟨V, hV, G, hG⟩

end ErdosSwarm.Erdos944.LargeK
