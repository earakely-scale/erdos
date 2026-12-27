import ErdosSwarm.Erdos530HPerfectAlmostBipartite
import ErdosSwarm.Erdos530MobiusNotHPerfect
import ErdosSwarm.Erdos530MobiusThreshold
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Erdős #530. The h-perfect deletion number of a routed Möbius grid

This completes §3 of `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` for
`routed` graphs of `mob k`. For odd `k ≥ 3`, Lean checks that `τ_nhp = k - 1` for every
choice of odd route lengths at least three. The identification of the integer host
`G[X]` of EP4 with such a graph stays on paper. This leaves the Sidon subset bound of
Phal and Gemini unchanged.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

open Erdos530HPerfect

/-- If the endpoint colours disagree outside `S`, cutting all but one of the routes
in `S` suffices for h-perfection. When `S` is empty, the whole graph is bipartite. -/
theorem exists_hPerfect_routed {V E : Type*} [Finite V] [Finite E] (src tgt : E → V) (s : E → ℕ)
    (c : V → Bool) (S : Finset E) (hS : ∀ e, e ∉ S → c (src e) ≠ c (tgt e)) :
    ∃ D : Finset (V ⊕ (Σ e : E, Fin (2 * s e + 2))), D.card = S.card - 1 ∧
      HPerfect ((routed src tgt s).induce {v | v ∉ D}) := by
  classical
  -- Cut the first interior vertex on each exceptional route.
  let first : E → V ⊕ (Σ e : E, Fin (2 * s e + 2)) := fun e => .inr ⟨e, ⟨0, by omega⟩⟩
  let T := S.image first
  have hT : T.card = S.card :=
    Finset.card_image_of_injective _ fun _ _ h => congrArg Sigma.fst (Sum.inr.inj h)
  -- Alternate backwards from the target. Vertex j+1 has the target colour for even j.
  let F : V ⊕ (Σ e : E, Fin (2 * s e + 2)) → Bool :=
    Sum.elim c fun q => xor (c (tgt q.1)) q.2.val.bodd
  have hF : ∀ e j, j ≤ 2 * s e + 2 →
      F (rv src tgt s e (j + 1)) = xor (c (tgt e)) j.bodd := by
    intro e j hj
    rcases hj.eq_or_lt with rfl | h
    · simp [rv, F]
    · simp [rv, F, h]
  have step : ∀ e j, j ≤ 2 * s e + 2 → rv src tgt s e (j + 1) ∉ T →
      F (rv src tgt s e j) ≠ F (rv src tgt s e (j + 1)) := by
    intro e j hj hv
    rw [hF e j hj]
    cases j with
    | zero =>
      have he : e ∉ S := fun h => hv (by
        rw [show rv src tgt s e 1 = first e by simp [rv, first]]
        exact Finset.mem_image_of_mem first h)
      simpa [rv, F] using hS e he
    | succ i =>
      rw [hF e i (by omega)]
      simp
  have col : ((routed src tgt s).induce {v | v ∉ T}).Coloring Bool :=
    SimpleGraph.Coloring.mk (fun x => F x.1) (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      change (routed src tgt s).Adj x y at h
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with
        ⟨e, j, hj, rfl, rfl⟩ | ⟨e, j, hj, rfl, rfl⟩
      · exact step e j hj hy
      · exact (step e j hj hx).symm)
  rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
  · exact ⟨T, by rw [← hT, h]; simp, hPerfect_of_coloring_bool col⟩
  · refine ⟨T.erase v, by rw [Finset.card_erase_of_mem hv, hT], ?_⟩
    have hp := hPerfect_of_transversal (G := routed src tgt s) (↑T) hv col
    rw [← Finset.coe_erase] at hp
    exact hp

private abbrev GridEdge (k : ℕ) := {e : (Fin k × Fin k) × (Fin k × Fin k) //
  (mob k).Adj e.1 e.2 ∧ toLex e.1 < toLex e.2}

private theorem grid_cover {k : ℕ} (u v : Fin k × Fin k) (h : (mob k).Adj u v) :
    ∃ e : GridEdge k, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u) := by
  rcases lt_or_gt_of_ne (show toLex u ≠ toLex v from fun e => h.ne (toLex.injective e)) with l | l
  · exact ⟨⟨(u, v), h, l⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(v, u), h.symm, l⟩, .inr ⟨rfl, rfl⟩⟩

/-- The row of the last-column end uniquely identifies a closure edge. -/
private theorem card_closures {k : ℕ} (hk3 : 3 ≤ k) (S : Finset (GridEdge k))
    (mem : ∀ e : GridEdge k, e ∈ S ↔ clos k e.1.1 e.1.2 ∨ clos k e.1.2 e.1.1) :
    S.card = k := by
  let row (e : GridEdge k) := if e.1.2.2.val = 0 then e.1.1.1 else e.1.2.1
  calc
    S.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun e _ => row e) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro e he f hf h
        have a := (mem e).1 he
        have b := (mem f).1 hf
        have hor : e.1 = f.1 ∨ e.1 = f.1.swap := by
          simp only [row, Fin.ext_iff] at h
          simp only [clos] at a b
          simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap, Fin.ext_iff]
          split_ifs at h <;> omega
        rcases hor with eq | eq
        · exact Subtype.ext eq
        · have lt := e.2.2
          rw [eq] at lt
          exact absurd lt (not_lt_of_ge f.2.2.le)
      · intro r _
        let u : Fin k × Fin k := (r, ⟨k - 1, by omega⟩)
        let v : Fin k × Fin k := (⟨k - 1 - r.val, by omega⟩, ⟨0, by omega⟩)
        have hc : clos k u v :=
          ⟨by change k - 1 + 1 = k; omega, rfl, by change r.val + (k - 1 - r.val) + 1 = k; omega⟩
        have hne : u ≠ v := by simp only [u, v, ne_eq, Prod.mk.injEq, Fin.ext_iff]; omega
        obtain ⟨e, he⟩ := grid_cover u v ⟨hne, .inl (.inr (.inr hc))⟩
        rcases he with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨e, (mem e).2 (.inl (by rw [a, b]; exact hc)), by simp [row, a, b, u, v]⟩
        · exact ⟨e, (mem e).2 (.inr (by rw [a, b]; exact hc)),
            by simp [row, b, u, show k - 1 ≠ 0 by omega]⟩
    _ = k := by simp

/-- **The h-perfect deletion number is exactly k − 1.** Each grid edge is routed
once, in lexicographic order, with an arbitrary odd length at least three. -/
theorem tau_routed_mob {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k)
    (s : {e : (Fin k × Fin k) × (Fin k × Fin k) //
      (mob k).Adj e.1 e.2 ∧ toLex e.1 < toLex e.2} → ℕ) :
    (∀ D : Finset _, D.card ≤ k - 2 →
      ¬ HPerfect ((routed (fun e => e.1.1) (fun e => e.1.2) s).induce {v | v ∉ D})) ∧
    ∃ D : Finset _, D.card = k - 1 ∧
      HPerfect ((routed (fun e => e.1.1) (fun e => e.1.2) s).induce {v | v ∉ D}) := by
  classical
  refine ⟨not_hPerfect_routed_of_card_le (G := mob k) _ _ s grid_cover
    (hasOddK4_of_card_le hk hk3), ?_⟩
  let S := Finset.univ.filter fun e : GridEdge k => clos k e.1.1 e.1.2 ∨ clos k e.1.2 e.1.1
  have hS : S.card = k := card_closures hk3 S (by simp [S])
  obtain ⟨D, hD, h⟩ := exists_hPerfect_routed (fun e : GridEdge k => e.1.1) (fun e => e.1.2) s
    (fun v => decide ((v.1.val + v.2.val) % 2 = 0)) S (by
      intro e he h
      have := (parity hk e.2.1).not.1 (by simpa [S] using he)
      simp only [decide_eq_decide] at h
      omega)
  exact ⟨D, by rw [hD, hS], h⟩

end ErdosSwarm.Erdos530MobiusGrid
