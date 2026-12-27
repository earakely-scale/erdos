import ErdosSwarm.Erdos530MobiusRoute
import ErdosSwarm.Erdos530OddK4NotHPerfect

/-!
# Erdős #530 BOUND P9de: an induced odd-face `K₄` subdivision is not h-perfect

Paper: `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §3. This links
`HasInducedOddK4` of `Erdos530MobiusRoute` to the subdivision `sub ℓ` of `Erdos530OddK4Cert`.

**Lean-checked here:**

* `HasInducedOddK4.exists_embedding`: an induced odd-face subdivision avoiding `D` gives an
  induced copy of some `sub ℓ` in the graph without `D`, with all `ℓ p ≥ 3` and four odd faces.
* `HasInducedOddK4.not_hPerfect`: so that graph is not h-perfect, by `Erdos530OddK4NotHPerfect`.
* `not_hPerfect_routed_of_card_le`: if `G` keeps an odd-face `K₄` after any `n` deletions, then a
  graph obtained from `G` by routing its edges along odd paths of length at least three is still
  not h-perfect after any `n` deletions. This is the step from (M) to `τ_nhp ≥ k - 1`.

**Still on paper:** (M) for general odd `k`, which supplies the hypothesis with `n = k - 2` (here
only `k = 3` is an instance), and the upper bound `τ_nhp ≤ k - 1`. No bound for Sidon subsets
changes.
-/

namespace ErdosSwarm.Erdos530MobiusGrid
open Erdos530HPerfect Erdos530OddK4Cert Erdos530OddK4NotHPerfect

namespace Embed

/-- The map of the subdivision into the host, given by the branch vertices and by the inner
vertices of the six walks, sends vertex `i` of path `p` to vertex `i` of the walk. -/
private theorem map_pv {W : Type*} {G : SimpleGraph W} {b : Fin 4 → W}
    (P : ∀ i j, G.Walk (b i) (b j)) (p : Fin 6) (h1 : 1 ≤ (P (src p) (tgt p)).length) (i : ℕ)
    (hi : i ≤ (P (src p) (tgt p)).length) :
    Sum.elim b (fun q : Σ p : Fin 6, Fin ((P (src p) (tgt p)).length - 1) =>
      (P (src q.1) (tgt q.1)).getVert (q.2.val + 1))
        (pv (fun p => (P (src p) (tgt p)).length) p i) = (P (src p) (tgt p)).getVert i := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp [pv_zero]
  rcases hi.eq_or_lt with rfl | hi
  · rw [pv_last (fun p => (P (src p) (tgt p)).length) p h1]
    simp
  · obtain ⟨j, rfl⟩ : ∃ j : Fin ((P (src p) (tgt p)).length - 1), i = j.val + 1 :=
      ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [pv_inner (fun p => (P (src p) (tgt p)).length) p j]
    rfl

private theorem src_lt : ∀ p, src p < tgt p := by decide
private theorem ends_ne : ∀ p q, p ≠ q → (src p, tgt p) ≠ (src q, tgt q) := by decide
private theorem exists_path : ∀ a c, a < c → ∃ p, src p = a ∧ tgt p = c := by decide
private theorem exists_other : ∀ l p, ∃ q, p ≠ q ∧ (l = src q ∨ l = tgt q) := by decide

end Embed

open Embed

/-- **An induced odd-face subdivision contains some `sub ℓ` as an induced subgraph**, with
every path of length at least three and all four faces odd. -/
theorem HasInducedOddK4.exists_embedding {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (h : HasInducedOddK4 G D) : ∃ ℓ : Fin 6 → ℕ, (∀ p, 3 ≤ ℓ p) ∧ (∀ t, Odd (faceLen ℓ t)) ∧
      Nonempty (sub ℓ ↪g G.induce {v | v ∉ D}) := by
  obtain ⟨b, P, hb, hp, hd, hind, hodd⟩ := h
  have hP := fun p => hp _ _ (src_lt p)
  set ℓ : Fin 6 → ℕ := fun p => (P (src p) (tgt p)).length with hℓ
  have h3 : ∀ p, 3 ≤ ℓ p := fun p => (hP p).2.1
  set f : Erdos530OddK4Cert.V ℓ → V := Sum.elim b fun q =>
    (P (src q.1) (tgt q.1)).getVert (q.2.val + 1) with hf
  have hpv : ∀ p i, i ≤ ℓ p → f (pv ℓ p i) = (P (src p) (tgt p)).getVert i := fun p i hi =>
    map_pv P p (by have := h3 p; simp only [hℓ] at this; omega) i hi
  have inj : ∀ p i j, i ≤ ℓ p → j ≤ ℓ p →
      (P (src p) (tgt p)).getVert i = (P (src p) (tgt p)).getVert j → i = j :=
    fun p i j hi hj e => (hP p).1.getVert_injOn hi hj e
  -- Every vertex of the subdivision lies on a path.
  have hmem : ∀ x, ∃ p, f x ∈ (P (src p) (tgt p)).support := by
    rintro (l | ⟨p, j⟩)
    · obtain ⟨q, -, rfl | rfl⟩ := exists_other l 0
      · exact ⟨q, SimpleGraph.Walk.start_mem_support _⟩
      · exact ⟨q, SimpleGraph.Walk.end_mem_support _⟩
    · exact ⟨p, SimpleGraph.Walk.getVert_mem_support _ _⟩
  -- An inner vertex of a path is not a branch vertex.
  have inner : ∀ (p : Fin 6) (j : Fin (ℓ p - 1)) (l : Fin 4),
      (P (src p) (tgt p)).getVert (j.val + 1) ≠ b l := by
    intro p j l e
    have hj := j.2
    have key : l = src p ∨ l = tgt p := by
      obtain ⟨q, hq, hl⟩ := exists_other l p
      have hs : b l ∈ (P (src q) (tgt q)).support := by
        rcases hl with rfl | rfl
        · exact SimpleGraph.Walk.start_mem_support _
        · exact SimpleGraph.Walk.end_mem_support _
      obtain ⟨m, hm, hm', -⟩ := hd _ _ _ _ (src_lt p) (src_lt q) (ends_ne p q hq) (b l)
        (e ▸ SimpleGraph.Walk.getVert_mem_support _ _) hs
      exact hb hm ▸ hm'
    rcases key with rfl | rfl
    · have := inj p (j.val + 1) 0 (by omega) (by omega) (by simpa using e)
      omega
    · have := inj p (j.val + 1) (ℓ p) (by omega) le_rfl (by simpa [hℓ] using e)
      omega
  have finj : Function.Injective f := by
    rintro (l | ⟨p, j⟩) (m | ⟨q, k⟩) e
    · exact congrArg Sum.inl (hb e)
    · exact absurd e.symm (inner q k l)
    · exact absurd e (inner p j m)
    · by_cases hpq : p = q
      · subst hpq
        have hj := j.2
        have hk := k.2
        have := inj p (j.val + 1) (k.val + 1) (by omega) (by omega) e
        rw [show j = k from Fin.ext (by omega)]
      · obtain ⟨m, hm, -⟩ := hd _ _ _ _ (src_lt p) (src_lt q) (ends_ne p q hpq)
          ((P (src p) (tgt p)).getVert (j.val + 1)) (SimpleGraph.Walk.getVert_mem_support _ _)
          (by
            rw [show (P (src p) (tgt p)).getVert (j.val + 1) =
              (P (src q) (tgt q)).getVert (k.val + 1) from e]
            exact SimpleGraph.Walk.getVert_mem_support _ _)
        exact absurd hm (inner p j m)
  refine ⟨ℓ, h3, ?_, ⟨⟨⟨fun x => ⟨f x, ?_⟩, fun x y e => finj (congrArg Subtype.val e)⟩, ?_⟩⟩⟩
  · intro t
    obtain ⟨a0, a1, a2, a3⟩ := sum_onFace ℓ
    have o1 := hodd 1 2 3 (by decide) (by decide)
    have o2 := hodd 0 2 3 (by decide) (by decide)
    have o3 := hodd 0 1 3 (by decide) (by decide)
    have o4 := hodd 0 1 2 (by decide) (by decide)
    change Odd (ℓ 3 + ℓ 5 + ℓ 4) at o1
    change Odd (ℓ 1 + ℓ 5 + ℓ 2) at o2
    change Odd (ℓ 0 + ℓ 4 + ℓ 2) at o3
    change Odd (ℓ 0 + ℓ 3 + ℓ 1) at o4
    match t with
    | 0 => rw [faceLen, a0, add_right_comm]; exact o1
    | 1 => rw [faceLen, a1, add_right_comm]; exact o2
    | 2 => rw [faceLen, a2, add_right_comm]; exact o3
    | 3 => rw [faceLen, a3, add_right_comm]; exact o4
  · obtain ⟨p, hx⟩ := hmem x
    exact (hP p).2.2 _ hx
  · intro x y
    change G.Adj (f x) (f y) ↔ (sub ℓ).Adj x y
    constructor
    · intro hxy
      obtain ⟨p, hx⟩ := hmem x
      obtain ⟨q, hy⟩ := hmem y
      obtain ⟨a, c, hac, he⟩ := hind _ _ _ _ (src_lt p) (src_lt q) _ hx _ hy hxy
      obtain ⟨r, rfl, rfl⟩ := exists_path a c hac
      obtain ⟨i, hlt, hi⟩ := (SimpleGraph.Walk.mk_mem_edges_iff_exists _).1 he
      rw [← hpv r i hlt.le, ← hpv r (i + 1) hlt, Sym2.eq_iff] at hi
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hxy.ne (congrArg f e), ?_⟩
      rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact .inl ⟨r, i, hlt, (finj h₁).symm, (finj h₂).symm⟩
      · exact .inr ⟨r, i, hlt, (finj h₁).symm, (finj h₂).symm⟩
    · have key : ∀ p i, i < ℓ p → G.Adj (f (pv ℓ p i)) (f (pv ℓ p (i + 1))) := by
        intro p i hi
        rw [hpv p i hi.le, hpv p (i + 1) hi]
        exact SimpleGraph.Walk.adj_getVert_succ _ hi
      intro hxy
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 hxy).2 with
        ⟨p, i, hi, rfl, rfl⟩ | ⟨p, i, hi, rfl, rfl⟩
      · exact key p i hi
      · exact (key p i hi).symm

/-- **An induced odd-face subdivision avoiding `D` keeps the graph without `D` from being
h-perfect.** -/
theorem HasInducedOddK4.not_hPerfect {V : Type*} {G : SimpleGraph V} {D : Finset V}
    (h : HasInducedOddK4 G D) : ¬ HPerfect (G.induce {v | v ∉ D}) := by
  obtain ⟨ℓ, h3, hodd, ⟨f⟩⟩ := h.exists_embedding
  exact not_hPerfect_of_sub_embedding ℓ (fun p => by have := h3 p; omega) hodd f

/-- **Routed hosts.** If `G` keeps an odd-face `K₄` after any `n` deletions, then the routed graph
is not h-perfect after any `n` deletions. -/
theorem not_hPerfect_routed_of_card_le {V E : Type*} {G : SimpleGraph V} (src tgt : E → V)
    (s : E → ℕ)
    (hE : ∀ u v, G.Adj u v → ∃ e, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))
    {n : ℕ} (hG : ∀ T : Finset V, T.card ≤ n → HasOddK4 G T)
    (D : Finset (V ⊕ (Σ e : E, Fin (2 * s e + 2)))) (hDn : D.card ≤ n) :
    ¬ HPerfect ((routed src tgt s).induce {v | v ∉ D}) :=
  (hasInducedOddK4_of_card_le src tgt s hE hG D hDn).not_hPerfect

/-- The routed three-by-three grid is not h-perfect after deleting any one vertex. -/
example (s : {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
      (mob 3).Adj e.1 e.2 ∧ toLex e.1 < toLex e.2} → ℕ)
    (D : Finset ((Fin 3 × Fin 3) ⊕ (Σ e, Fin (2 * s e + 2)))) (hD : D.card ≤ 1) :
    ¬ HPerfect ((routed (fun e => e.1.1) (fun e => e.1.2) s).induce {v | v ∉ D}) :=
  not_hPerfect_routed_of_card_le (G := mob 3) (fun e => e.1.1) (fun e => e.1.2) s (fun u v h => by
    rcases lt_or_gt_of_ne (show toLex u ≠ toLex v from fun e => h.ne (toLex.injective e)) with l | l
    · exact ⟨⟨(u, v), h, l⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), h.symm, l⟩, .inr ⟨rfl, rfl⟩⟩) M_three D hD

end ErdosSwarm.Erdos530MobiusGrid
