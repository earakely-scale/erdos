import ErdosSwarm.Erdos530ChainForward
import ErdosSwarm.Erdos530ChainShorten
import ErdosSwarm.Erdos530TwoCut

/-!
# Erdős #530 BOUND P9dw: h-perfection depends only on the parity of a chain's length

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/CHAIN_LEMMA.md` (converse) and
`CHAIN_LEMMA_M3B.md` (forward). `addPath H s t m`, from `Erdos530TwoCut`, is `H` plus a path with
`m` new vertices from `s` to `t`; the edge `st` may be present in `H`.

**Lean-checked here,** for `s ≠ t`:
* `hPerfect_addPath_add_two`: for `m ≥ 1`, `addPath H s t (m + 2)` is h-perfect iff
  `addPath H s t m` is.
* `hPerfect_addPath_parity`: for `m, n ≥ 1` of the same parity, `addPath H s t m` is h-perfect iff
  `addPath H s t n` is.

`addPathIso` identifies the shortened graph with the shorter path; the rest is the two directions of
the chain lemma, imported. `m = 0` is not covered: `K₄` with one edge replaced by a path with 2
interior vertices is not h-perfect. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph
variable {V : Type*}

section

variable {m : ℕ}

/-- Deleting the last two path vertices and joining their outer neighbours. -/
def addPathIso (H : SimpleGraph V) (s t : V) (hm : 1 ≤ m) :
    addPath H s t m ≃g ((addPath H s t (m + 2) ⊔
      SimpleGraph.edge (.inr ⟨m - 1, by omega⟩) (.inl t)).induce
        {w | w ≠ .inr ⟨m, by omega⟩ ∧ w ≠ .inr ⟨m + 1, by omega⟩}) where
  toFun
    | .inl v => ⟨.inl v, by simp⟩
    | .inr i => ⟨.inr ⟨i, by omega⟩, by
        have := i.2
        simp only [ne_eq, Set.mem_ofPred_eq, Sum.inr.injEq, Fin.ext_iff]; omega⟩
  invFun
    | ⟨.inl v, _⟩ => .inl v
    | ⟨.inr i, h⟩ => .inr ⟨i, by
        have := i.2
        simp only [ne_eq, Set.mem_ofPred_eq, Sum.inr.injEq, Fin.ext_iff] at h; omega⟩
  left_inv := by rintro (v | i) <;> rfl
  right_inv := by rintro ⟨v | i, h⟩ <;> rfl
  map_rel_iff' := by
    rintro (u | i) (v | j) <;>
      simp only [Equiv.coe_fn_mk, comap_adj, Function.Embedding.subtype_apply, sup_adj, edge_adj,
        addPath_inl_inl, addPath_inl_inr, addPath_inr_inl, addPath_inr_inr, ne_eq, reduceCtorEq,
        Sum.inr.injEq, Sum.inl.injEq, Fin.ext_iff, not_false_eq_true, and_true,
        false_and, and_false, or_false, false_or]
    · have := j.2
      constructor
      · rintro ((h | ⟨_, h⟩) | ⟨h, h'⟩)
        · exact .inl h
        · omega
        · exact .inr ⟨h, by omega⟩
      · rintro (h | ⟨h, h'⟩)
        · exact .inl (.inl h)
        · exact .inr ⟨h, by omega⟩
    · have := i.2
      constructor
      · rintro ((h | ⟨_, h⟩) | ⟨h, h'⟩)
        · exact .inl h
        · omega
        · exact .inr ⟨h', by omega⟩
      · rintro (h | ⟨h, h'⟩)
        · exact .inl (.inl h)
        · exact .inr ⟨by omega, h⟩
end

/-- h-perfection passes along an isomorphism. -/
lemma hPerfect_congr {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    HPerfect G ↔ HPerfect H :=
  ⟨fun h => h.of_embedding e.symm.toEmbedding, fun h => h.of_embedding e.toEmbedding⟩

/-- The path vertex before the last three. -/
def before (s : V) (m : ℕ) : V ⊕ Fin (m + 2) :=
  if h : m = 1 then .inl s else .inr ⟨m - 2, by omega⟩

/-- The last three path vertices form a chain. -/
lemma chain3_addPath {H : SimpleGraph V} {s t : V} {m : ℕ} (hm : 1 ≤ m) :
    Chain3 (addPath H s t (m + 2)) (before s m) (.inr ⟨m - 1, by omega⟩) (.inr ⟨m, by omega⟩)
      (.inr ⟨m + 1, by omega⟩) (.inl t) := by
  unfold before
  constructor
  · rintro (w | w)
    · split_ifs <;> simp <;> omega
    · have := w.2
      split_ifs <;> simp [Fin.ext_iff] <;> omega
  · rintro (w | w)
    · simp; omega
    · have := w.2
      simp [Fin.ext_iff]; omega
  · rintro (w | w)
    · simp
    · have := w.2
      simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]
  · split_ifs <;> simp [Fin.ext_iff]; omega
  · split_ifs <;> simp [Fin.ext_iff]; omega
  · simp
  · simp

/-- Lengthening a path with at least one interior vertex by 2 does not change h-perfection. -/
theorem hPerfect_addPath_add_two {H : SimpleGraph V} {s t : V} (hst : s ≠ t) {m : ℕ} (hm : 1 ≤ m) :
    HPerfect (addPath H s t (m + 2)) ↔ HPerfect (addPath H s t m) := by
  have C := chain3_addPath (H := H) (s := s) (t := t) hm
  rw [hPerfect_congr (addPathIso H s t hm)]
  refine ⟨fun h => ?_, fun h => .of_shorten C h⟩
  exact h.shorten_chain C.hb C.hc C.hac C.htb C.hta.symm (by simp [hst.symm])

/-- **Chain parity.** For `s ≠ t`, h-perfection of `H` plus a path with `m ≥ 1` interior vertices
from `s` to `t` depends only on the parity of `m`. -/
theorem hPerfect_addPath_parity {H : SimpleGraph V} {s t : V} (hst : s ≠ t) {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (h : m % 2 = n % 2) :
    HPerfect (addPath H s t m) ↔ HPerfect (addPath H s t n) := by
  have key : ∀ k m, 1 ≤ m →
      (HPerfect (addPath H s t (m + 2 * k)) ↔ HPerfect (addPath H s t m)) := by
    intro k
    induction k with
    | zero => intro m _; rfl
    | succ k ih =>
      intro m hm
      exact (hPerfect_addPath_add_two hst (m := m + 2 * k) (by omega)).trans (ih m hm)
  rcases le_total m n with hmn | hmn
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + 2 * k := ⟨(n - m) / 2, by omega⟩
    exact (key k m hm).symm
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + 2 * k := ⟨(m - n) / 2, by omega⟩
    exact key k n hn

end ErdosSwarm.Erdos530HPerfect
