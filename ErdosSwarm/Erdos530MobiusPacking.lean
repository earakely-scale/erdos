import ErdosSwarm.Erdos530MobiusGrid
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Erdős #530: two odd closed walks of the Möbius grid share a vertex

`experiments/erdos530/upper-terminal-hperfect/EP2.md` §2 shows on paper, with a double cover of the annulus and
Brouwer's theorem, that the Möbius hosts have no two disjoint odd cycles. For the grid `mob k` itself, `k` odd, this
module proves it by counting mod 2.

**Lean-checked here**, for every odd `k`:

* `exists_mem_support_of_odd`: any two odd closed walks of `mob k` share a vertex;
* `not_hasOddK4_of_disjoint`: `mob k` has no two vertex-disjoint odd-face `K₄` subdivisions, so `ν ≤ 1` there.

**The proof.** Fix an odd closed walk `p`. For a site `s = (r, c)` let `f s` be the number, mod 2, of steps of `p`
along an edge that goes right from `(r', c)` with `r' < r`; the edge to the right of `(r', k - 1)` is its closure edge.
Let `s s'` be an edge with both ends off `p`. Then `f s + f s'` is `0` for a grid edge, and is the number of closure
steps of `p` for a closure edge. Indeed, on each step `a b` of `p` the difference of the two sides has the form
`g a + g b`, where `g` marks the sites above the row of `s'` in the column of `s'` (`g = 0` if `s s'` is vertical), and
such terms cancel around a closed walk (`tot_eq`). By `parity` a closed walk has as many closure steps, mod 2, as steps,
so `p` has an odd number of them. Hence the closure steps of a closed walk `q` that avoids `p` are the steps at which
`f` changes. Their number is even, and so is the length of `q`.

**Not proved here:** the same statement for the routed hosts, whose `ν` is still on paper (EP2 §2), and anything about
h-perfection. This module changes no bound on Sidon subsets, so the bounds known for Erdős #530 are the same as before.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

/-! ### Sums over the steps of a walk -/

section Tot

variable {V : Type*} {G : SimpleGraph V}

/-- The sum mod 2 of the weights `w a b` over the steps `a b` of a walk. -/
def tot (w : V → V → ZMod 2) {u v : V} : G.Walk u v → ZMod 2
  | .nil => 0
  | .cons (u := a) (v := b) _ p => w a b + tot w p

/-- Weights of the form `g a + g b` telescope. -/
theorem tot_eq (w : V → V → ZMod 2) (g : V → ZMod 2) {u v : V} (p : G.Walk u v)
    (h : ∀ a b, G.Adj a b → a ∈ p.support → b ∈ p.support → w a b = g a + g b) : tot w p = g u + g v := by
  induction p with
  | nil => exact (CharTwo.add_self_eq_zero _).symm
  | @cons a b c e p ih =>
    rw [tot, ih fun x y hxy hx hy => h x y hxy (by simp [hx]) (by simp [hy]), h a b e (by simp) (by simp)]
    rw [add_assoc, ← add_assoc (g b), CharTwo.add_self_eq_zero, zero_add]

theorem tot_comb (w w' w'' : V → V → ZMod 2) (x : ZMod 2) {u v : V} (p : G.Walk u v) :
    tot (fun a b => w a b + w' a b + x * w'' a b) p = tot w p + tot w' p + x * tot w'' p := by
  induction p with
  | nil => simp [tot]
  | cons e p ih => rw [tot, tot, tot, tot, ih]; ring

theorem tot_one {u v : V} (p : G.Walk u v) : tot (fun _ _ => 1) p = (p.length : ZMod 2) := by
  induction p with
  | nil => simp [tot]
  | cons e p ih => rw [tot, ih, SimpleGraph.Walk.length_cons]; push_cast; ring

end Tot

variable {k : ℕ}

open Classical in
/-- `1` on closure edges, `0` on grid edges. -/
noncomputable def closW (a b : Fin k × Fin k) : ZMod 2 := if clos k a b ∨ clos k b a then 1 else 0

theorem closW_comm (a b : Fin k × Fin k) : closW a b = closW b a := by
  classical exact if_congr or_comm rfl rfl

/-- `b` is the right neighbour of `a`, and `a` lies in the column of `s`, above `s`. -/
def rightAbove (s a b : Fin k × Fin k) : Prop :=
  a.2.val = s.2.val ∧ a.1.val < s.1.val ∧ ((a.1.val = b.1.val ∧ a.2.val + 1 = b.2.val) ∨ clos k a b)

open Classical in
/-- `1` if the edge `a b` goes right from a site above `s` in the column of `s`. -/
noncomputable def crossW (s a b : Fin k × Fin k) : ZMod 2 := if rightAbove s a b ∨ rightAbove s b a then 1 else 0

/-- A closed walk of `mob k` has as many closure steps as steps, mod 2. -/
theorem tot_closW (hk : Odd k) {u : Fin k × Fin k} (p : (mob k).Walk u u) : tot closW p = (p.length : ZMod 2) := by
  have h := tot_eq (fun a b => closW a b + 0 + 1 * 1)
    (fun a => if (a.1.val + a.2.val) % 2 = 0 then 1 else 0) p fun a b hab _ _ => by
      classical
      rw [show closW a b = _ from if_congr (parity hk hab) rfl rfl]
      split_ifs <;> first | decide | (exfalso; omega)
  rw [tot_comb closW (fun _ _ => 0) (fun _ _ => 1), tot_one, CharTwo.add_self_eq_zero] at h
  have h0 : tot (fun _ _ => 0) p = 0 := by
    rw [tot_eq _ (fun _ => 0) p fun _ _ _ _ _ => by simp, add_zero]
  rw [h0, add_zero, one_mul] at h
  exact CharTwo.add_eq_zero.1 h

theorem crossW_comm (s a b : Fin k × Fin k) : crossW s a b = crossW s b a := by
  classical exact if_congr or_comm rfl rfl

/-- The weights on an edge that goes down from `a` to `b`. -/
theorem weights_down {a b : Fin k × Fin k} (h : a.2 = b.2 ∧ a.1.val + 1 = b.1.val) :
    closW a b = 0 ∧ ∀ s, crossW s a b = 0 := by
  have := b.1.isLt
  rw [Fin.ext_iff] at h
  refine ⟨if_neg ?_, fun s => if_neg ?_⟩ <;> simp only [rightAbove, clos] <;> omega

/-- The weights on an edge that goes right from `a` to `b`, inside the grid or across the closure. -/
theorem weights_right (hk : Odd k) {a b : Fin k × Fin k} (hab : a ≠ b)
    (h : (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ clos k a b) :
    closW a b = (if a.2.val + 1 = k then 1 else 0) ∧
      ∀ s, crossW s a b = if a.2.val = s.2.val ∧ a.1.val < s.1.val then 1 else 0 := by
  classical
  obtain ⟨m, rfl⟩ := hk
  have := b.2.isLt
  rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at hab
  rw [Fin.ext_iff] at h
  refine ⟨if_congr ?_ rfl rfl, fun s => if_congr ?_ rfl rfl⟩ <;> simp only [rightAbove, clos] at * <;> omega

/-- The local identity: for an edge `s s'`, on every edge `a b` that misses `s` and `s'`. -/
theorem exists_potential (hk : Odd k) {s s' : Fin k × Fin k} (hs : (mob k).Adj s s') :
    ∃ g : Fin k × Fin k → ZMod 2, ∀ a b, (mob k).Adj a b → a ≠ s → a ≠ s' → b ≠ s → b ≠ s' →
      crossW s a b + crossW s' a b + closW s s' * closW a b = g a + g b := by
  wlog h : (s.1 = s'.1 ∧ s.2.val + 1 = s'.2.val) ∨ (s.2 = s'.2 ∧ s.1.val + 1 = s'.1.val) ∨ clos k s s' generalizing s s'
  · obtain ⟨g, hg⟩ := this hs.symm (((SimpleGraph.fromRel_adj _ _ _).1 hs).2.resolve_left h)
    refine ⟨g, fun a b hab h1 h2 h3 h4 => ?_⟩
    rw [← hg a b hab h2 h1 h4 h3, add_comm (crossW s a b), closW_comm s]
  refine ⟨fun x => if s.2.val ≠ s'.2.val ∧ x.2.val = s'.2.val ∧ x.1.val < s'.1.val then 1 else 0, ?_⟩
  intro a b hab h1 h2 h3 h4
  wlog e : (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val) ∨ clos k a b generalizing a b
  · rw [crossW_comm s, crossW_comm s', closW_comm a, add_comm (ite _ _ _)]
    exact this b a hab.symm h3 h4 h1 h2 (((SimpleGraph.fromRel_adj _ _ _).1 hab).2.resolve_left e)
  have hsc : closW s s' = if s.2.val + 1 = k ∧ s.2.val ≠ s'.2.val then 1 else 0 := by
    rcases or_left_comm.1 h with h | h
    · rw [(weights_down h).1, if_neg (by simp [h.1])]
    · rw [(weights_right hk hs.ne h).1]
      refine if_congr ⟨fun h' => ⟨h', ?_⟩, And.left⟩ rfl rfl
      have := hs.ne
      rw [ne_eq, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff] at this
      simp only [clos, Fin.ext_iff] at h
      omega
  have := s.1.isLt
  have := s'.1.isLt
  have := s'.2.isLt
  have := a.1.isLt
  have := b.1.isLt
  have := b.2.isLt
  rw [hsc]
  beta_reduce
  simp only [ne_eq, Prod.ext_iff, Fin.ext_iff, clos] at h h1 h2 h3 h4
  rcases or_left_comm.1 e with e | e
  · rw [(weights_down e).1, (weights_down e).2, (weights_down e).2]
    rw [Fin.ext_iff] at e
    simp only [mul_zero, add_zero]
    split_ifs <;> first | decide | (exfalso; omega)
  · rw [(weights_right hk hab.ne e).1, (weights_right hk hab.ne e).2, (weights_right hk hab.ne e).2]
    simp only [Fin.ext_iff, clos] at e
    obtain ⟨m, rfl⟩ := hk
    split_ifs <;> first | decide | (exfalso; omega)

/-- **Two odd closed walks of `mob k` share a vertex.** -/
theorem exists_mem_support_of_odd {k : ℕ} (hk : Odd k) {u v : Fin k × Fin k}
    (p : (mob k).Walk u u) (q : (mob k).Walk v v) (hp : Odd p.length) (hq : Odd q.length) :
    ∃ w, w ∈ p.support ∧ w ∈ q.support := by
  by_contra! hd
  have hp1 : tot closW p = 1 := by rw [tot_closW hk, ZMod.natCast_eq_one_iff_odd.2 hp]
  have hq1 : tot closW q = 1 := by rw [tot_closW hk, ZMod.natCast_eq_one_iff_odd.2 hq]
  have h := tot_eq closW (fun s => tot (crossW s) p) q fun s s' hs h1 h2 => by
    obtain ⟨g, hg⟩ := exists_potential hk hs
    have h := tot_eq _ g p fun a b hab ha hb => hg a b hab (fun e => hd a ha (e ▸ h1)) (fun e => hd a ha (e ▸ h2))
      (fun e => hd b hb (e ▸ h1)) (fun e => hd b hb (e ▸ h2))
    rw [tot_comb, hp1, mul_one, CharTwo.add_self_eq_zero] at h
    exact (CharTwo.add_eq_zero.1 h).symm
  rw [hq1, CharTwo.add_self_eq_zero] at h
  exact one_ne_zero h

/-- An odd-face `K₄` subdivision contains an odd closed walk: the face `b 0, b 1, b 2`. -/
theorem HasOddK4.exists_odd_closed {V : Type*} {G : SimpleGraph V} {T : Finset V}
    (h : HasOddK4 G T) : ∃ (u : V) (p : G.Walk u u), Odd p.length ∧ ∀ v ∈ p.support, v ∉ T := by
  obtain ⟨b, P, -, h1, -, h3⟩ := h
  refine ⟨b 0, (P 0 1).append ((P 1 2).append (P 0 2).reverse), ?_, ?_⟩
  · have := h3 0 1 2 (by decide) (by decide)
    simpa [add_assoc] using this
  · intro v hv
    simp only [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hv
    rcases hv with hv | hv | hv
    · exact (h1 0 1 (by decide)).2 v hv
    · exact (h1 1 2 (by decide)).2 v hv
    · exact (h1 0 2 (by decide)).2 v hv

/-- **No two vertex-disjoint odd-face `K₄` subdivisions** in `mob k`: every vertex is avoided by one of the two. -/
theorem not_hasOddK4_of_disjoint {k : ℕ} (hk : Odd k) {T T' : Finset (Fin k × Fin k)}
    (hT : ∀ v, v ∈ T ∨ v ∈ T') (h : HasOddK4 (mob k) T) : ¬ HasOddK4 (mob k) T' := by
  intro h'
  obtain ⟨u, p, hp, hpT⟩ := h.exists_odd_closed
  obtain ⟨v, q, hq, hqT⟩ := h'.exists_odd_closed
  obtain ⟨w, hw, hw'⟩ := exists_mem_support_of_odd hk p q hp hq
  exact (hT w).elim (hpT w hw) (hqT w hw')

end ErdosSwarm.Erdos530MobiusGrid
