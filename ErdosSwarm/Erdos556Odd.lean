import Mathlib
import FormalConjectures.ErdosProblems.«556»
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

/-!
# Erdős #556: the odd-cycle lower bound `4n - 3 ≤ R(Cₙ; 3)`

Formal Conjectures' solved variant `Erdos556.erdos_556.variants.odd_lower_bound`: for odd
`n ≥ 3`, every `N ≤ 4n - 4` has a `3`-colouring of the edges of `K_N` with no monochromatic
`Cₙ`, so `4n - 3 ≤ multicolourRamsey (cycleGraph n) 3`.

The classical construction: cut the vertices into four blocks of at most `n - 1` consecutive
vertices; colour `0` inside blocks (components too small for `Cₙ`), colour `2` between blocks
`0, 1` and between blocks `2, 3`, colour `1` between `{0, 1}` and `{2, 3}`. Colours `1` and `2`
are bipartite, and an odd cycle has chromatic number `3` (Mathlib's
`chromaticNumber_cycleGraph_of_odd`).

`multicolourRamsey` is an `sInf` in `ℕ`, so the bound also needs the defining set to be
nonempty: `exists_mem_ramsey` gets a finite `N` from Formal Conjectures' two-colour Ramsey bound
`hasRamseyProperty_choose`, applied twice (colour `0` against the rest, then `1` against `2`),
since an `n`-clique contains `Cₙ`.

Status: Lean-checked, unconditional; a solved variant (the lower bound is classical, see
Formal Conjectures' `556.lean`), not the open upper bound `erdos_556`. For odd `n` the bound is
sharp wherever the conjectured upper bound `R(Cₙ; 3) ≤ 4n - 3` holds, which Kohayakawa,
Simonovits and Skokan proved for all large odd `n` (FC's `erdos_556.variants.kss_large_odd`);
that is not Lean-checked here.
-/

namespace ErdosSwarm.Erdos556

open SimpleGraph Finset Combinatorics.Diagonal

/-- An `n`-clique in `G` contains a copy of `Cₙ`. -/
theorem cycleGraph_le_of_clique {V : Type*} {G : SimpleGraph V} {n : ℕ} {S : Finset V}
    (hS : S.card = n) (hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y) : cycleGraph n ⊑ G := by
  classical
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq (by simp [hS] : Fintype.card S = n)).symm
  refine ⟨⟨⟨fun x => (e x : V), ?_⟩, ?_⟩⟩
  · intro x y hxy
    refine hcl _ (e x).2 _ (e y).2 fun h => ?_
    have : x = y := e.injective (Subtype.ext h)
    subst this
    exact (cycleGraph n).loopless.irrefl x hxy
  · intro x y h
    exact e.injective (Subtype.ext h)

theorem exists_pair_adj_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V} :
    (∃ a ∈ ({x, y} : Finset V), ∃ b ∈ ({x, y} : Finset V), G.Adj a b) ↔ G.Adj x y := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd h (G.loopless.irrefl _)
    · exact h
    · exact h.symm
    · exact absurd h (G.loopless.irrefl _)
  · intro h
    exact ⟨x, by simp, y, by simp, h⟩

/-- A monochromatic-pair Ramsey set gives a clique. -/
theorem clique_of_pairs {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {b : Finset V → Bool} (hb : ∀ x y, x ≠ y → b {x, y} = false → G.Adj x y)
    (hS : ∀ e ⊆ S, e.card = 2 → b e = false) : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  refine hb x y hxy (hS _ ?_ (card_pair hxy))
  intro z hz
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> assumption

/-- The `3`-colour Ramsey number of `Cₙ` is finite: some `N` is in the defining set. -/
theorem exists_mem_ramsey (n : ℕ) : ∃ N, ∀ c : Fin 3 → SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin N)).IsEdgeColouring c → ∃ i, cycleGraph n ⊑ c i := by
  classical
  refine ⟨Nat.choose (n + Nat.choose (n + n) n) n, fun c hc => ?_⟩
  set b : Fin 3 → Finset (Fin _) → Bool :=
    fun i e => !decide (∃ x ∈ e, ∃ y ∈ e, (c i).Adj x y) with hbdef
  have hb : ∀ i x y, b i {x, y} = false ↔ (c i).Adj x y := by
    intro i x y
    simp only [hbdef, Bool.not_eq_false', decide_eq_true_eq]
    exact exists_pair_adj_iff
  rcases hasRamseyProperty_choose n (Nat.choose (n + n) n) (b 0) univ (by simp) with
    ⟨S, -, hSc, hS⟩ | ⟨T, -, hTc, hT⟩
  · exact ⟨0, cycleGraph_le_of_clique hSc
      (clique_of_pairs (fun x y _ h => (hb 0 x y).mp h) hS)⟩
  rcases hasRamseyProperty_choose n n (b 1) T hTc.ge with
    ⟨S, -, hSc, hS⟩ | ⟨S, hST, hSc, hS⟩
  · exact ⟨1, cycleGraph_le_of_clique hSc
      (clique_of_pairs (fun x y _ h => (hb 1 x y).mp h) hS)⟩
  refine ⟨2, cycleGraph_le_of_clique hSc fun x hx y hy hxy => ?_⟩
  have hsub : ({x, y} : Finset (Fin _)) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h0 : ¬ (c 0).Adj x y := by
    rw [← hb 0]
    simp [hT _ (hsub.trans hST) (card_pair hxy)]
  have h1 : ¬ (c 1).Adj x y := by
    rw [← hb 1]
    simp [hS _ hsub (card_pair hxy)]
  have htop : (⊤ : SimpleGraph (Fin _)).Adj x y := hxy
  rw [hc.1, iSup_adj] at htop
  obtain ⟨i, hi⟩ := htop
  fin_cases i
  · exact absurd hi h0
  · exact absurd hi h1
  · exact hi

/-- An odd cycle has no copy in a graph with a `Bool`-colouring. -/
theorem not_cycle_of_coloring {V : Type*} {G : SimpleGraph V} (C : G.Coloring Bool) {n : ℕ}
    (hn : 2 ≤ n) (hodd : Odd n) : ¬ cycleGraph n ⊑ G := by
  rintro ⟨f⟩
  have hc : (cycleGraph n).Colorable 2 := by
    simpa using SimpleGraph.Coloring.colorable (G := cycleGraph n) (C.comp f.toHom)
  have := hc.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd n hn hodd] at this
  norm_num at this

section Construction

variable (m N : ℕ)

/-- The block of a vertex: blocks of `m` consecutive vertices. -/
def blk (v : Fin N) : ℕ := v.val / m

/-- The colour of a pair: `0` inside a block, `2` between blocks `0,1` or between `2,3`, and
`1` between `{0,1}` and `{2,3}`. -/
def col (u v : Fin N) : Fin 3 :=
  if blk m N u = blk m N v then 0 else if blk m N u / 2 = blk m N v / 2 then 2 else 1

theorem col_comm (u v : Fin N) : col m N u v = col m N v u := by
  unfold col
  by_cases h : blk m N u = blk m N v
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : blk m N u / 2 = blk m N v / 2
    · rw [if_pos h', if_pos h'.symm]
    · rw [if_neg h', if_neg (Ne.symm h')]

/-- The colour classes. -/
def cls (i : Fin 3) : SimpleGraph (Fin N) := SimpleGraph.fromRel fun u v => col m N u v = i

theorem cls_adj {i : Fin 3} {u v : Fin N} : (cls m N i).Adj u v ↔ u ≠ v ∧ col m N u v = i := by
  simp only [cls, fromRel_adj]
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact ⟨h, h'⟩
    · exact ⟨h, by rw [col_comm]; exact h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨h, Or.inl h'⟩

theorem isEdgeColouring_cls : (⊤ : SimpleGraph (Fin N)).IsEdgeColouring (cls m N) := by
  refine ⟨?_, fun i j hij => ?_⟩
  · ext u v
    simp only [top_adj, iSup_adj, cls_adj]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  · rw [disjoint_iff_inf_le]
    intro u v h
    rw [inf_adj, cls_adj, cls_adj] at h
    exact hij (h.1.2.symm.trans h.2.2)

variable {m N}

theorem blk_lt (hN : N ≤ 4 * m) (v : Fin N) : blk m N v < 4 := by
  unfold blk
  have := v.isLt
  have hm : 0 < m := by omega
  rw [Nat.div_lt_iff_lt_mul hm]
  omega

theorem card_block_le (hm : 0 < m) (b : ℕ) :
    (univ.filter fun v : Fin N => blk m N v = b).card ≤ m := by
  · calc (univ.filter fun v : Fin N => blk m N v = b).card
        ≤ (Finset.Ico (b * m) (b * m + m)).card := by
          refine card_le_card_of_injOn (fun v => v.val) (fun v hv => ?_) ?_
          · have hv : v.val / m = b := (mem_filter.mp (mem_coe.mp hv)).2
            simp only [coe_Ico, Set.mem_Ico]
            constructor
            · rw [← hv]; exact Nat.div_mul_le_self _ _
            · have := Nat.lt_div_mul_add (a := v.val) hm
              rw [hv] at this
              omega
          · intro x _ y _ h
            exact Fin.ext h
      _ = m := by simp

/-- Colour `1` joins the two halves `{0,1}` and `{2,3}` of the blocks. -/
def colouring1 (hN : N ≤ 4 * m) : (cls m N 1).Coloring Bool :=
  Coloring.mk (fun v => decide (blk m N v / 2 = 0)) fun {u v} h => by
    rw [cls_adj] at h
    obtain ⟨-, h⟩ := h
    unfold col at h
    have hu := blk_lt hN u
    have hv := blk_lt hN v
    split_ifs at h with h1 h2
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · simp only [ne_eq, decide_eq_decide]
      omega

/-- Colour `2` joins blocks `0, 1` and blocks `2, 3`, whose parities differ. -/
def colouring2 (hN : N ≤ 4 * m) : (cls m N 2).Coloring Bool :=
  Coloring.mk (fun v => decide (blk m N v % 2 = 0)) fun {u v} h => by
    rw [cls_adj] at h
    obtain ⟨-, h⟩ := h
    unfold col at h
    have hu := blk_lt hN u
    have hv := blk_lt hN v
    split_ifs at h with h1 h2
    · exact absurd h (by decide)
    · simp only [ne_eq, decide_eq_decide]
      omega
    · exact absurd h (by decide)

theorem blk_eq_of_reachable {u v : Fin N} (h : (cls m N 0).Reachable u v) :
    blk m N u = blk m N v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih =>
    rw [cls_adj] at hadj
    obtain ⟨-, hc⟩ := hadj
    unfold col at hc
    split_ifs at hc with h1 h2
    · exact h1.trans ih
    · exact absurd hc (by decide)
    · exact absurd hc (by decide)

/-- Colour `0` lives inside blocks of `m < n` vertices, so it has no `Cₙ`. -/
theorem not_cycle_cls0 (hm : 0 < m) {n : ℕ} (hn : m < n) : ¬ cycleGraph n ⊑ cls m N 0 := by
  classical
  rintro ⟨f⟩
  have hn0 : 0 < n := by omega
  have hall : ∀ x : Fin n, blk m N (f x) = blk m N (f ⟨0, hn0⟩) := fun x =>
    (blk_eq_of_reachable ((cycleGraph_preconnected ⟨0, hn0⟩ x).map f.toHom)).symm
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin n)))
    (t := univ.filter fun v : Fin N => blk m N v = blk m N (f ⟨0, hn0⟩)) f
    (fun x _ => by simp [hall x]) (fun x _ y _ h => f.injective h)
  have := card_block_le (N := N) hm (blk m N (f ⟨0, hn0⟩))
  simp only [card_univ, Fintype.card_fin] at hcard
  omega

/-- For odd `n ≥ 3` and `N ≤ 4(n - 1)`, the block colouring of `K_N` has no monochromatic
`Cₙ`. -/
theorem not_cycle_cls {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (hN : N ≤ 4 * (n - 1)) (i : Fin 3) :
    ¬ cycleGraph n ⊑ cls (n - 1) N i := by
  fin_cases i
  · exact not_cycle_cls0 (by omega) (by omega)
  · exact not_cycle_of_coloring (colouring1 hN) (by omega) hodd
  · exact not_cycle_of_coloring (colouring2 hN) (by omega) hodd

end Construction

/-- **Erdős #556, odd lower bound**: for odd `n ≥ 3`, `4n - 3 ≤ R(Cₙ; 3)`. -/
theorem odd_lower_bound : type_of% @Erdos556.erdos_556.variants.odd_lower_bound := by
  intro n hn hodd
  obtain ⟨N0, hN0⟩ := exists_mem_ramsey n
  unfold multicolourRamsey
  refine le_csInf ?_ fun N hN => ?_
  · exact ⟨N0, hN0⟩
  · by_contra hlt
    obtain ⟨i, hi⟩ := hN (cls (n - 1) N) (isEdgeColouring_cls (n - 1) N)
    exact not_cycle_cls hn hodd (by omega) i hi

end ErdosSwarm.Erdos556
