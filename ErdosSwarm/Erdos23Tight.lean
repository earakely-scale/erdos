import FormalConjectures.ErdosProblems.«23»

/-!
# Erdős #23 `variants.n5_tight`: the balanced blow-up of `C₅` needs `25` edge deletions

FC `Erdos23.erdos_23.variants.n5_tight` asks for a triangle-free graph on `Fin 25` such that
every bipartite subgraph misses at least `25` of its edges.

The witness `blowup` is the balanced blow-up of `C₅`: `u ~ w` iff the classes `u % 5` and `w % 5`
differ by `±1` mod `5`. It is triangle-free, because three classes are never pairwise adjacent
in `C₅` (`cliqueFree`).

Let `H ≤ blowup` be bipartite with a `2`-colouring `col`. Every `blowup`-edge whose ends get the
same colour is missing from `H`. Write `v i a = 5a + i` for the vertex `a` of class `i`. The
triples `(i, a, b)` with `col (v i a) = col (v (i+1) b)` give such edges
`s(v i a, v (i+1) b)`, and different triples give different edges (`edge_injective`). Let
`x_i = #{a | col (v i a) = 0}`. Then the triples with a fixed `i` number
`x_i x_{i+1} + (5 - x_i)(5 - x_{i+1})` (`pairCount_eq`). A kernel `decide` over
`x ∈ {0,…,5}⁵` shows that the sum over the five classes is at least `25` (`cycle_bound`).
-/

namespace ErdosSwarm.Erdos23

open Finset SimpleGraph

/-- The balanced blow-up of `C₅` on `Fin 25`: `u ~ w` iff `u % 5` and `w % 5` are adjacent
in `C₅`. -/
def blowup : SimpleGraph (Fin 25) where
  Adj u w := (u.val % 5 + 1) % 5 = w.val % 5 ∨ (w.val % 5 + 1) % 5 = u.val % 5
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => by omega⟩

instance : DecidableRel blowup.Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- The blow-up of `C₅` is triangle-free. -/
theorem cliqueFree : blowup.CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  simp only [blowup] at hab hac hbc
  omega

/-- Vertex `a` of class `i`. -/
def v (i a : Fin 5) : Fin 25 := ⟨5 * a.val + i.val, by omega⟩

/-- The edge between vertex `a` of class `i` and vertex `b` of class `i + 1`. -/
def edge (t : Fin 5 × Fin 5 × Fin 5) : Sym2 (Fin 25) := s(v t.1 t.2.1, v (t.1 + 1) t.2.2)

theorem v_inj {i j a b : Fin 5} (h : v i a = v j b) : i = j ∧ a = b := by
  simp only [v, Fin.mk.injEq] at h
  constructor <;> ext <;> omega

theorem edge_injective : Function.Injective edge := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  simp only [edge, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := v_inj h1
    obtain ⟨-, rfl⟩ := v_inj h2
    rfl
  · obtain ⟨h1, -⟩ := v_inj h1
    obtain ⟨h2, -⟩ := v_inj h2
    subst h1
    have hj : ∀ j : Fin 5, j + 1 + 1 ≠ j := by decide
    exact absurd h2 (hj j)

theorem adj_edge (t : Fin 5 × Fin 5 × Fin 5) : blowup.Adj (v t.1 t.2.1) (v (t.1 + 1) t.2.2) := by
  obtain ⟨i, a, b⟩ := t
  simp only [blowup, v, Fin.val_add]
  omega

/-- The number of pairs `(a, b)` with `p a = q b`. -/
def pairCount (p q : Fin 5 → Fin 2) : ℕ :=
  ∑ ab : Fin 5 × Fin 5, if p ab.1 = q ab.2 then 1 else 0

/-- The number of `a` with `p a = 0`. -/
def zeroCount (p : Fin 5 → Fin 2) : ℕ := ∑ a : Fin 5, if p a = 0 then 1 else 0

/-- The monochromatic pairs between two classes of sizes `5`, with `x` and `y` vertices of
colour `0`. -/
def g (x y : ℕ) : ℕ := x * y + (5 - x) * (5 - y)

theorem pairCount_eq (p q : Fin 5 → Fin 2) :
    pairCount p q = g (zeroCount p) (zeroCount q) := by
  revert p q
  decide +kernel

theorem zeroCount_le (p : Fin 5 → Fin 2) : zeroCount p ≤ 5 := by
  revert p
  decide +kernel

/-- Around the `5`-cycle, the monochromatic pairs number at least `25`. -/
theorem cycle_bound_lt : ∀ a < 6, ∀ b < 6, ∀ c < 6, ∀ d < 6, ∀ e < 6,
    25 ≤ g a b + g b c + g c d + g d e + g e a := by
  decide +kernel

theorem cycle_bound {a b c d e : ℕ} (ha : a ≤ 5) (hb : b ≤ 5) (hc : c ≤ 5) (hd : d ≤ 5)
    (he : e ≤ 5) : 25 ≤ g a b + g b c + g c d + g d e + g e a :=
  cycle_bound_lt a (by omega) b (by omega) c (by omega) d (by omega) e (by omega)

/-- Every `2`-colouring of `Fin 25` has at least `25` monochromatic triples `(i, a, b)`. -/
theorem mono_card (col : Fin 25 → Fin 2) :
    25 ≤ #{t : Fin 5 × Fin 5 × Fin 5 | col (v t.1 t.2.1) = col (v (t.1 + 1) t.2.2)} := by
  rw [card_filter, Fintype.sum_prod_type]
  have h : ∀ i : Fin 5, (∑ ab : Fin 5 × Fin 5,
      if col (v i ab.1) = col (v (i + 1) ab.2) then 1 else 0) =
      g (zeroCount fun a => col (v i a)) (zeroCount fun a => col (v (i + 1) a)) :=
    fun i => by
      have := pairCount_eq (fun a => col (v i a)) (fun b => col (v (i + 1) b))
      unfold pairCount at this
      exact this
  simp only [h, Fin.sum_univ_five]
  exact cycle_bound (zeroCount_le _) (zeroCount_le _) (zeroCount_le _) (zeroCount_le _)
    (zeroCount_le _)

/-- FC `Erdos23.erdos_23.variants.n5_tight`, witnessed by the blow-up of `C₅`. -/
theorem n5_tight : type_of% @_root_.Erdos23.erdos_23.variants.n5_tight := by
  refine ⟨blowup, cliqueFree, fun H hle hbip => ?_⟩
  obtain ⟨C⟩ := hbip
  refine le_trans (mono_card fun x => C x) (card_le_card_of_injOn edge ?_ edge_injective.injOn)
  intro t ht
  rw [mem_coe, mem_filter] at ht
  rw [mem_coe, mem_sdiff]
  simp only [mem_edgeFinset]
  exact ⟨(mem_edgeSet blowup).2 (adj_edge t), fun hH => C.valid ((mem_edgeSet H).1 hH) ht.2⟩

end ErdosSwarm.Erdos23
