import Mathlib
import FormalConjectures.ErdosProblems.«554»
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal
import ErdosSwarm.Erdos556Odd

/-!
# Erdős #554: the lower bound `n·2ᵏ + 1 ≤ R_k(C_{2n+1})`

Formal Conjectures' solved variant `Erdos554.erdos_554.variants.lower_bound` (Bondy–Erdős,
Erdős–Graham): for `n, k ≥ 1`, every `m ≤ n·2ᵏ` has a `k`-colouring of the edges of `K_m` with no
monochromatic `C_{2n+1}`, so `n·2ᵏ + 1 ≤ multicolourGraphRamsey k (cycleGraph (2n+1))`.

The construction: cut the vertices into `2ᵏ⁻¹` blocks of `2n` consecutive vertices, with block
index `q v = v / 2n < 2ᵏ⁻¹`. An edge `uv` gets colour `lev u v`, the least `j` with
`q u / 2ʲ = q v / 2ʲ`. Colour `0` stays inside blocks of `2n` vertices, too few for `C_{2n+1}`.
For colour `j + 1`, `q u / 2ʲ` and `q v / 2ʲ` differ but agree after halving, so they differ in
parity, which `2`-colours that colour class; an odd cycle is not `2`-colourable.

`multicolourGraphRamsey` is an `sInf` in `ℕ`, so the bound also needs the defining set to be
nonempty. `exists_clique_ramsey` proves the multicolour clique Ramsey theorem by induction on
the number of colours from Formal Conjectures' two-colour bound `hasRamseyProperty_choose`
(colour `0` against the rest), and a `(2n+1)`-clique contains `C_{2n+1}`.

Status: Lean-checked, unconditional; a solved variant, not the open `erdos_554`.
-/

namespace ErdosSwarm.Erdos554

open SimpleGraph Finset Combinatorics.Diagonal

/-- The multicolour Ramsey theorem for cliques, on a vertex set `V` whose pairs are covered by
the `k + 1` graphs `G i`. -/
theorem exists_clique_ramsey (k t : ℕ) : ∃ N, ∀ {m : ℕ} (G : Fin (k + 1) → SimpleGraph (Fin m))
    (V : Finset (Fin m)), N ≤ V.card → (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ i, (G i).Adj x y) →
    ∃ i, ∃ S ⊆ V, S.card = t ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G i).Adj x y := by
  classical
  induction k with
  | zero =>
    refine ⟨t, fun G V hV hcov => ?_⟩
    obtain ⟨S, hSV, hSc⟩ := exists_subset_card_eq hV
    refine ⟨0, S, hSV, hSc, fun x hx y hy hxy => ?_⟩
    obtain ⟨i, hi⟩ := hcov x (hSV hx) y (hSV hy) hxy
    rwa [Subsingleton.elim (α := Fin 1) i 0] at hi
  | succ k ih =>
    obtain ⟨Nk, hNk⟩ := ih
    refine ⟨Nat.choose (t + Nk) t, fun {m} G V hV hcov => ?_⟩
    set b : Finset (Fin m) → Bool :=
      fun e => !decide (∃ x ∈ e, ∃ y ∈ e, (G 0).Adj x y) with hbdef
    have hb : ∀ x y, b {x, y} = false ↔ (G 0).Adj x y := by
      intro x y
      simp only [hbdef, Bool.not_eq_false', decide_eq_true_eq]
      exact Erdos556.exists_pair_adj_iff
    rcases hasRamseyProperty_choose t Nk b V hV with ⟨S, hSV, hSc, hS⟩ | ⟨T, hTV, hTc, hT⟩
    · exact ⟨0, S, hSV, hSc, Erdos556.clique_of_pairs (fun x y _ h => (hb x y).mp h) hS⟩
    · have hT0 : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ (G 0).Adj x y := by
        intro x hx y hy hxy h
        have hsub : ({x, y} : Finset (Fin m)) ⊆ T := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have := hT _ hsub (card_pair hxy)
        rw [(hb x y).mpr h] at this
        exact Bool.false_ne_true this
      obtain ⟨i, S, hST, hSc, hS⟩ := hNk (fun i => G i.succ) T hTc.ge (by
        intro x hx y hy hxy
        obtain ⟨i, hi⟩ := hcov x (hTV hx) y (hTV hy) hxy
        cases i using Fin.cases with
        | zero => exact absurd hi (hT0 x hx y hy hxy)
        | succ j => exact ⟨j, hi⟩)
      exact ⟨i.succ, S, hST.trans hTV, hSc, hS⟩

/-- The `(k + 1)`-colour Ramsey number of `Cₜ` is finite: some `N` is in the defining set. -/
theorem exists_mem_ramsey (k t : ℕ) : ∃ N, ∀ C : TopEdgeLabeling (Fin N) (Fin (k + 1)),
    ∃ i, cycleGraph t ⊑ C.labelGraph i := by
  classical
  obtain ⟨N, hN⟩ := exists_clique_ramsey k t
  refine ⟨N, fun C => ?_⟩
  obtain ⟨i, S, -, hSc, hS⟩ := hN (fun i => C.labelGraph i) univ (by simp) (by
    intro x _ y _ hxy
    exact ⟨_, (EdgeLabeling.labelGraph_adj x y).mpr ⟨hxy, rfl⟩⟩)
  exact ⟨i, Erdos556.cycleGraph_le_of_clique hSc hS⟩

section Construction

variable (n k m : ℕ)

/-- The block of a vertex: blocks of `2n` consecutive vertices. -/
def q (v : Fin m) : ℕ := v.val / (2 * n)

theorem lev_exists (u v : Fin m) : ∃ j, q n m u / 2 ^ j = q n m v / 2 ^ j := by
  refine ⟨q n m u + q n m v, ?_⟩
  have hu := Nat.lt_two_pow_self (n := q n m u)
  have hv := Nat.lt_two_pow_self (n := q n m v)
  have h1 : 2 ^ q n m u ≤ 2 ^ (q n m u + q n m v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ q n m v ≤ 2 ^ (q n m u + q n m v) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

open Classical in
/-- The level of a pair: the least `j` with `q u / 2ʲ = q v / 2ʲ`. -/
noncomputable def lev (u v : Fin m) : ℕ := Nat.find (lev_exists n m u v)

theorem lev_spec (u v : Fin m) : q n m u / 2 ^ lev n m u v = q n m v / 2 ^ lev n m u v := by
  classical
  unfold lev
  convert Nat.find_spec (lev_exists n m u v)

theorem lev_min (u v : Fin m) {j : ℕ} (hj : j < lev n m u v) :
    q n m u / 2 ^ j ≠ q n m v / 2 ^ j := by
  classical
  unfold lev at hj
  convert Nat.find_min (lev_exists n m u v) hj

theorem lev_le_of (u v : Fin m) {j : ℕ} (hj : q n m u / 2 ^ j = q n m v / 2 ^ j) :
    lev n m u v ≤ j := by
  by_contra h
  exact lev_min n m u v (not_le.mp h) hj

theorem lev_comm (u v : Fin m) : lev n m u v = lev n m v u :=
  le_antisymm (lev_le_of n m u v (lev_spec n m v u).symm)
    (lev_le_of n m v u (lev_spec n m u v).symm)

/-- The colour of a pair, capped at `k`. -/
noncomputable def colour (u v : Fin m) : Fin (k + 1) :=
  ⟨min (lev n m u v) k, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The edge colouring of `K_m`. -/
noncomputable def lab : TopEdgeLabeling (Fin m) (Fin (k + 1)) :=
  EdgeLabeling.mk (fun u v _ => colour n k m u v) fun u v _ => by
    simp only [colour, lev_comm n m v u]

theorem lab_adj {i : Fin (k + 1)} {u v : Fin m} :
    ((lab n k m).labelGraph i).Adj u v ↔ u ≠ v ∧ colour n k m u v = i := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨h, hc⟩
  · rintro ⟨h, hc⟩
    exact ⟨h, hc⟩

variable {n k m}

theorem q_lt (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) (v : Fin m) : q n m v < 2 ^ k := by
  unfold q
  have := v.isLt
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rw [pow_succ] at hm
  nlinarith

theorem lev_le (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) (u v : Fin m) : lev n m u v ≤ k :=
  lev_le_of n m u v (by
    rw [Nat.div_eq_of_lt (q_lt hn hm u), Nat.div_eq_of_lt (q_lt hn hm v)])

theorem colour_val (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) (u v : Fin m) :
    (colour n k m u v).val = lev n m u v :=
  min_eq_left (lev_le hn hm u v)

theorem q_eq_of_reachable (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) {u v : Fin m}
    (h : ((lab n k m).labelGraph 0).Reachable u v) : q n m u = q n m v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hadj _ ih =>
    rw [lab_adj] at hadj
    obtain ⟨-, hc⟩ := hadj
    have h0 : lev n m a b = 0 := by
      rw [← colour_val hn hm, hc]
      rfl
    have := lev_spec n m a b
    rw [h0, pow_zero, Nat.div_one, Nat.div_one] at this
    exact this.trans ih

theorem card_block_le (hn : 0 < n) (b : ℕ) :
    (univ.filter fun v : Fin m => q n m v = b).card ≤ 2 * n :=
  Erdos556.card_block_le (m := 2 * n) (N := m) (by omega) b

/-- Colour `0` lives inside blocks of `2n` vertices, so it has no `C_{2n+1}`. -/
theorem not_cycle_lab0 (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) :
    ¬ cycleGraph (2 * n + 1) ⊑ (lab n k m).labelGraph 0 := by
  classical
  rintro ⟨f⟩
  have hall : ∀ x : Fin (2 * n + 1), q n m (f x) = q n m (f 0) := fun x =>
    (q_eq_of_reachable hn hm ((cycleGraph_preconnected 0 x).map f.toHom)).symm
  have hcard := card_le_card_of_injOn (s := (univ : Finset (Fin (2 * n + 1))))
    (t := univ.filter fun v : Fin m => q n m v = q n m (f 0)) f
    (fun x _ => by simp [hall x]) (fun x _ y _ h => f.injective h)
  have := card_block_le (m := m) hn (q n m (f 0))
  simp only [card_univ, Fintype.card_fin] at hcard
  omega

/-- Colour `j + 1` joins blocks whose indices, divided by `2ʲ`, differ in parity. -/
noncomputable def colouringSucc (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) (j : ℕ)
    (i : Fin (k + 1)) (hi : i.val = j + 1) : ((lab n k m).labelGraph i).Coloring Bool :=
  Coloring.mk (fun v => decide (q n m v / 2 ^ j % 2 = 0)) fun {u v} h => by
    rw [lab_adj] at h
    obtain ⟨-, hc⟩ := h
    have hl : lev n m u v = j + 1 := by rw [← colour_val hn hm, hc, hi]
    have hne := lev_min n m u v (j := j) (by omega)
    have heq := lev_spec n m u v
    rw [hl, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at heq
    simp only [ne_eq, decide_eq_decide]
    omega

/-- For `n ≥ 1` and `m ≤ n·2^(k+1)`, no colour class of `lab` contains `C_{2n+1}`. -/
theorem not_cycle_lab (hn : 0 < n) (hm : m ≤ n * 2 ^ (k + 1)) (i : Fin (k + 1)) :
    ¬ cycleGraph (2 * n + 1) ⊑ (lab n k m).labelGraph i := by
  rcases h : i.val with _ | j
  · have : i = 0 := Fin.ext h
    subst this
    exact not_cycle_lab0 hn hm
  · exact Erdos556.not_cycle_of_coloring (colouringSucc hn hm j i h) (by omega)
      ⟨n, by ring⟩

end Construction

/-- **Erdős #554, lower bound** (Bondy–Erdős, Erdős–Graham): `n·2ᵏ + 1 ≤ R_k(C_{2n+1})` for
`n, k ≥ 1`. -/
theorem lower_bound : type_of% @Erdos554.erdos_554.variants.lower_bound := by
  intro n hn k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N0, hN0⟩ := exists_mem_ramsey k (2 * n + 1)
  unfold multicolourGraphRamsey
  refine le_csInf ⟨N0, hN0⟩ fun m hm => ?_
  by_contra hlt
  obtain ⟨i, hi⟩ := hm (lab n k m)
  exact not_cycle_lab (by omega) (by omega) i hi

end ErdosSwarm.Erdos554
