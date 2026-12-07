import ErdosSwarm.Erdos944LargeK
import ErdosSwarm.Erdos944Glue
import ErdosSwarm.Erdos944Cube

/-!
# Erdős #944, large `k` for every `r` (Martinsson–Steiner variant)

The Formal Conjectures variant `Erdos944.erdos_944.variants.large_k_for_any_r` (credited to Anders
Martinsson and Raphael Steiner) asks, for each `r ≥ 1`, for graphs `G` with `G.IsErdos944 k r` for
all sufficiently large `k`. We follow the paper of task t-57b9c4d87d
(`experiments/erdos944/large-k/large-k.tex`, Theorem "binary"):

* `Hyp944` and `isErdos944_of_hyp944` (Erdos944LargeK.lean) turn `|V| = q m + 1`, independence
  `≤ q` after deleting any `r` edges, and `m`-colourable punctures into `IsErdos944 (m + 1) r`;
* `hyp944_glue` (Erdos944Glue.lean) glues two such graphs at one vertex, adding their `m`; here
  `wedge` builds the glued graph on `V₁ ⊕ {v // v ≠ j₂}` and `hyp944_wedge` applies it;
* the cyclic binary cubes (Erdos944Cube.lean) give `Hyp944` with `q = 2 ^ d`,
  `r = 2 ^ (d - 1) - 1` and `m = 2 ^ d` (radix 4) or `m = 3 ^ d` (radix 6);
* `2 ^ d` and `3 ^ d` are coprime, so every `m ≥ (2 ^ d - 1) (3 ^ d - 1)` is a nonempty sum of
  them (`exists_combo`); at `d = r + 1` this gives every `k ≥ 1 + (2 ^ (r+1) - 1) (3 ^ (r+1) - 1)`
  (`isErdos944_of_cubes`), at any universe via `ULift`.
-/

open Erdos944 SimpleGraph

universe u v w

namespace ErdosSwarm.Erdos944.LargeK

/- ### Transport and monotonicity -/

/-- Fewer deleted edges: `Hyp944` is antitone in `r`. -/
theorem Hyp944.mono {V : Type u} {G : SimpleGraph V} {q m r r' : ℕ} (h : Hyp944 G q m r)
    (hr : r' ≤ r) : Hyp944 G q m r' :=
  ⟨h.1, fun E hE => h.2.1 E (hE.trans hr), h.2.2⟩

/-- `Hyp944` transfers along an equivalence of vertex types. -/
theorem Hyp944.comap {V : Type u} {W : Type v} {G : SimpleGraph V} {q m r : ℕ}
    (h : Hyp944 G q m r) (e : W ≃ V) : Hyp944 (G.comap e) q m r := by
  classical
  obtain ⟨hcard, hind, hcol⟩ := h
  refine ⟨(Nat.card_congr e).trans hcard, fun E hE s hs => ?_, fun w => ?_⟩
  · have hinj : Function.Injective (Sym2.map e) := Sym2.map.injective e.injective
    have hE' : (Sym2.map e '' E).ncard ≤ r := by
      rwa [Set.ncard_image_of_injective _ hinj]
    have := hind _ hE' (s.map e.toEmbedding) ?_
    · simpa using this
    intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    rw [deleteEdges_adj] at hadj
    refine hs ha hb (fun hab => hxy (by rw [hab])) ?_
    rw [deleteEdges_adj, comap_adj]
    refine ⟨hadj.1, fun hmem => hadj.2 ⟨s(a, b), hmem, by simp⟩⟩
  · refine Colorable.of_hom ?_ (hcol (e w))
    exact
      { toFun := fun x => ⟨e x.1, fun hx => x.2 (e.injective hx)⟩
        map_rel' := fun {x y} hxy => by simpa using hxy }

/- ### The one-vertex wedge -/

section Wedge

variable {V₁ V₂ : Type u}

/-- Adjacency of the wedge of `G₁` (at `j₁`) and `G₂` (at `j₂`) on `V₁ ⊕ {v // v ≠ j₂}`: the
vertex `inl j₁` plays the role of `j₂` for `G₂`, and all other cross pairs are adjacent. -/
def wedgeAdj (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (j₁ : V₁) (j₂ : V₂) :
    V₁ ⊕ {v : V₂ // v ≠ j₂} → V₁ ⊕ {v : V₂ // v ≠ j₂} → Prop
  | .inl a, .inl b => G₁.Adj a b
  | .inr a, .inr b => G₂.Adj a b
  | .inl a, .inr b => a ≠ j₁ ∨ G₂.Adj j₂ b
  | .inr a, .inl b => b ≠ j₁ ∨ G₂.Adj a j₂

def wedge (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (j₁ : V₁) (j₂ : V₂) :
    SimpleGraph (V₁ ⊕ {v : V₂ // v ≠ j₂}) where
  Adj := wedgeAdj G₁ G₂ j₁ j₂
  symm := ⟨by
    rintro (a | a) (b | b) h <;> simp only [wedgeAdj] at h ⊢
    · exact h.symm
    · exact h.imp id (fun h => h.symm)
    · exact h.imp id (fun h => h.symm)
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h <;> simp only [wedgeAdj] at h
    · exact G₁.loopless.irrefl _ h
    · exact G₂.loopless.irrefl _ h⟩

/-- The `G₁` side of the wedge. -/
def wedgeA (V₁ : Type u) (V₂ : Type u) (j₂ : V₂) : Set (V₁ ⊕ {v : V₂ // v ≠ j₂}) :=
  {x | x.isLeft}

/-- The `G₂` side of the wedge: the joint `inl j₁` and the right summand. -/
def wedgeB (j₁ : V₁) (j₂ : V₂) : Set (V₁ ⊕ {v : V₂ // v ≠ j₂}) :=
  {x | Sum.elim (fun a => a = j₁) (fun _ => True) x}

open Classical in
/-- The `G₂` side is a copy of `V₂`. -/
noncomputable def wedgeBEquiv (j₁ : V₁) (j₂ : V₂) : wedgeB j₁ j₂ ≃ V₂ where
  toFun x := Sum.elim (fun _ => j₂) (fun b => b.1) x.1
  invFun v := if h : v = j₂ then ⟨.inl j₁, rfl⟩ else ⟨.inr ⟨v, h⟩, trivial⟩
  left_inv := by
    rintro ⟨(a | b), hx⟩
    · simp only [wedgeB, Set.mem_ofPred_eq, Sum.elim_inl] at hx
      subst hx
      simp
    · simp [b.2]
  right_inv v := by
    by_cases h : v = j₂
    · subst h; simp
    · simp [h]

/-- The `G₁` side is a copy of `V₁`. -/
def wedgeAEquiv (j₂ : V₂) : wedgeA V₁ V₂ j₂ ≃ V₁ where
  toFun x := x.1.getLeft x.2
  invFun a := ⟨.inl a, rfl⟩
  left_inv := by
    rintro ⟨(a | b), hx⟩
    · rfl
    · simp [wedgeA] at hx
  right_inv a := rfl

theorem wedge_induce_A (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (j₁ : V₁) (j₂ : V₂) :
    (wedge G₁ G₂ j₁ j₂).induce (wedgeA V₁ V₂ j₂) = G₁.comap (wedgeAEquiv j₂) := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  rcases x with a | a
  · rcases y with b | b
    · rfl
    · simp [wedgeA] at hy
  · simp [wedgeA] at hx

theorem wedge_induce_B (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (j₁ : V₁) (j₂ : V₂) :
    (wedge G₁ G₂ j₁ j₂).induce (wedgeB j₁ j₂) = G₂.comap (wedgeBEquiv j₁ j₂) := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  rcases x with a | a <;> rcases y with b | b <;>
    simp only [wedgeB, Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at hx hy
  · subst hx; subst hy
    simp [wedge, wedgeBEquiv]
  · subst hx
    simp [wedge, wedgeAdj, wedgeBEquiv]
  · subst hy
    simp [wedge, wedgeAdj, wedgeBEquiv]
  · simp [wedge, wedgeAdj, wedgeBEquiv]

/-- The wedge satisfies the hypotheses of `hyp944_glue`. -/
theorem hyp944_wedge [Finite V₁] [Finite V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (j₁ : V₁) (j₂ : V₂) {q m₁ m₂ r : ℕ} (hr : r + 2 ≤ q)
    (h₁ : Hyp944 G₁ q m₁ r) (h₂ : Hyp944 G₂ q m₂ r) :
    Hyp944 (wedge G₁ G₂ j₁ j₂) q (m₁ + m₂) r := by
  refine hyp944_glue (A := wedgeA V₁ V₂ j₂) (B := wedgeB j₁ j₂) (j := .inl j₁) hr ?_ ?_ ?_
    ?_ ?_
  · ext (a | b) <;> simp [wedgeA, wedgeB]
  · ext (a | b) <;> simp [wedgeA, wedgeB]
  · rintro (a | a) ha (b | b) hb haj hbj <;> simp [wedgeA, wedgeB] at ha hb haj hbj ⊢
    · exact (hbj hb).elim
    · exact Or.inl haj
  · rw [wedge_induce_A]; exact h₁.comap _
  · rw [wedge_induce_B]; exact h₂.comap _

end Wedge

/- ### Iterated gluing -/

/-- Some finite graph in `Type` satisfies `Hyp944 · q m r`. -/
def Realizable (q m r : ℕ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), Hyp944 G q m r

theorem Realizable.add {q m₁ m₂ r : ℕ} (hr : r + 2 ≤ q) (h₁ : Realizable q m₁ r)
    (h₂ : Realizable q m₂ r) : Realizable q (m₁ + m₂) r := by
  obtain ⟨V₁, _, G₁, hG₁⟩ := h₁
  obtain ⟨V₂, _, G₂, hG₂⟩ := h₂
  have hne : ∀ {V : Type} [Finite V] {G : SimpleGraph V} {m : ℕ}, Hyp944 G q m r → Nonempty V :=
    fun h => (Nat.card_pos_iff.mp (by rw [h.1]; omega)).1
  obtain ⟨j₁⟩ := hne hG₁
  obtain ⟨j₂⟩ := hne hG₂
  exact ⟨_, inferInstance, _, hyp944_wedge j₁ j₂ hr hG₁ hG₂⟩

/-- Any nonempty combination `x * a + y * c` of two realizable values is realizable. -/
theorem Realizable.combo {q a c r : ℕ} (hr : r + 2 ≤ q) (ha : Realizable q a r)
    (hc : Realizable q c r) : ∀ x y : ℕ, 0 < x + y → Realizable q (x * a + y * c) r := by
  intro x
  induction x with
  | zero =>
    intro y hy
    induction y with
    | zero => omega
    | succ y ih =>
      rcases Nat.eq_zero_or_pos y with rfl | hy'
      · simpa using hc
      · have := (ih (by omega)).add hr hc
        simpa [Nat.succ_mul, Nat.add_assoc] using this
  | succ x ih =>
    intro y _
    rcases Nat.eq_zero_or_pos (x + y) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      simpa using ha
    · have := (ih y hpos).add hr ha
      convert this using 1
      ring

/-- Every `n ≥ (a - 1) * (c - 1)` with `n ≥ 1` is a nonempty combination of coprime `a`, `c`. -/
theorem exists_combo {a c n : ℕ} (hcop : Nat.Coprime a c) (hn : (a - 1) * (c - 1) ≤ n)
    (hn1 : 1 ≤ n) : ∃ x y : ℕ, 0 < x + y ∧ x * a + y * c = n := by
  obtain ⟨x, y, hxy⟩ := Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le a c n
    (by rw [hcop.gcd_eq_one]; exact one_dvd _) (by simpa using hn)
  refine ⟨x, y, ?_, hxy⟩
  rcases Nat.eq_zero_or_pos (x + y) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
    omega
  · exact h0

/-- Two coprime realizable sizes give `IsErdos944 k r` for every `k ≥ (a-1)(c-1)+1` with `k ≥ 2`,
in every universe (explicit cutoff). -/
theorem isErdos944_of_realizable {q a c r : ℕ} (hr : r + 2 ≤ q)
    (hcop : Nat.Coprime a c) (ha : Realizable q a r) (hc : Realizable q c r) (k : ℕ)
    (hk : (a - 1) * (c - 1) + 1 ≤ k) (hk2 : 2 ≤ k) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  obtain ⟨x, y, hxy, hsum⟩ := exists_combo (n := k - 1) hcop (by omega) (by omega)
  obtain ⟨V, _, G, hG⟩ := hsum ▸ ha.combo hr hc x y hxy
  have hk1 : k = k - 1 + 1 := by omega
  refine ⟨ULift.{u} V, inferInstance, G.comap Equiv.ulift, ?_⟩
  rw [hk1]
  exact isErdos944_of_hyp944 (hG.comap Equiv.ulift)

/-- Two coprime realizable sizes give the FC conclusion at `r`, in every universe. -/
theorem eventually_isErdos944_of_realizable {q a c r : ℕ} (hr : r + 2 ≤ q)
    (hcop : Nat.Coprime a c) (ha : Realizable q a r) (hc : Realizable q c r) :
    ∀ᶠ k in Filter.atTop, ∃ (V : Type u) (G : SimpleGraph V), G.IsErdos944 k r := by
  rw [Filter.eventually_atTop]
  refine ⟨(a - 1) * (c - 1) + 2, fun k hk => ?_⟩
  obtain ⟨V, _, G, hG⟩ := isErdos944_of_realizable.{u} hr hcop ha hc k (by omega) (by omega)
  exact ⟨V, G, hG⟩


theorem Realizable.mono {q m r r' : ℕ} (h : Realizable q m r) (hr : r' ≤ r) :
    Realizable q m r' := by
  obtain ⟨V, hV, G, hG⟩ := h
  exact ⟨V, hV, G, hG.mono hr⟩

/-- Explicit cutoff from the two cube families (`q = 2^d`, `m = 2^d` and `3^d`,
`r = 2^(d-1) - 1`), used at `d = r + 1`: every `k ≥ (2^(r+1)-1)(3^(r+1)-1)+1` works (the
threshold `1 + (2^d-1)(3^d-1)` of the paper t-57b9c4d87d). -/
theorem isErdos944_of_cubes
    (hcube : ∀ d : ℕ, 2 ≤ d → Realizable (2 ^ d) (2 ^ d) (2 ^ (d - 1) - 1) ∧
      Realizable (2 ^ d) (3 ^ d) (2 ^ (d - 1) - 1))
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : (2 ^ (r + 1) - 1) * (3 ^ (r + 1) - 1) + 1 ≤ k) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  obtain ⟨h2, h3⟩ := hcube (r + 1) (by omega)
  have hlt : r < 2 ^ r := Nat.lt_two_pow_self
  have hle : r ≤ 2 ^ (r + 1 - 1) - 1 := by simp only [Nat.add_sub_cancel]; omega
  have hq : r + 2 ≤ 2 ^ (r + 1) := by rw [pow_succ]; omega
  have h3pos : 1 ≤ 3 ^ (r + 1) - 1 := by
    have : 3 ≤ 3 ^ (r + 1) := Nat.le_self_pow (by omega) 3
    omega
  have hprod : 1 ≤ (2 ^ (r + 1) - 1) * (3 ^ (r + 1) - 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  exact isErdos944_of_realizable hq
    (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 3)) (h2.mono hle) (h3.mono hle) k hk
    (by omega)

/-- Alternative input (paper t-57b9c4d87d, Thm 9 with `a = b = 3` and `a = b = 4`): square tiles of
side `r + 1` give block sizes `9` and `16`, hence every `k ≥ 8 * 15 + 1 = 121`, uniformly in `r`. -/
theorem isErdos944_of_squares
    (hsq : ∀ r : ℕ, 1 ≤ r → Realizable ((r + 1) ^ 2) 9 r ∧ Realizable ((r + 1) ^ 2) 16 r)
    (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (hk : 121 ≤ k) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), G.IsErdos944 k r := by
  obtain ⟨h9, h16⟩ := hsq r hr
  have hq : r + 2 ≤ (r + 1) ^ 2 := by nlinarith
  exact isErdos944_of_realizable hq (by norm_num) h9 h16 k (by norm_num; omega) (by omega)

/-- The FC statement from the two cube families. -/
theorem large_k_for_any_r_of_cubes
    (hcube : ∀ d : ℕ, 2 ≤ d → Realizable (2 ^ d) (2 ^ d) (2 ^ (d - 1) - 1) ∧
      Realizable (2 ^ d) (3 ^ d) (2 ^ (d - 1) - 1)) :
    type_of% @_root_.Erdos944.erdos_944.variants.large_k_for_any_r.{u} := by
  intro r hr
  rw [Filter.eventually_atTop]
  refine ⟨(2 ^ (r + 1) - 1) * (3 ^ (r + 1) - 1) + 1, fun k hk => ?_⟩
  obtain ⟨V, _, G, hG⟩ := isErdos944_of_cubes.{u} hcube r hr k hk
  exact ⟨V, G, hG⟩

/- ### The cube families and the export -/

open ErdosSwarm.Erdos944.Cube in
theorem realizable_cube {c d : ℕ} (hc : 2 ≤ c) (hd : 1 ≤ d) :
    Realizable (2 ^ d) (c ^ d) (2 ^ (d - 1) - 1) :=
  ⟨CubeSite (2 * c) d, inferInstance, cubeGraph (2 * c) d, cube_hyp944_data hc hd⟩

theorem hcube_of_cube (d : ℕ) (hd : 2 ≤ d) :
    Realizable (2 ^ d) (2 ^ d) (2 ^ (d - 1) - 1) ∧ Realizable (2 ^ d) (3 ^ d) (2 ^ (d - 1) - 1) :=
  ⟨realizable_cube le_rfl (by omega), realizable_cube (by norm_num) (by omega)⟩

/-- The Martinsson–Steiner variant of Erdős #944: for each `r ≥ 1`, `G.IsErdos944 k r` is
realizable for all large `k`. -/
theorem large_k_for_any_r :
    type_of% @_root_.Erdos944.erdos_944.variants.large_k_for_any_r.{u} :=
  large_k_for_any_r_of_cubes hcube_of_cube

end ErdosSwarm.Erdos944.LargeK
