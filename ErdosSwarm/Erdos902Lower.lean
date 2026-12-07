import FormalConjectures.ErdosProblems.«902»

/-!
# Erdős Problem 902: the lower bound `2^(n+1) - 1 ≤ f(n)` and `f(2) = 7`

FC's `Erdos902.f n` is the least number of vertices of a tournament with Schütte's property
`S_n` (every `n` vertices are dominated by one other vertex), among tournaments with at least `n`
vertices.

Erdős's lower bound [Er63c]: in a tournament with property `S_{n+1}` on a vertex set `U`, the
in-neighbourhood `D_v = {u ∈ U | u → v}` of every vertex `v` has property `S_n` (add `v` to an
`n`-subset of `D_v`; its dominator beats `v`, so it lies in `D_v`) and more than `n` vertices (a
dominator of an `(n+1)`-set containing `v` and all of `D_v` would lie in `D_v`). Summing
`2^(n+1) - 1 ≤ |D_v|` over `v` and using `∑ |D_v| ≤ |U| (|U| - 1) / 2` gives
`2^(n+2) - 1 ≤ |U|`.

FC's `f n` is `sInf ∅ = 0` unless some tournament has property `S_n`, so the bound on `f` also
needs Erdős's existence argument [Er63c]: in a random tournament on `m` vertices a fixed `n`-set
is dominated by none of the other `m - n` vertices with probability `(1 - 2^(-n))^(m-n)`, and
`C(m,n) (1 - 2^(-n))^(m-n) < 1` for large `m`. Here the probability is an exact count over the
codes `σ : Fin m × Fin m → Bool` (`card_undominated`): the events for different outside vertices
read disjoint sets of coordinates, and fixing `|K|` coordinates divides a count that ignores them
by `2^|K|` (`card_filter_fix_mul`).

* `two_pow_succ_sub_one_le_card`: a tournament with property `S_n` on a vertex set of at least
  `n` vertices has at least `2^(n+1) - 1` vertices.
* `two_pow_succ_sub_one_le_f`: `2^(n+1) - 1 ≤ f n` whenever some tournament has property `S_n`.
* `exists_hasPropertyS`: for every `n` some tournament has property `S_n` (on `m` vertices for any
  `m ≥ n` with `C(m,n) (2^n - 1)^(m-n) < 2^(n(m-n))`, `exists_tour_of_lt`).
* `erdos_lower`: FC's solved variant `erdos_902.variants.erdos_lower`, `2^(n+1) - 1 ≤ f n`.
* `f_two`: FC's solved variant `f 2 = 7`, from `erdos_lower` at `n = 2` and FC's `f_two_le`
  (Erdős's tournament on `ℤ/7`).
-/

open Finset Filter Topology

namespace ErdosSwarm.Erdos902

variable {V : Type*} [DecidableEq V]

/-- Property `S_n` relative to a finite vertex set `U`: every `n`-subset of `U` is dominated by a
vertex of `U` outside it. -/
def SOn (G : Digraph V) (U : Finset V) (n : ℕ) : Prop :=
  ∀ E ⊆ U, E.card = n → ∃ x ∈ U, x ∉ E ∧ ∀ e ∈ E, G.Adj x e

/-- In a tournament, at most half of the ordered pairs of distinct vertices of `U` are edges:
`2 · ∑_{v ∈ U} |{u ∈ U | u → v}| ≤ |U| (|U| - 1)`. -/
lemma two_mul_sum_card_inNbhd_le (G : Digraph V) [DecidableRel G.Adj] (hG : G.IsTournament)
    (U : Finset V) :
    2 * ∑ v ∈ U, (U.filter (G.Adj · v)).card ≤ U.card * (U.card - 1) := by
  set A := U.offDiag.filter (fun p => G.Adj p.1 p.2) with hA
  have hsum : ∑ v ∈ U, (U.filter (G.Adj · v)).card = A.card := by
    have h1 : A = (U ×ˢ U).filter (fun p => G.Adj p.1 p.2) := by
      ext p
      simp only [hA, mem_filter, mem_offDiag, mem_product]
      constructor
      · rintro ⟨⟨h1, h2, -⟩, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, h2, ?_⟩, h3⟩
        intro h
        exact hG.1 p.1 (h ▸ h3)
    rw [h1]
    simp only [card_filter]
    rw [sum_product_right]
  have hdisj : Disjoint A (A.image Prod.swap) := by
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
    simp only [hA, mem_filter, mem_offDiag] at hp hq
    exact (hG.2 q.1 q.2 hq.1.2.2).1 hq.2 hp.2
  have hsub : A ∪ A.image Prod.swap ⊆ U.offDiag := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · exact (mem_filter.1 hp).1
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      have := (mem_filter.1 hq).1
      rw [mem_offDiag] at this ⊢
      exact ⟨this.2.1, this.1, fun h => this.2.2 h.symm⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Prod.swap_injective,
    offDiag_card] at hcard
  rw [hsum, Nat.mul_sub_one]
  omega

/-- The in-neighbourhood of `v` inside a set with property `S_{n+1}` has property `S_n`. -/
lemma sOn_inNbhd {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament) {U : Finset V}
    {n : ℕ} (hS : SOn G U (n + 1)) {v : V} (hv : v ∈ U) :
    SOn G (U.filter (G.Adj · v)) n := by
  intro E hE hcard
  have hvE : v ∉ E := fun h => hG.1 v (mem_filter.1 (hE h)).2
  have hEU : insert v E ⊆ U := insert_subset hv (hE.trans (filter_subset _ _))
  obtain ⟨x, hxU, hxE, hx⟩ := hS (insert v E) hEU (by rw [card_insert_of_notMem hvE, hcard])
  refine ⟨x, mem_filter.2 ⟨hxU, hx v (mem_insert_self _ _)⟩,
    fun h => hxE (mem_insert_of_mem h), fun e he => hx e (mem_insert_of_mem he)⟩

/-- The in-neighbourhood of `v` inside a set `U` with property `S_{n+1}` and at least `n + 1`
vertices has more than `n` vertices. -/
lemma lt_card_inNbhd {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament) {U : Finset V}
    {n : ℕ} (hS : SOn G U (n + 1)) (hU : n + 1 ≤ U.card) {v : V} (hv : v ∈ U) :
    n < (U.filter (G.Adj · v)).card := by
  by_contra! hle
  set D := U.filter (G.Adj · v)
  have hvD : v ∉ D := fun h => hG.1 v (mem_filter.1 h).2
  have hsub : insert v D ⊆ U := insert_subset hv (filter_subset _ _)
  obtain ⟨E, hDE, hEU, hEcard⟩ :=
    exists_subsuperset_card_eq hsub (by rw [card_insert_of_notMem hvD]; omega) hU
  obtain ⟨x, hxU, hxE, hx⟩ := hS E hEU hEcard
  have hxD : x ∈ D := mem_filter.2 ⟨hxU, hx v (hDE (mem_insert_self _ _))⟩
  exact hxE (hDE (mem_insert_of_mem hxD))

/-- **Erdős's lower bound** [Er63c]: a tournament with property `S_n` on a set of at least `n`
vertices has at least `2^(n+1) - 1` vertices. -/
theorem two_pow_succ_sub_one_le_card {G : Digraph V} [DecidableRel G.Adj] (hG : G.IsTournament)
    (n : ℕ) {U : Finset V} (hS : SOn G U n) (hU : n ≤ U.card) :
    2 ^ (n + 1) - 1 ≤ U.card := by
  induction n generalizing U with
  | zero =>
    obtain ⟨x, hx, -⟩ := hS ∅ (empty_subset _) rfl
    simpa using card_pos.2 ⟨x, hx⟩
  | succ n ih =>
    have hD : ∀ v ∈ U, 2 ^ (n + 1) - 1 ≤ (U.filter (G.Adj · v)).card := fun v hv =>
      ih (sOn_inNbhd hG hS hv) (lt_card_inNbhd hG hS hU hv).le
    have hsum : U.card * (2 ^ (n + 1) - 1) ≤ ∑ v ∈ U, (U.filter (G.Adj · v)).card := by
      simpa [mul_comm] using sum_le_sum hD
    have htwo := two_mul_sum_card_inNbhd_le G hG U
    have hpos : 0 < U.card := by omega
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have key : U.card * (2 * (2 ^ (n + 1) - 1)) ≤ U.card * (U.card - 1) := by
      calc U.card * (2 * (2 ^ (n + 1) - 1)) = 2 * (U.card * (2 ^ (n + 1) - 1)) := by ring
        _ ≤ _ := by omega
    have := Nat.le_of_mul_le_mul_left key hpos
    rw [pow_succ]
    omega

/-- FC's property `S_n` on `Fin m` is `SOn` on the whole vertex set. -/
lemma sOn_univ_of_hasPropertyS {m n : ℕ} {G : Digraph (Fin m)}
    (hS : Erdos902.HasPropertyS G n) :
    SOn G univ n := by
  intro E _ hE
  obtain ⟨x, hx, h⟩ := hS E hE
  exact ⟨x, mem_univ _, hx, h⟩

/-- `2^(n+1) - 1 ≤ f n`, provided some tournament has property `S_n` (otherwise FC's `f n` is
`sInf ∅ = 0`). -/
theorem two_pow_succ_sub_one_le_f {n : ℕ}
    (hne : {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧
      Erdos902.HasPropertyS G n}.Nonempty) :
    2 ^ (n + 1) - 1 ≤ Erdos902.f n := by
  obtain ⟨hn, G, hG, hS⟩ := Nat.sInf_mem hne
  classical
  have h := two_pow_succ_sub_one_le_card hG n (sOn_univ_of_hasPropertyS hS) (by simpa using hn)
  rw [card_univ, Fintype.card_fin] at h
  exact h

/- ### Existence: Erdős's random tournament, as an exact count -/

section Existence

section Count

variable {ι : Type*} [DecidableEq ι]

/-- Flip the coordinate `k` of a `Bool`-valued function. -/
def flipAt (k : ι) (σ : ι → Bool) : ι → Bool := Function.update σ k (!σ k)

lemma flipAt_flipAt (k : ι) (σ : ι → Bool) : flipAt k (flipAt k σ) = σ := by
  simp [flipAt]

lemma flipAt_of_ne {k i : ι} (h : i ≠ k) (σ : ι → Bool) : flipAt k σ i = σ i :=
  Function.update_of_ne h _ _

variable [Fintype ι]

/-- A count invariant under flipping coordinate `k` halves when coordinate `k` is fixed. -/
lemma card_filter_coord_mul_two (k : ι) (b : Bool) (Q : (ι → Bool) → Prop) [DecidablePred Q]
    (hQ : ∀ σ, Q (flipAt k σ) ↔ Q σ) :
    (univ.filter (fun σ => Q σ ∧ σ k = b)).card * 2 = (univ.filter Q).card := by
  have hsplit := card_filter_add_card_filter_not (s := univ.filter Q) (fun σ => σ k = b)
  rw [filter_filter, filter_filter] at hsplit
  have heq : (univ.filter (fun σ => Q σ ∧ σ k = b)).card
      = (univ.filter (fun σ => Q σ ∧ ¬ σ k = b)).card := by
    refine card_bij' (fun σ _ => flipAt k σ) (fun σ _ => flipAt k σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      refine ⟨(hQ σ).2 hσ.1, ?_⟩
      simp only [flipAt, Function.update_self]
      cases h : σ k <;> cases b <;> simp_all
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      refine ⟨(hQ σ).2 hσ.1, ?_⟩
      simp only [flipAt, Function.update_self]
      cases h : σ k <;> cases b <;> simp_all
    · intro σ _; exact flipAt_flipAt k σ
    · intro σ _; exact flipAt_flipAt k σ
  omega

/-- Fixing the coordinates in `K` to `b` divides a count invariant under flips in `K` by
`2^|K|`. -/
lemma card_filter_fix_mul (b : ι → Bool) (P : (ι → Bool) → Prop) [DecidablePred P]
    (K : Finset ι) (hP : ∀ k ∈ K, ∀ σ, P (flipAt k σ) ↔ P σ) :
    (univ.filter (fun σ => P σ ∧ ∀ i ∈ K, σ i = b i)).card * 2 ^ K.card
      = (univ.filter P).card := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K hk ih =>
    have hset : univ.filter (fun σ => P σ ∧ ∀ i ∈ insert k K, σ i = b i)
        = univ.filter (fun σ => (P σ ∧ ∀ i ∈ K, σ i = b i) ∧ σ k = b k) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, forall_mem_insert]
      tauto
    have hQ : ∀ σ, ((P (flipAt k σ) ∧ ∀ i ∈ K, flipAt k σ i = b i) ↔
        (P σ ∧ ∀ i ∈ K, σ i = b i)) := by
      intro σ
      rw [hP k (mem_insert_self _ _) σ]
      refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [flipAt_of_ne (fun (h : i = k) => hk (h ▸ hi))]
    rw [hset, card_insert_of_notMem hk, pow_succ,
      show ∀ a c : ℕ, a * (c * 2) = a * 2 * c from fun a c => by ring,
      card_filter_coord_mul_two k (b k) _ hQ]
    exact ih fun k' hk' => hP k' (mem_insert_of_mem hk')

end Count

variable {m : ℕ}

/-- The tournament coded by `σ`: for `x < y`, `x → y` iff `σ (x, y)`. -/
def tour (σ : Fin m × Fin m → Bool) : Digraph (Fin m) where
  Adj x y := x ≠ y ∧ (if x < y then σ (x, y) = true else σ (y, x) = false)

lemma tour_isTournament (σ : Fin m × Fin m → Bool) : (tour σ).IsTournament := by
  refine ⟨fun v h => h.1 rfl, fun u v huv => ?_⟩
  simp only [tour]
  rcases lt_or_gt_of_ne huv with h | h
  · simp [h, huv, huv.symm, not_lt_of_gt h]
  · simp [h, huv, huv.symm, not_lt_of_gt h]

/-- The coordinate of `σ` that orients the pair `{x, e}`. -/
def key (x e : Fin m) : Fin m × Fin m := if x < e then (x, e) else (e, x)

/-- The value of that coordinate for which `x → e`. -/
def bvec (x : Fin m) (p : Fin m × Fin m) : Bool := decide (p.1 = x)

lemma tour_adj_iff {σ : Fin m × Fin m → Bool} {x e : Fin m} (hxe : x ≠ e) :
    (tour σ).Adj x e ↔ σ (key x e) = bvec x (key x e) := by
  simp only [tour, key, bvec]
  split_ifs with h
  · simp [hxe]
  · simp [hxe, Ne.symm hxe]

lemma key_ne {E : Finset (Fin m)} {x y e e' : Fin m} (hxy : y ≠ x) (hy : y ∉ E)
    (he' : e' ∈ E) : key y e ≠ key x e' := by
  have hye' : y ≠ e' := fun h => hy (h ▸ he')
  simp only [key]
  split_ifs <;> simp [Prod.ext_iff, hxy, hye']

lemma key_injOn {E : Finset (Fin m)} {x : Fin m} (hx : x ∉ E) :
    Set.InjOn (key x) (E : Set (Fin m)) := by
  intro e he e' he' h
  have hxe : x ≠ e := fun h => hx (h ▸ he)
  have hxe' : x ≠ e' := fun h => hx (h ▸ he')
  simp only [key] at h
  split_ifs at h <;> simp_all [Prod.ext_iff]

/-- `x` dominates `E` in `tour σ`, read off the coordinates. -/
def Dom (σ : Fin m × Fin m → Bool) (E : Finset (Fin m)) (x : Fin m) : Prop :=
  ∀ i ∈ E.image (key x), σ i = bvec x i

instance (σ : Fin m × Fin m → Bool) (E : Finset (Fin m)) (x : Fin m) : Decidable (Dom σ E x) := by
  unfold Dom; infer_instance

lemma dom_flipAt {E : Finset (Fin m)} {x y : Fin m} (hxy : y ≠ x) (hy : y ∉ E) {k}
    (hk : k ∈ E.image (key x)) (σ : Fin m × Fin m → Bool) :
    Dom (flipAt k σ) E y ↔ Dom σ E y := by
  obtain ⟨e', he', rfl⟩ := mem_image.1 hk
  unfold Dom
  refine forall₂_congr fun i hi => ?_
  obtain ⟨e, he, rfl⟩ := mem_image.1 hi
  rw [flipAt_of_ne (key_ne hxy hy he')]

/-- Exact count of the codes in which no vertex of `Y` (outside `E`) dominates the `n`-set `E`. -/
lemma card_undominated {E : Finset (Fin m)} {n : ℕ} (hE : E.card = n) (Y : Finset (Fin m))
    (hY : ∀ y ∈ Y, y ∉ E) :
    (univ.filter (fun σ : Fin m × Fin m → Bool => ∀ y ∈ Y, ¬ Dom σ E y)).card * 2 ^ (n * Y.card)
      = 2 ^ (m * m) * (2 ^ n - 1) ^ Y.card := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert x Y hx ih =>
    have hxE : x ∉ E := hY x (mem_insert_self _ _)
    have ih := ih fun y hy => hY y (mem_insert_of_mem hy)
    set Q : (Fin m × Fin m → Bool) → Prop := fun σ => ∀ y ∈ Y, ¬ Dom σ E y with hQdef
    have hK : (E.image (key x)).card = n := by rw [card_image_of_injOn (key_injOn hxE), hE]
    have hfix := card_filter_fix_mul (bvec x) Q (E.image (key x)) (fun k hk σ => by
      simp only [hQdef]
      refine forall₂_congr fun y hy => ?_
      rw [dom_flipAt (fun (h : y = x) => hx (h ▸ hy)) (hY y (mem_insert_of_mem hy)) hk])
    rw [hK] at hfix
    have hsplit := card_filter_add_card_filter_not (s := univ.filter Q) (Dom · E x)
    rw [filter_filter, filter_filter] at hsplit
    have hset : univ.filter (fun σ => ∀ y ∈ insert x Y, ¬ Dom σ E y)
        = univ.filter (fun σ => Q σ ∧ ¬ Dom σ E x) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and, forall_mem_insert, hQdef]
      tauto
    have hset2 : univ.filter (fun σ => Q σ ∧ Dom σ E x)
        = univ.filter (fun σ => Q σ ∧ ∀ i ∈ E.image (key x), σ i = bvec x i) := rfl
    rw [hset, card_insert_of_notMem hx]
    rw [hset2] at hsplit
    set a := (univ.filter (fun σ => Q σ ∧ ∀ i ∈ E.image (key x), σ i = bvec x i)).card
    set c := (univ.filter (fun σ => Q σ ∧ ¬ Dom σ E x)).card
    set q := (univ.filter Q).card
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hc : c * 2 ^ n = q * (2 ^ n - 1) := by
      rw [Nat.mul_sub_one]
      have : (a + c) * 2 ^ n = q * 2 ^ n := by rw [hsplit]
      rw [add_mul, hfix] at this
      omega
    calc c * 2 ^ (n * (Y.card + 1)) = (c * 2 ^ n) * 2 ^ (n * Y.card) := by ring
      _ = (q * 2 ^ (n * Y.card)) * (2 ^ n - 1) := by rw [hc]; ring
      _ = 2 ^ (m * m) * (2 ^ n - 1) ^ (Y.card + 1) := by rw [ih]; ring

/-- Erdős's union bound [Er63c]: if `C(m,n) (2^n - 1)^(m-n) < 2^(n(m-n))`, some tournament on
`Fin m` has property `S_n`. -/
theorem exists_tour_of_lt {n : ℕ}
    (hlt : m.choose n * (2 ^ n - 1) ^ (m - n) < 2 ^ (n * (m - n))) :
    ∃ σ : Fin m × Fin m → Bool, Erdos902.HasPropertyS (tour σ) n := by
  set U : Finset (Fin m) → Finset (Fin m × Fin m → Bool) :=
    fun E => univ.filter (fun σ => ∀ y ∈ univ \ E, ¬ Dom σ E y) with hU
  set Bad := (powersetCard n (univ : Finset (Fin m))).biUnion U with hBad
  have hUE : ∀ E ∈ powersetCard n (univ : Finset (Fin m)),
      (U E).card * 2 ^ (n * (m - n)) = 2 ^ (m * m) * (2 ^ n - 1) ^ (m - n) := by
    intro E hE
    have hEc := (mem_powersetCard.1 hE).2
    have := card_undominated hEc (univ \ E) (fun y hy => (mem_sdiff.1 hy).2)
    rwa [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hEc] at this
  have hBadle : Bad.card * 2 ^ (n * (m - n))
      ≤ m.choose n * (2 ^ (m * m) * (2 ^ n - 1) ^ (m - n)) := by
    calc Bad.card * 2 ^ (n * (m - n))
        ≤ (∑ E ∈ powersetCard n (univ : Finset (Fin m)), (U E).card) * 2 ^ (n * (m - n)) :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ E ∈ powersetCard n (univ : Finset (Fin m)), (U E).card * 2 ^ (n * (m - n)) :=
          sum_mul _ _ _
      _ = ∑ E ∈ powersetCard n (univ : Finset (Fin m)), 2 ^ (m * m) * (2 ^ n - 1) ^ (m - n) :=
          sum_congr rfl hUE
      _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  have hcard : Bad.card < 2 ^ (m * m) := by
    by_contra! hge
    have h1 : 2 ^ (m * m) * 2 ^ (n * (m - n)) ≤ Bad.card * 2 ^ (n * (m - n)) :=
      Nat.mul_le_mul_right _ hge
    have h2 : m.choose n * (2 ^ (m * m) * (2 ^ n - 1) ^ (m - n))
        < 2 ^ (m * m) * 2 ^ (n * (m - n)) := by
      calc _ = 2 ^ (m * m) * (m.choose n * (2 ^ n - 1) ^ (m - n)) := by ring
        _ < _ := (Nat.mul_lt_mul_left (by positivity)).2 hlt
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∉ Bad := by
    by_contra! h
    have := card_le_card (fun σ (_ : σ ∈ (univ : Finset (Fin m × Fin m → Bool))) => h σ)
    rw [card_univ] at this
    simp at this
    omega
  refine ⟨σ, fun E hE => ?_⟩
  have hEm : E ∈ powersetCard n univ := mem_powersetCard.2 ⟨subset_univ _, hE⟩
  obtain ⟨y, hy, hdom⟩ : ∃ y ∈ univ \ E, Dom σ E y := by
    by_contra! h
    exact hσ (mem_biUnion.2 ⟨E, hEm, mem_filter.2 ⟨mem_univ _, h⟩⟩)
  have hyE := (mem_sdiff.1 hy).2
  refine ⟨y, hyE, fun e he => ?_⟩
  have hye : y ≠ e := fun h => hyE (h ▸ he)
  rw [tour_adj_iff hye]
  exact hdom _ (mem_image_of_mem _ he)

/-- For every `n` some `m ≥ n` satisfies `C(m,n) (2^n - 1)^(m-n) < 2^(n(m-n))`, since
`m^n r^m → 0` for `r = 1 - 2^(-n) < 1`. -/
lemma exists_choose_mul_lt (n : ℕ) :
    ∃ m, n ≤ m ∧ m.choose n * (2 ^ n - 1) ^ (m - n) < 2 ^ (n * (m - n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by norm_num⟩
  have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; simp
  set r : ℝ := ((2 ^ n - 1 : ℕ) : ℝ) / 2 ^ n with hr
  have h2 : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
  have hr0 : 0 < r := by
    rw [hr, hcast]
    exact div_pos (by linarith) (by positivity)
  have hr1 : r < 1 := by
    rw [hr, hcast, div_lt_one (by positivity)]
    linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one n
    (by rw [abs_of_pos hr0]; exact hr1)
  obtain ⟨m, hm, hnm⟩ :=
    ((hlim.eventually (gt_mem_nhds (pow_pos hr0 n))).and (eventually_ge_atTop n)).exists
  refine ⟨m, hnm, ?_⟩
  have hsplit : r ^ m = r ^ (m - n) * r ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
  have hm' : (m : ℝ) ^ n * r ^ (m - n) < 1 := by
    rw [hsplit, ← mul_assoc] at hm
    have hrn : 0 < r ^ n := pow_pos hr0 n
    by_contra! hge
    have := mul_le_mul_of_nonneg_right hge hrn.le
    linarith
  have hch : (m.choose n : ℝ) * r ^ (m - n) < 1 := by
    calc (m.choose n : ℝ) * r ^ (m - n) ≤ (m : ℝ) ^ n * r ^ (m - n) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.choose_le_pow m n
      _ < 1 := hm'
  have e1 : ((2 ^ n - 1 : ℕ) : ℝ) = r * 2 ^ n := by
    rw [hr]; field_simp
  have key : ((m.choose n * (2 ^ n - 1) ^ (m - n) : ℕ) : ℝ) < ((2 ^ (n * (m - n)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, e1, mul_pow, ← pow_mul, ← mul_assoc]
    push_cast
    calc _ < 1 * (2 : ℝ) ^ (n * (m - n)) := mul_lt_mul_of_pos_right hch (by positivity)
      _ = _ := one_mul _
  exact_mod_cast key

/-- Erdős [Er63c]: for every `n` some tournament has property `S_n`. -/
theorem exists_hasPropertyS (n : ℕ) :
    {m : ℕ | n ≤ m ∧ ∃ G : Digraph (Fin m), G.IsTournament ∧
      Erdos902.HasPropertyS G n}.Nonempty := by
  obtain ⟨m, hnm, hlt⟩ := exists_choose_mul_lt n
  obtain ⟨σ, hσ⟩ := exists_tour_of_lt hlt
  exact ⟨m, hnm, tour σ, tour_isTournament σ, hσ⟩

end Existence

/-- FC's solved variant `erdos_902.variants.erdos_lower`: `2^(n+1) - 1 ≤ f n` for every `n`. -/
theorem erdos_lower (n : ℕ) : 2 ^ (n + 1) - 1 ≤ Erdos902.f n :=
  two_pow_succ_sub_one_le_f (exists_hasPropertyS n)

/-- FC's solved variant `erdos_902.variants.f_two`: `f 2 = 7`, from `erdos_lower` at `n = 2` and
FC's `f_two_le` (Erdős's tournament on `ℤ/7`). -/
theorem f_two : Erdos902.f 2 = 7 :=
  le_antisymm Erdos902.f_two_le (by simpa using erdos_lower 2)

end ErdosSwarm.Erdos902
