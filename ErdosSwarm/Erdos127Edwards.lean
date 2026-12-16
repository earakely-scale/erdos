import FormalConjectures.ErdosProblems.«127»

/-!
# Erdős problem 127: Edwards' bound

Edwards (1973) proved that every graph with `m` edges has a bipartite subgraph with at least
`m / 2 + (√(8m + 1) - 1) / 8` edges. This is FC's `erdos_127.variants.edwards`, proved here as
`ErdosSwarm.Erdos127Edwards.edwards`.

Proof. Let `k` be the chromatic number of `G` and `C` a proper `k`-colouring.
* (L1) Any two colour classes of `C` are joined by an edge, otherwise merging them gives a
  `(k - 1)`-colouring. So `C(k, 2) ≤ m`, i.e. `2k - 1 ≤ √(8m + 1)`.
* (L4) Average the cut between `S` and its complement over all colour sets `S` of size
  `⌊k / 2⌋`. An edge `uv` has `C u ≠ C v` and is cut by `2 * C(k - 2, ⌊k/2⌋ - 1)` of the
  `C(k, ⌊k/2⌋)` sets, so some `S` cuts at least `m * ⌊k/2⌋ * ⌈k/2⌉ / C(k, 2)` edges, which is
  at least `m (k + 1) / (2k)` since `k² ≤ 4 ⌊k/2⌋ ⌈k/2⌉ + 1`.
* (L5) With `2k - 1 ≤ r = √(8m + 1)`: `k (r - 1) ≤ 4m`, hence
  `m (k + 1) / (2k) ≥ m / 2 + (r - 1) / 8`.
The cut along `S` is bipartite (colour by membership of `C v` in `S`) and lies in `G`.
For `k ≤ 1` the graph has no edges and `⊥` works.
-/

universe u

namespace ErdosSwarm.Erdos127Edwards

open SimpleGraph Finset

/-- (L2) Subsets of size `s + 1` containing `a` but not `b`. -/
lemma card_mem_not_mem {k s : ℕ} {a b : Fin k} (hab : a ≠ b) :
    #{S ∈ powersetCard (s + 1) (univ : Finset (Fin k)) | a ∈ S ∧ b ∉ S} = (k - 2).choose s := by
  have hT : #(((univ : Finset (Fin k)).erase a).erase b) = k - 2 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
    omega
  rw [← hT, ← card_powersetCard]
  apply card_nbij' (fun S ↦ S.erase a) (fun T ↦ insert a T)
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    simp only [mem_coe, mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [mem_erase] at hx
      refine mem_erase.2 ⟨fun h ↦ hS.2.2 (h ▸ hx.2), mem_erase.2 ⟨hx.1, mem_univ x⟩⟩
    · rw [card_erase_of_mem hS.2.1, hS.1.2]; rfl
  · intro T hT'
    simp only [mem_coe, mem_powersetCard] at hT'
    simp only [mem_coe, mem_filter, mem_powersetCard]
    have ha : a ∉ T := fun h ↦ by simpa using hT'.1 h
    refine ⟨⟨subset_univ _, by rw [card_insert_of_notMem ha, hT'.2]⟩, mem_insert_self a T, ?_⟩
    rw [mem_insert, not_or]
    exact ⟨hab.symm, fun h ↦ by simpa using hT'.1 h⟩
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact insert_erase hS.2.1
  · intro T hT'
    simp only [mem_coe, mem_powersetCard] at hT'
    have ha : a ∉ T := fun h ↦ by simpa using hT'.1 h
    exact erase_insert ha

/-- (L3) The binomial identity behind the averaging. -/
lemma choose_identity (k s : ℕ) (hs : s + 1 < k) :
    k.choose (s + 1) * ((s + 1) * (k - (s + 1))) = k * (k - 1) * (k - 2).choose s := by
  obtain ⟨t, rfl⟩ : ∃ t, k = s + t + 2 := ⟨k - s - 2, by omega⟩
  have e1 := Nat.add_one_mul_choose_eq (s + t + 1) s
  have e2 := Nat.choose_mul_succ_eq (s + t) s
  have h1 : s + t + 2 - (s + 1) = t + 1 := by omega
  have h2 : s + t + 2 - 1 = s + t + 1 := by omega
  have h3 : s + t + 2 - 2 = s + t := by omega
  have h4 : s + t + 1 - s = t + 1 := by omega
  rw [h1, h2, h3]
  rw [h4] at e2
  calc (s + t + 2).choose (s + 1) * ((s + 1) * (t + 1))
      = ((s + t + 2).choose (s + 1) * (s + 1)) * (t + 1) := by ring
    _ = (s + t + 1 + 1) * ((s + t + 1).choose s * (t + 1)) := by rw [← e1]; ring
    _ = (s + t + 1 + 1) * ((s + t).choose s * (s + t + 1)) := by rw [e2]
    _ = (s + t + 2) * (s + t + 1) * (s + t).choose s := by ring

variable {V : Type*}

/-- With a fewest-colour colouring, any two distinct colours meet along an edge. -/
lemma exists_adj_of_ne [Fintype V] [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (hmin : ∀ j < k, ¬ G.Colorable j) (C : G.Coloring (Fin k)) {a b : Fin k} (hab : a ≠ b) :
    ∃ u v, G.Adj u v ∧ C u = a ∧ C v = b := by
  by_contra hne
  push Not at hne
  let f : V → {x : Fin k // x ≠ b} := fun v ↦ if h : C v = b then ⟨a, hab⟩ else ⟨C v, h⟩
  have hf : ∀ {u v}, G.Adj u v → f u ≠ f v := by
    intro u v huv heq
    simp only [f] at heq
    split_ifs at heq with h1 h2 h2
    · exact C.valid huv (h1.trans h2.symm)
    · have := congrArg Subtype.val heq
      dsimp only at this
      exact hne v u huv.symm this.symm h1
    · have := congrArg Subtype.val heq
      dsimp only at this
      exact hne u v huv this h2
    · have := congrArg Subtype.val heq
      exact C.valid huv this
  have hcol : G.Colorable (Fintype.card {x : Fin k // x ≠ b}) := (Coloring.mk f hf).colorable
  have hcard : Fintype.card {x : Fin k // x ≠ b} = k - 1 := by
    simp [Fintype.card_subtype_compl]
  rw [hcard] at hcol
  exact hmin _ (by have := b.pos; omega) hcol

/-- (L1) With a fewest-colour colouring, any two colour classes are joined by an edge, so
`C(k, 2) ≤ m`. -/
lemma choose_two_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hmin : ∀ j < k, ¬ G.Colorable j) (C : G.Coloring (Fin k)) :
    k.choose 2 ≤ #G.edgeFinset := by
  classical
  have key : ∀ z : Sym2 (Fin k), ¬ z.IsDiag → z ∈ G.edgeFinset.image (Sym2.map C) := by
    intro z hz
    induction z using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h ↦ hz (Sym2.mk_isDiag_iff.2 h)
      obtain ⟨u, v, huv, rfl, rfl⟩ := exists_adj_of_ne G hmin C hab
      exact mem_image.2 ⟨s(u, v), (mem_edgeFinset).2 huv, Sym2.map_mk _ _ _⟩
  calc k.choose 2 = Fintype.card {z : Sym2 (Fin k) // ¬ z.IsDiag} := by
        rw [Sym2.card_subtype_not_diag, Fintype.card_fin]
    _ = #(univ.filter fun z : Sym2 (Fin k) ↦ ¬ z.IsDiag) := Fintype.card_subtype _
    _ ≤ #(G.edgeFinset.image (Sym2.map C)) :=
        card_le_card fun z hz ↦ key z (mem_filter.1 hz).2
    _ ≤ #G.edgeFinset := card_image_le

/-- The cut of `G` along the colour set `S`. -/
def cutGraph (G : SimpleGraph V) {k : ℕ} (C : V → Fin k) (S : Finset (Fin k)) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ (C u ∈ S ↔ C v ∉ S)
  symm := ⟨fun u v (h : G.Adj u v ∧ (C u ∈ S ↔ C v ∉ S)) ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u (h : G.Adj u u ∧ (C u ∈ S ↔ C u ∉ S)) ↦ h.1.ne rfl⟩

@[simp] lemma cutGraph_adj (G : SimpleGraph V) {k : ℕ} (C : V → Fin k) (S : Finset (Fin k))
    (u v : V) : (cutGraph G C S).Adj u v ↔ G.Adj u v ∧ (C u ∈ S ↔ C v ∉ S) := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (C : V → Fin k)
    (S : Finset (Fin k)) : DecidableRel (cutGraph G C S).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (G.Adj u v ∧ (C u ∈ S ↔ C v ∉ S)))

lemma cutGraph_le (G : SimpleGraph V) {k : ℕ} (C : V → Fin k) (S : Finset (Fin k)) :
    cutGraph G C S ≤ G := fun _ _ h ↦ ((cutGraph_adj G C S _ _).1 h).1

lemma cutGraph_isBipartite (G : SimpleGraph V) {k : ℕ} (C : V → Fin k) (S : Finset (Fin k)) :
    (cutGraph G C S).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if C v ∈ S then (0 : Fin 2) else 1) ?_⟩
  intro u v h
  rw [cutGraph_adj] at h
  by_cases hu : C u ∈ S <;> by_cases hv : C v ∈ S <;> simp_all

lemma two_mul_card_edgeFinset [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] :
    2 * #H.edgeFinset = ∑ u, ∑ v, if H.Adj u v then 1 else 0 := by
  rw [← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, sum_boole]
  simp

lemma card_iff_not {k s : ℕ} {a b : Fin k} (hab : a ≠ b) :
    #{S ∈ powersetCard (s + 1) (univ : Finset (Fin k)) | (a ∈ S ↔ b ∉ S)} =
      2 * (k - 2).choose s := by
  have h : ({S ∈ powersetCard (s + 1) (univ : Finset (Fin k)) | (a ∈ S ↔ b ∉ S)} :
      Finset (Finset (Fin k))) =
      {S ∈ powersetCard (s + 1) (univ : Finset (Fin k)) | a ∈ S ∧ b ∉ S} ∪
        {S ∈ powersetCard (s + 1) (univ : Finset (Fin k)) | b ∈ S ∧ a ∉ S} := by
    rw [← filter_or]
    refine filter_congr fun S _ ↦ ?_
    tauto
  rw [h, card_union_of_disjoint, card_mem_not_mem hab, card_mem_not_mem hab.symm, two_mul]
  rw [disjoint_filter]
  intro S _ h1 h2
  exact h1.2 h2.1

/-- (L4) Averaging: some colour set of size `s + 1` cuts at least the average. -/
lemma exists_cut [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (C : G.Coloring (Fin k)) (s : ℕ) (hs : s + 1 < k) :
    ∃ S : Finset (Fin k), 2 * #G.edgeFinset * (k - 2).choose s ≤
      k.choose (s + 1) * #(cutGraph G C S).edgeFinset := by
  set P := powersetCard (s + 1) (univ : Finset (Fin k))
  have hsum : 2 * ∑ S ∈ P, #(cutGraph G C S).edgeFinset =
      2 * (2 * #G.edgeFinset * (k - 2).choose s) := by
    rw [mul_sum]
    simp_rw [two_mul_card_edgeFinset (cutGraph G C _), cutGraph_adj]
    rw [sum_comm]
    refine (sum_congr rfl fun u _ ↦ sum_comm).trans ?_
    have hin : ∀ u v, (∑ S ∈ P, if G.Adj u v ∧ (C u ∈ S ↔ C v ∉ S) then 1 else 0) =
        (if G.Adj u v then 1 else 0) * (2 * (k - 2).choose s) := by
      intro u v
      by_cases h : G.Adj u v
      · simp only [h, true_and, if_true, one_mul]
        rw [sum_boole]
        simpa using card_iff_not (s := s) (C.valid h)
      · simp [h]
    simp_rw [hin, ← sum_mul, two_mul_card_edgeFinset G]
    ring
  have hsum' : ∑ S ∈ P, #(cutGraph G C S).edgeFinset = 2 * #G.edgeFinset * (k - 2).choose s := by
    omega
  have hP : P.Nonempty := powersetCard_nonempty.2 (by simpa using hs.le)
  obtain ⟨S, -, hS⟩ := exists_max_image P (fun S ↦ #(cutGraph G C S).edgeFinset) hP
  refine ⟨S, ?_⟩
  rw [← hsum']
  calc ∑ S ∈ P, #(cutGraph G C S).edgeFinset ≤ ∑ _S ∈ P, #(cutGraph G C S).edgeFinset :=
        sum_le_sum fun T hT ↦ hS T hT
    _ = k.choose (s + 1) * #(cutGraph G C S).edgeFinset := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-- (L5) The real-number estimate. -/
lemma edwards_arith (m k e : ℕ) (hk : 2 ≤ k) (hm : k.choose 2 ≤ m)
    (he : 2 * m * (k - 2).choose (k / 2 - 1) ≤ k.choose (k / 2) * e) :
    (m : ℝ) / 2 + (√(8 * m + 1) - 1) / 8 ≤ e := by
  have hs1 : k / 2 - 1 + 1 = k / 2 := by omega
  have hslt : k / 2 - 1 + 1 < k := by omega
  have hid := choose_identity k (k / 2 - 1) hslt
  rw [hs1] at hid
  have hc : 0 < k.choose (k / 2) := Nat.choose_pos (Nat.div_le_self k 2)
  have h1 : 2 * m * ((k / 2) * (k - k / 2)) ≤ e * (k * (k - 1)) := by
    have : k.choose (k / 2) * (2 * m * ((k / 2) * (k - k / 2))) ≤
        k.choose (k / 2) * (e * (k * (k - 1))) := by
      calc k.choose (k / 2) * (2 * m * ((k / 2) * (k - k / 2)))
          = 2 * m * (k.choose (k / 2) * ((k / 2) * (k - k / 2))) := by ring
        _ = 2 * m * (k * (k - 1) * (k - 2).choose (k / 2 - 1)) := by rw [hid]
        _ = (2 * m * (k - 2).choose (k / 2 - 1)) * (k * (k - 1)) := by ring
        _ ≤ (k.choose (k / 2) * e) * (k * (k - 1)) := Nat.mul_le_mul_right _ he
        _ = k.choose (k / 2) * (e * (k * (k - 1))) := by ring
    exact Nat.le_of_mul_le_mul_left this hc
  have h4 : k * k ≤ 4 * ((k / 2) * (k - k / 2)) + 1 := by
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · have e1 : 2 * q / 2 = q := by omega
      have e2 : 2 * q - q = q := by omega
      rw [e1, e2]; nlinarith
    · have e1 : (2 * q + 1) / 2 = q := by omega
      have e2 : 2 * q + 1 - q = q + 1 := by omega
      rw [e1, e2]; nlinarith
  set t := (k / 2) * (k - k / 2) with ht
  have hm' : (k : ℝ) * (k - 1) ≤ 2 * m := by
    have := (Nat.cast_le (α := ℝ)).2 hm
    rw [Nat.cast_choose_two] at this
    linarith
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h1' : 2 * (m : ℝ) * t ≤ e * (k * (k - 1)) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this
    exact this
  have h4' : (k : ℝ) * k ≤ 4 * t + 1 := by exact_mod_cast h4
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h5 : (m : ℝ) * (k + 1) ≤ 2 * e * k := by
    have h6 : (m : ℝ) * (k + 1) * (k - 1) ≤ 2 * e * k * (k - 1) := by
      nlinarith [mul_le_mul_of_nonneg_left h4' hm0]
    exact le_of_mul_le_mul_right h6 (by linarith)
  set r := √(8 * (m : ℝ) + 1) with hr
  have hr2 : r ^ 2 = 8 * m + 1 := Real.sq_sqrt (by linarith)
  have hr1 : 2 * (k : ℝ) - 1 ≤ r :=
    (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  have h7 : (k : ℝ) * (r - 1) ≤ 4 * m := by
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * (k : ℝ) ≤ r + 1 by linarith)
      (show (0 : ℝ) ≤ r - 1 by linarith)]
  have h8 : (k : ℝ) * ((m : ℝ) / 2 + (r - 1) / 8) ≤ k * e := by nlinarith
  exact le_of_mul_le_mul_left h8 (by linarith)

/-- Edwards' bound, FC's `erdos_127.variants.edwards`: every finite graph with `m` edges has a
bipartite subgraph with at least `m / 2 + (√(8m + 1) - 1) / 8` edges. -/
theorem edwards : type_of% @_root_.Erdos127.erdos_127.variants.edwards.{u} := by
  intro V _ G
  classical
  have := Fintype.ofFinite V
  have hex : ∃ k, G.Colorable k := ⟨Fintype.card V, G.colorable_of_fintype⟩
  obtain ⟨C⟩ : G.Colorable (Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ G.Colorable j := fun j hj ↦ Nat.find_min hex hj
  have hm := choose_two_le G hmin C
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  set k := Nat.find hex
  by_cases hk : 2 ≤ k
  · obtain ⟨S, hS⟩ := exists_cut G C (k / 2 - 1) (by omega)
    refine ⟨cutGraph G C S, cutGraph_le G C S, cutGraph_isBipartite G C S, ?_⟩
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    rw [show k / 2 - 1 + 1 = k / 2 by omega] at hS
    exact edwards_arith _ k _ hk hm hS
  · have hE : G.edgeFinset = ∅ := by
      rw [edgeFinset_eq_empty, ← le_bot_iff]
      intro u v h
      have hne := C.valid h
      have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.2 (by omega)
      exact hne (Subsingleton.elim _ _)
    refine ⟨⊥, bot_le, ⟨Coloring.mk (fun _ ↦ 0) fun h ↦ h.elim⟩, ?_⟩
    simp [hE]

/-- A finite graph with at least `k * (2 * k + 1)` edges has a bipartite subgraph with at least
`k * (k + 1)` edges. -/
theorem exists_bipartite_of_triangular_le [Finite V] (G : SimpleGraph V) (k : ℕ)
    (hm : k * (2 * k + 1) ≤ G.edgeSet.ncard) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ k * (k + 1) ≤ H.edgeSet.ncard := by
  obtain ⟨H, hle, hbip, hH⟩ := edwards G
  refine ⟨H, hle, hbip, ?_⟩
  have hm' : (k : ℝ) * (2 * k + 1) ≤ G.edgeSet.ncard := by exact_mod_cast hm
  have hsqrt : 4 * (k : ℝ) + 1 ≤ √(8 * G.edgeSet.ncard + 1) := by
    apply Real.le_sqrt_of_sq_le
    linarith only [hm']
  exact_mod_cast (by linarith only [hm', hsqrt, hH] : (k : ℝ) * (k + 1) ≤ H.edgeSet.ncard)

end ErdosSwarm.Erdos127Edwards
