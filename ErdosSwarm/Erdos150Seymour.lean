import FormalConjectures.ErdosProblems.«150»

/-!
# Erdős Problem 150: Seymour's lower bound and the Erdős–Nešetřil question

Let `c(n)` (FC's `Erdos150.maxMinimalCuts n`) be the largest number of minimal cuts of a graph on
`n` vertices.

* `seymour`: `3 ^ m ≤ c(3m+2)` (FC `erdos_150.variants.seymour`). The graph `P m` on
  `Bool ⊕ (Fin m × Fin 3)` is `m` internally disjoint paths `s - (i,0) - (i,1) - (i,2) - t`.
  For `c : Fin m → Fin 3`, deleting vertex `(i, c i)` from every path is a minimal cut:
  `s` and `t` are separated because the `s` side `inSide c` is closed under edges avoiding the
  cut (`side_closed`). Deleting a proper subset leaves some path whole, and every other vertex
  walks along its own path to `s` or `t` (`reach_s`, `reach_t`). `cut` is injective, and we
  transport along `W m ≃ Fin (3m+2)` with `isMinimalCut_comap`.
* `erdos_nesetril`: `¬ ∀ m, c(3m+2) = 3^m` (FC `erdos_150.variants.erdos_nesetril`). The 5-cycle
  has 5 minimal cuts (its non-adjacent pairs), so `c(5) ≥ 5 ≠ 3`. The kernel checks this through
  the Finset form `isMinimalCut_of_finset`.
* `ncard_le_maxMinimalCuts`: every graph on `Fin n` has at most `c(n)` minimal cuts (the `sSup`
  is bounded by `Nat.card (Set (Fin n))`).
-/

namespace ErdosSwarm.Erdos150

open SimpleGraph

/-- Vertices of Seymour's graph: `inl false` is `s`, `inl true` is `t`, and `inr (i, j)` is the
`j`-th internal vertex of the `i`-th path `s - (i,0) - (i,1) - (i,2) - t`. -/
abbrev W (m : ℕ) := Bool ⊕ (Fin m × Fin 3)

/-- The directed path edges. -/
def r {m : ℕ} : W m → W m → Prop
  | .inl false, .inr (_, j) => j.val = 0
  | .inr (i, j), .inr (i', j') => i = i' ∧ j.val + 1 = j'.val
  | .inr (_, j), .inl true => j.val = 2
  | _, _ => False

/-- `m` internally disjoint paths of length `4` from `s` to `t`. -/
def P (m : ℕ) : SimpleGraph (W m) := SimpleGraph.fromRel r

/-- The cut that removes the vertex at position `c i` of path `i`. -/
def cut {m : ℕ} (c : Fin m → Fin 3) : Set (W m) := Set.range fun i => .inr (i, c i)

/-- The `s` side of `cut c`. -/
def inSide {m : ℕ} (c : Fin m → Fin 3) : W m → Prop
  | .inl b => b = false
  | .inr (i, j) => j.val < (c i).val

theorem mem_cut {m : ℕ} {c : Fin m → Fin 3} {i : Fin m} {j : Fin 3} :
    (.inr (i, j) : W m) ∈ cut c ↔ j = c i := by
  constructor
  · rintro ⟨i', h⟩
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rintro rfl
    exact ⟨i, rfl⟩

theorem inl_notMem_cut {m : ℕ} (c : Fin m → Fin 3) (b : Bool) : (.inl b : W m) ∉ cut c := by
  rintro ⟨i, h⟩
  cases h

theorem side_closed {m : ℕ} (c : Fin m → Fin 3) {a b : W m} (hab : (P m).Adj a b)
    (ha : inSide c a) (hb : b ∉ cut c) : inSide c b := by
  rcases a with (_ | _) | ⟨i, j⟩ <;> rcases b with (_ | _) | ⟨i', j'⟩ <;>
    simp [P, SimpleGraph.fromRel_adj, r, inSide] at hab ha ⊢
  · -- `s` to `(i', 0)`
    rw [mem_cut, Fin.ext_iff] at hb
    omega
  · -- `(i, j)` to `t`
    have := (c i).isLt
    omega
  · rw [mem_cut, Fin.ext_iff] at hb
    rcases hab with ⟨-, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ <;> omega

theorem adj_s {m : ℕ} (i : Fin m) : (P m).Adj (.inl false) (.inr (i, 0)) := by
  simp [P, SimpleGraph.fromRel_adj, r]

theorem adj_t {m : ℕ} (i : Fin m) : (P m).Adj (.inr (i, 2)) (.inl true) := by
  simp [P, SimpleGraph.fromRel_adj, r]

theorem adj_mid {m : ℕ} (i : Fin m) (j j' : Fin 3) (h : j.val + 1 = j'.val) :
    (P m).Adj (.inr (i, j)) (.inr (i, j')) := by
  simp only [P, SimpleGraph.fromRel_adj, r, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
  refine ⟨fun h' => ?_, Or.inl h⟩
  rw [h'] at h
  omega

theorem reach {m : ℕ} {S : Set (W m)} {u v : W m} (hu : u ∈ Sᶜ) (hv : v ∈ Sᶜ)
    (h : (P m).Adj u v) : ((P m).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  (show ((P m).induce Sᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h).reachable

/-- Walk back along path `i` to `s`. -/
theorem reach_s {m : ℕ} {S : Set (W m)} (hs : (.inl false : W m) ∈ Sᶜ) (i : Fin m) (j : Fin 3)
    (h : ∀ j' : Fin 3, j' ≤ j → (.inr (i, j') : W m) ∈ Sᶜ) :
    ((P m).induce Sᶜ).Reachable ⟨.inr (i, j), h j le_rfl⟩ ⟨.inl false, hs⟩ := by
  have h0 := h 0 (Fin.zero_le _)
  have r0 : ((P m).induce Sᶜ).Reachable ⟨.inr (i, 0), h0⟩ ⟨.inl false, hs⟩ :=
    (reach hs h0 (adj_s i)).symm
  fin_cases j
  · exact r0
  · have h1 := h 1 le_rfl
    exact (reach h0 h1 (adj_mid i 0 1 rfl)).symm.trans r0
  · have h1 := h 1 (by decide)
    have h2 := h 2 le_rfl
    exact (reach h1 h2 (adj_mid i 1 2 rfl)).symm.trans
      ((reach h0 h1 (adj_mid i 0 1 rfl)).symm.trans r0)

/-- Walk forward along path `i` to `t`. -/
theorem reach_t {m : ℕ} {S : Set (W m)} (ht : (.inl true : W m) ∈ Sᶜ) (i : Fin m) (j : Fin 3)
    (h : ∀ j' : Fin 3, j ≤ j' → (.inr (i, j') : W m) ∈ Sᶜ) :
    ((P m).induce Sᶜ).Reachable ⟨.inr (i, j), h j le_rfl⟩ ⟨.inl true, ht⟩ := by
  have h2 := h 2 (Fin.le_last _)
  have r2 : ((P m).induce Sᶜ).Reachable ⟨.inr (i, 2), h2⟩ ⟨.inl true, ht⟩ :=
    reach h2 ht (adj_t i)
  fin_cases j
  · have h0 := h 0 le_rfl
    have h1 := h 1 (by decide)
    exact (reach h0 h1 (adj_mid i 0 1 rfl)).trans ((reach h1 h2 (adj_mid i 1 2 rfl)).trans r2)
  · have h1 := h 1 le_rfl
    exact (reach h1 h2 (adj_mid i 1 2 rfl)).trans r2
  · exact r2

theorem isMinimalCut_cut {m : ℕ} (c : Fin m → Fin 3) :
    _root_.Erdos150.IsMinimalCut (P m) (cut c) := by
  refine ⟨fun hpre => ?_, fun S hS => ?_⟩
  · -- `s` and `t` are separated: the `s` side is closed under edges avoiding the cut
    have hs : (.inl false : W m) ∈ (cut c)ᶜ := inl_notMem_cut c false
    have ht : (.inl true : W m) ∈ (cut c)ᶜ := inl_notMem_cut c true
    have hr := hpre ⟨_, hs⟩ ⟨_, ht⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    have key : ∀ y : ↥(cut c)ᶜ,
        Relation.ReflTransGen ((P m).induce (cut c)ᶜ).Adj ⟨_, hs⟩ y → inSide c y.1 := by
      intro y hy
      induction hy with
      | refl => rfl
      | @tail b' c' _ hab ih => exact side_closed c hab ih c'.2
    exact absurd (key _ hr) (by simp [inSide])
  · -- removing a proper subset of the cut leaves the graph connected
    obtain ⟨hST, hne⟩ := hS
    obtain ⟨x, hxT, hxS⟩ := Set.not_subset.1 hne
    obtain ⟨i₀, rfl⟩ := hxT
    have hSc : ∀ y, y ∉ cut c → y ∈ Sᶜ := fun y hy hyS => hy (hST hyS)
    have hs : (.inl false : W m) ∈ Sᶜ := hSc _ (inl_notMem_cut c false)
    have ht : (.inl true : W m) ∈ Sᶜ := hSc _ (inl_notMem_cut c true)
    -- path `i₀` survives entirely
    have hpath : ∀ j : Fin 3, (.inr (i₀, j) : W m) ∈ Sᶜ := by
      intro j
      by_cases hj : j = c i₀
      · subst hj
        exact hxS
      · exact hSc _ (by rw [mem_cut]; exact hj)
    have rts : ((P m).induce Sᶜ).Reachable ⟨_, ht⟩ ⟨_, hs⟩ :=
      (reach_t ht i₀ 2 fun j' _ => hpath j').symm.trans (reach_s hs i₀ 2 fun j' _ => hpath j')
    have toS : ∀ y : ↥Sᶜ, ((P m).induce Sᶜ).Reachable y ⟨_, hs⟩ := by
      rintro ⟨(_ | _) | ⟨i, j⟩, hy⟩
      · rfl
      · exact rts
      · by_cases hj : j.val ≤ (c i).val
        · have hall : ∀ j' : Fin 3, j' ≤ j → (.inr (i, j') : W m) ∈ Sᶜ := by
            intro j' hj'
            by_cases he : j' = j
            · subst he
              exact hy
            · refine hSc _ ?_
              rw [mem_cut, Fin.ext_iff]
              have : j'.val < j.val := lt_of_le_of_ne hj' (fun h => he (Fin.ext h))
              omega
          exact reach_s hs i j hall
        · have hall : ∀ j' : Fin 3, j ≤ j' → (.inr (i, j') : W m) ∈ Sᶜ := by
            intro j' hj'
            refine hSc _ ?_
            rw [mem_cut, Fin.ext_iff]
            have : j.val ≤ j'.val := hj'
            omega
          exact (reach_t ht i j hall).trans rts
    intro u v
    exact (toS u).trans (toS v).symm


theorem cut_injective {m : ℕ} : Function.Injective (cut (m := m)) := by
  intro c c' h
  funext i
  have : (.inr (i, c i) : W m) ∈ cut c' := h ▸ (mem_cut.2 rfl)
  exact mem_cut.1 this

/- ### Transport along an equivalence of vertex types -/

/-- Removing `e ⁻¹' S` from `H.comap e` is isomorphic to removing `S` from `H`. -/
def isoInduceComap {V V' : Type*} (e : V ≃ V') (H : SimpleGraph V') (S : Set V') :
    (H.comap e).induce (e ⁻¹' S)ᶜ ≃g H.induce Sᶜ where
  toEquiv := e.subtypeEquiv fun _ => Iff.rfl
  map_rel_iff' := Iff.rfl

theorem isMinimalCut_comap {V V' : Type*} (e : V ≃ V') {H : SimpleGraph V'} {T : Set V'}
    (hT : _root_.Erdos150.IsMinimalCut H T) :
    _root_.Erdos150.IsMinimalCut (H.comap e) (e ⁻¹' T) := by
  refine ⟨fun h => hT.1 ((isoInduceComap e H T).preconnected_iff.1 h), fun S hS => ?_⟩
  have hS' : e.symm ⁻¹' S ⊂ T := by
    refine ⟨fun x hx => ?_, fun hTS => hS.2 fun x hx => ?_⟩
    · have := hS.1 hx
      simpa using this
    · have := hTS (show e x ∈ T from hx)
      simpa using this
  have := (isoInduceComap e H (e.symm ⁻¹' S)).preconnected_iff.2 (hT.2 _ hS')
  rwa [Equiv.preimage_symm_preimage] at this

/- ### Every graph on `Fin n` has at most `maxMinimalCuts n` minimal cuts -/

theorem ncard_le_maxMinimalCuts {n : ℕ} (G : SimpleGraph (Fin n)) :
    {T : Set (Fin n) | _root_.Erdos150.IsMinimalCut G T}.ncard ≤
      _root_.Erdos150.maxMinimalCuts n := by
  refine le_csSup ⟨Nat.card (Set (Fin n)), ?_⟩ ⟨G, rfl⟩
  rintro k ⟨G', rfl⟩
  exact Set.ncard_le_card _

/- ### Seymour's lower bound -/

theorem card_W (m : ℕ) : Fintype.card (W m) = 3 * m + 2 := by
  simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin]
  ring

theorem seymour (m : ℕ) : 3 ^ m ≤ _root_.Erdos150.maxMinimalCuts (3 * m + 2) := by
  let e : W m ≃ Fin (3 * m + 2) := Fintype.equivFinOfCardEq (card_W m)
  let G : SimpleGraph (Fin (3 * m + 2)) := (P m).comap e.symm
  let f : (Fin m → Fin 3) → Set (Fin (3 * m + 2)) := fun c => e.symm ⁻¹' cut c
  have hf : Function.Injective f :=
    e.symm.surjective.preimage_injective.comp cut_injective
  have hsub : Set.range f ⊆ {T | _root_.Erdos150.IsMinimalCut G T} := by
    rintro _ ⟨c, rfl⟩
    exact isMinimalCut_comap e.symm (isMinimalCut_cut c)
  calc 3 ^ m = (Set.range f).ncard := by
        rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin]
    _ ≤ {T | _root_.Erdos150.IsMinimalCut G T}.ncard := Set.ncard_le_ncard hsub
    _ ≤ _ := ncard_le_maxMinimalCuts G

/- ### The Erdős–Nešetřil question fails at `m = 1`: the 5-cycle has 5 minimal cuts -/

/-- A Finset form of `IsMinimalCut`, which the kernel can decide on small graphs. -/
theorem isMinimalCut_of_finset {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (h1 : ¬ (G.induce ((T : Set (Fin n))ᶜ)).Preconnected)
    (h2 : ∀ S ∈ T.powerset, S ≠ T → (G.induce ((S : Set (Fin n))ᶜ)).Preconnected) :
    _root_.Erdos150.IsMinimalCut G T := by
  refine ⟨h1, fun S hS => ?_⟩
  have hfin : S.Finite := T.finite_toSet.subset hS.1
  have hST : hfin.toFinset ⊆ T := by
    intro x hx
    exact hS.1 ((Set.Finite.mem_toFinset hfin).1 hx)
  have hne : hfin.toFinset ≠ T := by
    intro h
    apply hS.2
    rw [← h, Set.Finite.coe_toFinset]
  have := h2 _ (Finset.mem_powerset.2 hST) hne
  rwa [Set.Finite.coe_toFinset] at this

/-- The five pairs of non-adjacent vertices of the 5-cycle. -/
def c5Cuts : Finset (Finset (Fin 5)) := {{0, 2}, {1, 3}, {2, 4}, {0, 3}, {1, 4}}

theorem c5Cuts_card : c5Cuts.card = 5 := by decide

theorem c5Cuts_spec : ∀ T ∈ c5Cuts,
    ¬ ((cycleGraph 5).induce ((T : Set (Fin 5))ᶜ)).Preconnected ∧
      ∀ S ∈ T.powerset, S ≠ T → ((cycleGraph 5).induce ((S : Set (Fin 5))ᶜ)).Preconnected := by
  decide +kernel

theorem five_le_ncard_c5 :
    5 ≤ {T : Set (Fin 5) | _root_.Erdos150.IsMinimalCut (cycleGraph 5) T}.ncard := by
  have hsub : (fun T : Finset (Fin 5) => (T : Set (Fin 5))) '' (c5Cuts : Set (Finset (Fin 5))) ⊆
      {T : Set (Fin 5) | _root_.Erdos150.IsMinimalCut (cycleGraph 5) T} := by
    rintro _ ⟨T, hT, rfl⟩
    exact isMinimalCut_of_finset _ T (c5Cuts_spec T hT).1 (c5Cuts_spec T hT).2
  calc 5 = ((fun T : Finset (Fin 5) => (T : Set (Fin 5))) ''
        (c5Cuts : Set (Finset (Fin 5)))).ncard := by
        rw [Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset,
          c5Cuts_card]
    _ ≤ _ := Set.ncard_le_ncard hsub

theorem five_le_maxMinimalCuts : 5 ≤ _root_.Erdos150.maxMinimalCuts 5 :=
  five_le_ncard_c5.trans (ncard_le_maxMinimalCuts _)

theorem erdos_nesetril : ¬ ∀ m : ℕ, _root_.Erdos150.maxMinimalCuts (3 * m + 2) = 3 ^ m := by
  intro h
  have h1 := h 1
  have h5 := five_le_maxMinimalCuts
  norm_num at h1
  omega

end ErdosSwarm.Erdos150
