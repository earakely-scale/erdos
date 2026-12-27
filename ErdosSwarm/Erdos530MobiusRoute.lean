import ErdosSwarm.Erdos530MobiusShift
import Mathlib.Data.Prod.Lex

/-!
# Erdős #530. Routing an odd-face K₄ subdivision

This formalises the transfer in `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §3.
Lean checks that charging deleted interior vertices to endpoints preserves a surviving
subdivision under odd routing. The six new paths have length at least three and their union
is induced. The counting corollary and the application to the three-by-three grid are also
Lean-checked. The deduction that the host after deletion is not h-perfect and the value of
τ_nhp remain paper proofs. This makes no change to the Sidon subset bound of Phal and Gemini.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

/-- Vertex `i` (`0 ≤ i ≤ 2 * s e + 3`) of the route `e`. -/
def rv {V E : Type*} (src tgt : E → V) (s : E → ℕ) (e : E) (i : ℕ) :
    V ⊕ (Σ e : E, Fin (2 * s e + 2)) :=
  if i = 0 then .inl (src e) else
    if h : i - 1 < 2 * s e + 2 then .inr ⟨e, ⟨i - 1, h⟩⟩ else .inl (tgt e)

/-- The graph consisting of the routes, including any parallel or unused routes. -/
def routed {V E : Type*} (src tgt : E → V) (s : E → ℕ) :
    SimpleGraph (V ⊕ (Σ e : E, Fin (2 * s e + 2))) :=
  .fromRel fun u v => ∃ e, ∃ i ≤ 2 * s e + 2, u = rv src tgt s e i ∧ v = rv src tgt s e (i + 1)

/-- An odd-face subdivision whose paths have length at least three and whose union is induced. -/
def HasInducedOddK4 {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∃ (b : Fin 4 → V) (P : ∀ i j, G.Walk (b i) (b j)), b.Injective ∧
    (∀ i j, i < j → (P i j).IsPath ∧ 3 ≤ (P i j).length ∧ ∀ v ∈ (P i j).support, v ∉ D) ∧
    (∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
      ∀ v ∈ (P i j).support, v ∈ (P i' j').support →
        ∃ l, v = b l ∧ (l = i ∨ l = j) ∧ (l = i' ∨ l = j')) ∧
    (∀ i j i' j', i < j → i' < j' → ∀ u ∈ (P i j).support, ∀ v ∈ (P i' j').support,
      G.Adj u v → ∃ a c, a < c ∧ s(u, v) ∈ (P a c).edges) ∧
    ∀ i j l, i < j → j < l → Odd ((P i j).length + (P j l).length + (P i l).length)

namespace Route

open SimpleGraph

/-- A simple sequence of adjacent vertices gives a path containing every prescribed edge. -/
private theorem chain {W : Type*} {H : SimpleGraph W} (f : ℕ → W) (n : ℕ)
    (hinj : ∀ i j, i < j → j ≤ n → f i ≠ f j)
    (hadj : ∀ i, i < n → H.Adj (f i) (f (i + 1))) (i : ℕ) (hi : i ≤ n) :
    ∃ p : H.Walk (f i) (f n), p.IsPath ∧ p.length = n - i ∧
      (∀ x ∈ p.support, ∃ j, i ≤ j ∧ j ≤ n ∧ x = f j) ∧
      ∀ j, i ≤ j → j < n → s(f j, f (j + 1)) ∈ p.edges := by
  induction h : n - i generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    refine ⟨.nil, .nil, by simp, ?_, by intros; omega⟩
    intro x hx
    exact ⟨i, le_rfl, le_rfl, by simpa using hx⟩
  | succ m ih =>
    have hlt : i < n := by omega
    obtain ⟨p, hp, hl, hv, he⟩ := ih (i + 1) hlt (by omega)
    refine ⟨.cons (hadj i hlt) p, (Walk.cons_isPath_iff _ _).2 ⟨hp, ?_⟩, ?_, ?_, ?_⟩
    · intro hx
      obtain ⟨j, hj, hj', heq⟩ := hv _ hx
      exact hinj i j hj hj' heq
    · rw [Walk.length_cons, hl]
    · intro x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨i, le_rfl, hi, rfl⟩
      obtain ⟨j, hj, hj', heq⟩ := hv _ hx
      exact ⟨j, by omega, hj', heq⟩
    · intro j hj hj'
      rw [Walk.edges_cons, List.mem_cons]
      rcases hj.eq_or_lt with rfl | hlt'
      · exact .inl rfl
      · exact .inr (he j hlt' hj')

variable {V E : Type*} {src tgt : E → V} {s : E → ℕ}

private theorem inside (src tgt : E → V) (s : E → ℕ) (e : E) (i : ℕ)
    (hi : 0 < i) (hi' : i ≤ 2 * s e + 2) :
    rv src tgt s e i = .inr ⟨e, ⟨i - 1, by omega⟩⟩ := by
  simp [rv, hi.ne', show i - 1 < 2 * s e + 2 by omega]

private theorem last (src tgt : E → V) (s : E → ℕ) (e : E) :
    rv src tgt s e (2 * s e + 3) = .inl (tgt e) := by
  simp [rv]

private theorem distinct {e : E} (hne : src e ≠ tgt e)
    (i j : ℕ) (hij : i < j) (hj : j ≤ 2 * s e + 3) :
    rv src tgt s e i ≠ rv src tgt s e j := by
  by_cases hi : i = 0
  · subst i
    rcases hj.eq_or_lt with rfl | h
    · rw [last]
      exact fun h => hne (Sum.inl.inj h)
    · rw [inside src tgt s e j hij (by omega)]
      simp [rv]
  rw [inside src tgt s e i (by omega) (by omega)]
  rcases hj.eq_or_lt with rfl | h
  · rw [last]
    simp
  · rw [inside src tgt s e j (by omega) (by omega)]
    simp
    omega

/-- Along the lifted path, an old vertex lies in the original support `U`.
An interior vertex certifies that both ends lie in `U` and the entire route is used. -/
private structure Tracks (U : V → Prop) {u v : V}
    (p : (routed src tgt s).Walk (.inl u) (.inl v)) : Prop where
  path : p.IsPath
  site : ∀ x, .inl x ∈ p.support → U x
  inner : ∀ e i, .inr ⟨e, i⟩ ∈ p.support → src e ≠ tgt e ∧ U (src e) ∧ U (tgt e) ∧
    ∀ j ≤ 2 * s e + 2, s(rv src tgt s e j, rv src tgt s e (j + 1)) ∈ p.edges

private theorem single (s : E → ℕ) {e : E} (hne : src e ≠ tgt e) :
    ∃ p : (routed src tgt s).Walk (.inl (src e)) (.inl (tgt e)),
      Tracks (fun x => x = src e ∨ x = tgt e) p ∧ p.length = 2 * s e + 3 := by
  have hc := chain (H := routed src tgt s) (rv src tgt s e) (2 * s e + 3) (distinct hne)
    (fun i hi => ⟨distinct hne _ _ (Nat.lt_succ_self i) hi, .inl ⟨e, i, by omega, rfl, rfl⟩⟩)
    0 (Nat.zero_le _)
  rw [show rv src tgt s e 0 = .inl (src e) from rfl, last, Nat.sub_zero] at hc
  obtain ⟨p, hp, hl, hv, he⟩ := hc
  refine ⟨p, ⟨hp, ?_, ?_⟩, hl⟩
  · intro x hx
    obtain ⟨j, _, hj, heq⟩ := hv _ hx
    by_cases hz : j = 0
    · subst j
      exact .inl (Sum.inl.inj heq)
    rcases hj.eq_or_lt with rfl | hj
    · rw [last] at heq
      exact .inr (Sum.inl.inj heq)
    rw [inside src tgt s e j (by omega) (by omega)] at heq
    contradiction
  · intro e' i hi
    obtain ⟨j, _, hj, heq⟩ := hv _ hi
    by_cases hz : j = 0
    · simp [hz, rv] at heq
    rcases hj.eq_or_lt with rfl | hj
    · rw [last] at heq
      contradiction
    rw [inside src tgt s e j (by omega) (by omega)] at heq
    have he' : e' = e := congrArg Sigma.fst (Sum.inr.inj heq)
    subst e'
    exact ⟨hne, .inl rfl, .inr rfl, fun j hj => he j (Nat.zero_le _) (by omega)⟩

private theorem one (src tgt : E → V) (s : E → ℕ) {u v : V} (huv : u ≠ v)
    (h : ∃ e, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u)) :
    ∃ p : (routed src tgt s).Walk (.inl u) (.inl v),
      Tracks (fun x => x = u ∨ x = v) p ∧ 3 ≤ p.length ∧ Odd p.length := by
  rcases h with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨p, hp, hl⟩ := single s huv
    exact ⟨p, hp, by omega, by rw [Nat.odd_iff]; omega⟩
  · obtain ⟨p, hp, hl⟩ := single s huv.symm
    refine ⟨p.reverse, ⟨hp.path.reverse, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      exact (hp.site x (by simpa using hx)).symm
    · intro e' i hi
      obtain ⟨hne, hu, hv, he⟩ := hp.inner e' i (by simpa using hi)
      exact ⟨hne, hu.symm, hv.symm, fun j hj => by simpa using he j hj⟩
    · rw [Walk.length_reverse, hl]
      omega
    · rw [Walk.length_reverse, hl, Nat.odd_iff]
      omega

/-- The first route and the lifted tail can meet only at the joining vertex. -/
private theorem join {u v w : V} {U : V → Prop} {p : (routed src tgt s).Walk (.inl u) (.inl v)}
    {q : (routed src tgt s).Walk (.inl v) (.inl w)}
    (hp : Tracks (fun x => x = u ∨ x = v) p) (hq : Tracks U q) (hu : ¬ U u) (hv : U v) :
    Tracks (fun x => x = u ∨ U x) (p.append q) := by
  have inc : ∀ x : V, x = u ∨ x = v → x = u ∨ U x := by
    rintro x (rfl | rfl)
    · exact .inl rfl
    · exact .inr hv
  have only : ∀ x : V, x = u ∨ x = v → U x → x = v := by
    rintro x (rfl | rfl) hx
    · exact absurd hx hu
    · rfl
  have meet : ∀ x ∈ p.support, x ∈ q.support → x = .inl v := by
    rintro (x | ⟨e, i⟩) hx hx'
    · exact congrArg Sum.inl (only x (hp.site x hx) (hq.site x hx'))
    obtain ⟨hne, ha, hb, _⟩ := hp.inner e i hx
    obtain ⟨_, ha', hb', _⟩ := hq.inner e i hx'
    exact absurd ((only _ ha ha').trans (only _ hb hb').symm) hne
  constructor
  · have hn := hq.path.support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at hn
    rw [Walk.isPath_def, Walk.support_append]
    refine List.Nodup.append hp.path.support_nodup hn.2 fun x hx hx' => hn.1 ?_
    obtain rfl := meet x hx (List.mem_of_mem_tail hx')
    exact hx'
  · intro x hx
    exact ((Walk.mem_support_append_iff _ _).mp hx).elim
      (fun h => inc x (hp.site x h)) (fun h => .inr (hq.site x h))
  · intro e i hi
    rcases (Walk.mem_support_append_iff _ _).mp hi with h | h
    · obtain ⟨hne, ha, hb, he⟩ := hp.inner e i h
      refine ⟨hne, inc _ ha, inc _ hb, fun j hj => ?_⟩
      rw [Walk.edges_append]
      exact List.mem_append_left _ (he j hj)
    · obtain ⟨hne, ha, hb, he⟩ := hq.inner e i h
      refine ⟨hne, .inr ha, .inr hb, fun j hj => ?_⟩
      rw [Walk.edges_append]
      exact List.mem_append_right _ (he j hj)

private theorem liftPath {G : SimpleGraph V} (src tgt : E → V) (s : E → ℕ)
    (hE : ∀ u v, G.Adj u v → ∃ e, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) :
    ∃ q : (routed src tgt s).Walk (.inl u) (.inl v),
      Tracks (fun x => x ∈ p.support) q ∧ q.length % 2 = p.length % 2 ∧
      (u ≠ v → 3 ≤ q.length) := by
  induction p with
  | nil =>
    exact ⟨.nil, ⟨.nil, by simp, by simp⟩, rfl, fun h => absurd rfl h⟩
  | @cons u v w h p ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨r, hr, hl, ho⟩ := one src tgt s h.ne (hE _ _ h)
    obtain ⟨q, hq, hm, _⟩ := ih hp.1
    refine ⟨r.append q, ?_, ?_, ?_⟩
    · simp only [Walk.support_cons, List.mem_cons]
      exact join hr hq hp.2 p.start_mem_support
    · rw [Walk.length_append, Walk.length_cons]
      rw [Nat.odd_iff] at ho
      omega
    · rw [Walk.length_append]
      omega

/-- Every edge touches an interior vertex. Its path therefore contains the edge,
even if the other endpoint was supplied by a different path. -/
private theorem covered {u v u' v' : V} {U U' : V → Prop}
    {p : (routed src tgt s).Walk (.inl u) (.inl v)}
    {q : (routed src tgt s).Walk (.inl u') (.inl v')}
    (hp : Tracks U p) (hq : Tracks U' q) (e : E) (i : ℕ) (hi : i ≤ 2 * s e + 2)
    (hx : rv src tgt s e i ∈ p.support) (hy : rv src tgt s e (i + 1) ∈ q.support) :
    s(rv src tgt s e i, rv src tgt s e (i + 1)) ∈ p.edges ∨
      s(rv src tgt s e i, rv src tgt s e (i + 1)) ∈ q.edges := by
  by_cases hz : i = 0
  · rw [inside src tgt s e (i + 1) (by omega) (by omega)] at hy
    exact .inr ((hq.inner e _ hy).2.2.2 i hi)
  rw [inside src tgt s e i (by omega) hi] at hx
  exact .inl ((hp.inner e _ hx).2.2.2 i hi)

end Route

open Route

/-- Routing preserves a surviving odd-face subdivision and makes its union induced. -/
theorem HasOddK4.route {V E : Type*} {G : SimpleGraph V} {T : Finset V} (src tgt : E → V)
    (s : E → ℕ)
    (hE : ∀ u v, G.Adj u v → ∃ e, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))
    {D : Finset (V ⊕ (Σ e : E, Fin (2 * s e + 2)))} (hD : ∀ v, .inl v ∈ D → v ∈ T)
    (hD' : ∀ e i, .inr ⟨e, i⟩ ∈ D → src e ∈ T ∨ tgt e ∈ T) (h : HasOddK4 G T) :
    HasInducedOddK4 (routed src tgt s) D := by
  obtain ⟨b, P, hb, hp, hd, ho⟩ := h
  have key : ∀ i j, ∃ q : (routed src tgt s).Walk (.inl (b i)) (.inl (b j)),
      i < j → Tracks (fun x => x ∈ (P i j).support) q ∧
        q.length % 2 = (P i j).length % 2 ∧ 3 ≤ q.length := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨q, hq, hm, hl⟩ := liftPath src tgt s hE (P i j) (hp i j hij).1
      exact ⟨q, fun _ => ⟨hq, hm, hl (hb.ne hij.ne)⟩⟩
    · exact ⟨.nil, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨q, _⟩ := liftPath src tgt s hE (P j i) (hp j i hji).1
      exact ⟨q.reverse, fun h => absurd h hji.asymm⟩
  choose Q hQ using key
  refine ⟨fun i => .inl (b i), Q, fun _ _ h => hb (Sum.inl.inj h), ?_, ?_, ?_, ?_⟩
  · intro i j hij
    obtain ⟨hq, _, hl⟩ := hQ i j hij
    refine ⟨hq.path, hl, ?_⟩
    rintro (x | ⟨e, k⟩) hx hxD
    · exact (hp i j hij).2 x (hq.site x hx) (hD x hxD)
    obtain ⟨_, ha, hb', _⟩ := hq.inner e k hx
    exact (hD' e k hxD).elim ((hp i j hij).2 _ ha) ((hp i j hij).2 _ hb')
  · rintro i j i' j' hij hij' hne (x | ⟨e, k⟩) hx hx'
    · obtain ⟨l, rfl, hl⟩ := hd i j i' j' hij hij' hne x
        ((hQ i j hij).1.site x hx) ((hQ i' j' hij').1.site x hx')
      exact ⟨l, rfl, hl⟩
    -- A shared interior would give two different shared branch vertices.
    obtain ⟨hst, ha, hb', _⟩ := (hQ i j hij).1.inner e k hx
    obtain ⟨_, ha', hb'', _⟩ := (hQ i' j' hij').1.inner e k hx'
    obtain ⟨l, hl, hl₁, hl₂⟩ := hd i j i' j' hij hij' hne _ ha ha'
    obtain ⟨m, hm, hm₁, hm₂⟩ := hd i j i' j' hij hij' hne _ hb' hb''
    have hlm : l ≠ m := fun he => hst (by rw [hl, hm, he])
    exfalso
    apply hne
    rw [Prod.mk.injEq]
    omega
  · intro i j i' j' hij hij' x hx y hy hxy
    have hq := (hQ i j hij).1
    have hq' := (hQ i' j' hij').1
    rcases hxy.2 with ⟨e, k, hk, rfl, rfl⟩ | ⟨e, k, hk, rfl, rfl⟩
    · rcases covered hq hq' e k hk hx hy with h | h
      · exact ⟨i, j, hij, h⟩
      · exact ⟨i', j', hij', h⟩
    · rw [Sym2.eq_swap]
      rcases covered hq' hq e k hk hy hx with h | h
      · exact ⟨i', j', hij', h⟩
      · exact ⟨i, j, hij, h⟩
  · intro i j l hij hjl
    have h₁ := (hQ i j hij).2.1
    have h₂ := (hQ j l hjl).2.1
    have h₃ := (hQ i l (hij.trans hjl)).2.1
    have h₄ := ho i j l hij hjl
    rw [Nat.odd_iff] at h₄ ⊢
    omega

/-- Charge each deleted interior vertex to its source, using at most one site per deletion. -/
theorem hasInducedOddK4_of_card_le {V E : Type*} {G : SimpleGraph V} (src tgt : E → V)
    (s : E → ℕ)
    (hE : ∀ u v, G.Adj u v → ∃ e, (src e = u ∧ tgt e = v) ∨ (src e = v ∧ tgt e = u))
    {n : ℕ} (hG : ∀ T : Finset V, T.card ≤ n → HasOddK4 G T)
    (D : Finset (V ⊕ (Σ e : E, Fin (2 * s e + 2)))) (hDn : D.card ≤ n) :
    HasInducedOddK4 (routed src tgt s) D := by
  classical
  refine (hG (D.image (Sum.elim id fun q => src q.1)) (Finset.card_image_le.trans hDn)).route
    src tgt s hE (fun v hv => Finset.mem_image.2 ⟨_, hv, rfl⟩)
    fun e i hi => .inl (Finset.mem_image.2 ⟨_, hi, rfl⟩)

example (s : {e : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) //
      (mob 3).Adj e.1 e.2 ∧ toLex e.1 < toLex e.2} → ℕ) (D) (hD : D.card ≤ 1) :
    HasInducedOddK4 (routed (fun e => e.1.1) (fun e => e.1.2) s) D :=
  hasInducedOddK4_of_card_le (G := mob 3) _ _ s (fun u v h => by
    rcases lt_or_gt_of_ne (show toLex u ≠ toLex v from fun e => h.ne (toLex.injective e)) with l | l
    · exact ⟨⟨(u, v), h, l⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(v, u), h.symm, l⟩, .inr ⟨rfl, rfl⟩⟩) M_three D hD

end ErdosSwarm.Erdos530MobiusGrid
