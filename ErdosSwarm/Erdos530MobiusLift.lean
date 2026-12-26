import ErdosSwarm.Erdos530MobiusGrid

/-!
# Erdős #530: lifting odd-face `K₄` subdivisions, and Lemma R of MOBTERM_TAU8

A Lean step towards Theorem (M) of `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md`, formalising the
paper proof in `MOBTERM_TAU8.md` §1 of the same folder.

**Lean-checked here:**

* `HasOddK4.lift`, for arbitrary graphs: if the edges of `G'` become paths of `G` that meet only in images of common
  ends, with lengths `1 + s u + s v` modulo 2, then an odd-face `K₄` subdivision of `G'` avoiding `T'` gives one of `G`
  avoiding `T`. The `s` terms cancel around each face, so single paths may have even length;
* `lemmaR`, for all odd `k` and `k'`: keeping mirror-closed rows `ρ` and any columns `γ` lifts such a subdivision from
  `M(k',k')` to `M(k,k)`, when `T'` covers `T` in the sense of `Covers`.

**Not proved here:** Theorem (M) is not yet formalised; the two uses of Lemma R in MOBTERM_TAU9 §1 and the induction
are still missing. This module changes no bound on Sidon subsets, so the bounds known for Erdős #530 are the same as
before.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

section Lift

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

/-- Two paths that share only the vertex where they are joined. -/
theorem HasPath.trans {a b c : V} {m n : ℕ} {S S' : V → Prop} (h : HasPath G a b m S) (h' : HasPath G b c n S')
    (hd : ∀ v, S v → S' v → v = b) : HasPath G a c (m + n) fun v => S v ∨ S' v := by
  obtain ⟨p, hp, rfl, hs⟩ := h
  obtain ⟨q, hq, rfl, hs'⟩ := h'
  have hq' := hq.support_nodup
  rw [← SimpleGraph.Walk.cons_tail_support, List.nodup_cons] at hq'
  refine ⟨p.append q, ?_, by simp, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    refine List.Nodup.append hp.support_nodup hq'.2 fun v hv hv' => hq'.1 ?_
    obtain rfl := hd v (hs v hv) (hs' v (List.mem_of_mem_tail hv'))
    exact hv'
  · intro v hv
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
    exact hv.imp (hs v) fun h => hs' v (List.mem_of_mem_tail h)

/-- Replacing every edge of a nontrivial path of `G'` by its path in `G`. -/
theorem hasPath_lift (φ : W → V) (s : W → ℕ) (Q : W → W → V → Prop)
    (hP : ∀ u v, G'.Adj u v → ∃ n, HasPath G (φ u) (φ v) n (Q u v) ∧ Even (n + 1 + s u + s v))
    (hQ : ∀ u v u' v', G'.Adj u v → G'.Adj u' v' → s(u, v) ≠ s(u', v') → ∀ x, Q u v x → Q u' v' x →
      ∃ w, x = φ w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v'))
    {u v : W} (p : G'.Walk u v) (hp : p.IsPath) (h0 : u ≠ v) :
    ∃ n, HasPath G (φ u) (φ v) n (fun x => ∃ d ∈ p.darts, Q d.fst d.snd x) ∧
      Even (n + p.length + s u + s v) := by
  induction p with
  | nil => exact absurd rfl h0
  | @cons u w v e p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨n, hn, hs⟩ := hP u w e
    by_cases hw : w = v
    · subst hw
      obtain rfl : p = .nil := SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hp.1)
      exact ⟨n, hn.mono fun x hx => ⟨⟨(u, w), e⟩, by simp, hx⟩, by simpa using hs⟩
    · obtain ⟨m, hm, hs'⟩ := ih hp.1 hw
      refine ⟨n + m, (hn.trans hm ?_).mono ?_, ?_⟩
      · rintro x hx ⟨d, hd, hx'⟩
        have h1 := p.dart_fst_mem_support_of_mem_darts hd
        have h2 := p.dart_snd_mem_support_of_mem_darts hd
        obtain ⟨z, rfl, rfl | rfl, hz⟩ := hQ u w d.fst d.snd e d.adj (by
          intro he
          have hu : u ∈ s(d.fst, d.snd) := he ▸ Sym2.mem_mk_left u w
          rcases Sym2.mem_iff.1 hu with h | h
          · exact hp.2 (h ▸ h1)
          · exact hp.2 (h ▸ h2)) x hx hx'
        · rcases hz with h | h
          · exact absurd (h ▸ h1) hp.2
          · exact absurd (h ▸ h2) hp.2
        · rfl
      · rintro x (hx | ⟨d, hd, hx⟩)
        · exact ⟨⟨(u, w), e⟩, by simp, hx⟩
        · exact ⟨d, by simp [hd], hx⟩
      · rw [SimpleGraph.Walk.length_cons]
        rw [Nat.even_iff] at *
        omega

/-- **Lifting.** Let every edge `uv` of `G'` have a path in `G` from `φ u` to `φ v`, inside `Q u v`, such that the
paths of two different edges meet only in images of common ends, and let the path lengths be `1 + s u + s v` modulo 2
for some `s`. Then an odd-face `K₄` subdivision of `G'` avoiding `T'` gives one of `G` avoiding `T`, as soon as the
path of every edge with both ends outside `T'` avoids `T`. -/
theorem HasOddK4.lift {T : Finset V} {T' : Finset W}
    (φ : W → V) (s : W → ℕ) (Q : W → W → V → Prop) (hφ : φ.Injective)
    (hP : ∀ u v, G'.Adj u v → ∃ n, HasPath G (φ u) (φ v) n (Q u v) ∧ Even (n + 1 + s u + s v))
    (hQ : ∀ u v u' v', G'.Adj u v → G'.Adj u' v' → s(u, v) ≠ s(u', v') → ∀ x, Q u v x → Q u' v' x →
      ∃ w, x = φ w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v'))
    (hT : ∀ u v, G'.Adj u v → u ∉ T' → v ∉ T' → ∀ x, Q u v x → x ∉ T)
    (h : HasOddK4 G' T') : HasOddK4 G T := by
  obtain ⟨b, P, hb, hp, hd, ho⟩ := h
  have key : ∀ i j, ∃ n, i < j → HasPath G (φ (b i)) (φ (b j)) n
      (fun x => ∃ d ∈ (P i j).darts, Q d.fst d.snd x) ∧ Even (n + (P i j).length + s (b i) + s (b j)) := by
    intro i j
    by_cases h : i < j
    · exact (hasPath_lift φ s Q hP hQ (P i j) (hp i j h).1 (hb.ne h.ne)).imp fun _ h _ => h
    · exact ⟨0, fun h' => absurd h' h⟩
  choose n hn using key
  refine hasOddK4_of_hasPath (fun i => φ (b i)) n (fun i j x => ∃ d ∈ (P i j).darts, Q d.fst d.snd x)
    (hφ.comp hb) (fun i j h => (hn i j h).1) ?_ ?_ ?_
  · rintro i j h x ⟨d, hdm, hx⟩
    exact hT _ _ d.adj ((hp i j h).2 _ ((P i j).dart_fst_mem_support_of_mem_darts hdm))
      ((hp i j h).2 _ ((P i j).dart_snd_mem_support_of_mem_darts hdm)) x hx
  · rintro i j i' j' h h' hne x ⟨d, hdm, hx⟩ ⟨d', hdm', hx'⟩
    have m1 := (P i j).dart_fst_mem_support_of_mem_darts hdm
    have m2 := (P i j).dart_snd_mem_support_of_mem_darts hdm
    have m1' := (P i' j').dart_fst_mem_support_of_mem_darts hdm'
    have m2' := (P i' j').dart_snd_mem_support_of_mem_darts hdm'
    have hdd := hd i j i' j' h h' hne
    by_cases he : s(d.fst, d.snd) = s(d'.fst, d'.snd)
    · exfalso
      have m3 : d.fst ∈ (P i' j').support := by
        rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_left d.fst d.snd) with e | e <;> rw [e] <;> assumption
      have m4 : d.snd ∈ (P i' j').support := by
        rcases Sym2.mem_iff.1 (he ▸ Sym2.mem_mk_right d.fst d.snd) with e | e <;> rw [e] <;> assumption
      obtain ⟨l, hl, hl1, hl2⟩ := hdd _ m1 m3
      obtain ⟨l', hl', hl1', hl2'⟩ := hdd _ m2 m4
      have hll : l ≠ l' := fun e => d.adj.ne (by rw [hl, hl', e])
      apply hne
      rw [Prod.mk.injEq]
      omega
    · obtain ⟨w, rfl, hw, hw'⟩ := hQ _ _ _ _ d.adj d'.adj he x hx hx'
      obtain ⟨l, rfl, hl⟩ := hdd w (by rcases hw with rfl | rfl <;> assumption)
        (by rcases hw' with rfl | rfl <;> assumption)
      exact ⟨l, rfl, hl⟩
  · intro i j l h h'
    have h1 := (hn i j h).2
    have h2 := (hn j l h').2
    have h3 := (hn i l (h.trans h')).2
    have h4 := ho i j l h h'
    rw [Nat.even_iff] at h1 h2 h3
    rw [Nat.odd_iff] at *
    omega

end Lift

/-! ### Lemma R -/

variable {k k' : ℕ}

/-- `hasPath_row_clos` also for the middle row, whose two ends are joined by a closure edge, if `y < x`. -/
theorem hasPath_row_clos_of_lt {r r' : Fin k} (hm : r.val + r'.val + 1 = k) {x y : Fin k} (hxy : y < x) :
    HasPath (mob k) (r, x) (r', y) (k - x.val + y.val) fun v =>
      (v.1.val = r.val ∧ x.val ≤ v.2.val) ∨ (v.1.val = r'.val ∧ v.2.val ≤ y.val) := by
  have hx := x.isLt
  rw [Fin.lt_def] at hxy
  have := (hasPath_row r (x := x) (y := ⟨k - 1, by omega⟩) (by rw [Fin.le_def]; simp only; omega)).join
    (adj_clos (by omega) (q := (r', ⟨0, by omega⟩)) ⟨by simp only; omega, rfl, hm⟩)
    (hasPath_row r' (y := y) (by rw [Fin.le_def]; simp)) (by intro v; simp only; omega)
  simp only at this
  rw [show k - 1 - x.val + 1 + (y.val - 0) = k - x.val + y.val by omega] at this
  exact this.mono fun v hv => by omega

/-- The sites of `M(k,k)` on the path that replaces the edge from `p` to `q` of `M(k',k')`, when the rows `ρ` and the
columns `γ` are kept; empty unless the edge goes right, down, or from the last column to the first. -/
def seg (ρ γ : Fin k' → Fin k) (p q : Fin k' × Fin k') (x : Fin k × Fin k) : Prop :=
  (p.1.val = q.1.val ∧ p.2.val + 1 = q.2.val ∧
    x.1.val = (ρ p.1).val ∧ (γ p.2).val ≤ x.2.val ∧ x.2.val ≤ (γ q.2).val) ∨
  (p.2.val = q.2.val ∧ p.1.val + 1 = q.1.val ∧
    x.2.val = (γ p.2).val ∧ (ρ p.1).val ≤ x.1.val ∧ x.1.val ≤ (ρ q.1).val) ∨
  (p.2.val + 1 = k' ∧ q.2.val = 0 ∧ p.1.val + q.1.val + 1 = k' ∧
    ((x.1.val = (ρ p.1).val ∧ (γ p.2).val ≤ x.2.val) ∨ (x.1.val = (ρ q.1).val ∧ x.2.val ≤ (γ q.2).val)))

/-- `T'` has an end of every edge of `M(k',k')` whose path in `M(k,k)`, with the rows `ρ` and the columns `γ` kept,
is hit by `T`. The clauses are for the kept sites, the row segments, the column segments, and the two halves of the
closure paths. -/
def Covers (ρ γ : Fin k' → Fin k) (T : Finset (Fin k × Fin k)) (T' : Finset (Fin k' × Fin k')) : Prop :=
  (∀ i a, (ρ i, γ a) ∈ T → (i, a) ∈ T') ∧
  (∀ i a a', a.val + 1 = a'.val → ∀ c, γ a < c → c < γ a' → (ρ i, c) ∈ T → (i, a) ∈ T' ∨ (i, a') ∈ T') ∧
  (∀ i i' a, i.val + 1 = i'.val → ∀ r, ρ i < r → r < ρ i' → (r, γ a) ∈ T → (i, a) ∈ T' ∨ (i', a) ∈ T') ∧
  (∀ i a a', a.val + 1 = k' → a'.val = 0 → ∀ c, γ a < c → (ρ i, c) ∈ T → (i, a) ∈ T' ∨ (i.rev, a') ∈ T') ∧
  (∀ i a a', a.val + 1 = k' → a'.val = 0 → ∀ c, c < γ a' → ((ρ i).rev, c) ∈ T → (i, a) ∈ T' ∨ (i.rev, a') ∈ T')

/-- A strictly increasing map between `Fin`s, as an alternative that `omega` can use. -/
theorem tri {ρ : Fin k' → Fin k} (hρ : StrictMono ρ) (i j : Fin k') :
    (i.val < j.val ∧ (ρ i).val < (ρ j).val) ∨ (i.val = j.val ∧ (ρ i).val = (ρ j).val) ∨
      (j.val < i.val ∧ (ρ j).val < (ρ i).val) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inl ⟨h, hρ h⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨h, hρ h⟩)

set_option maxHeartbeats 600000 in
-- Sixteen pairs of path pieces, each closed by `omega`.
/-- Two different edges have paths that meet only in the image of a common end. -/
theorem seg_inter {ρ γ : Fin k' → Fin k} (hρ : StrictMono ρ) (hγ : StrictMono γ)
    {p q p' q' : Fin k' × Fin k'} (h2 : 1 < k') (hne : ¬ (p = p' ∧ q = q')) {x : Fin k × Fin k}
    (h : seg ρ γ p q x) (h' : seg ρ γ p' q' x) :
    ∃ w, x = (ρ w.1, γ w.2) ∧ (w = p ∨ w = q) ∧ (w = p' ∨ w = q') := by
  suffices H : (x = (ρ p.1, γ p.2) ∧ (p = p' ∨ p = q')) ∨ (x = (ρ q.1, γ q.2) ∧ (q = p' ∨ q = q')) by
    rcases H with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨p, h, .inl rfl, h'⟩
    · exact ⟨q, h, .inr rfl, h'⟩
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨p1', p2'⟩ := p'
  obtain ⟨q1', q2'⟩ := q'
  obtain ⟨x1, x2⟩ := x
  simp only [Prod.mk.injEq] at hne
  simp only [Prod.mk.injEq, Fin.ext_iff]
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨h, h0, h1, h3 | h3⟩ <;>
    rcases h' with ⟨e', h'⟩ | ⟨e', h'⟩ | ⟨h', h0', h1', h3' | h3'⟩ <;>
    simp only at * <;> (try obtain rfl := Fin.ext e) <;> (try obtain rfl := Fin.ext e') <;>
    simp only [Fin.ext_iff] at hne
  · have := tri hρ p1 p1'
    have := tri hγ p2 p2'
    have := tri hγ p2 q2'
    have := tri hγ q2 p2'
    omega
  · have := tri hρ p1 p1'
    have := tri hρ p1 q1'
    have := tri hγ p2 p2'
    have := tri hγ q2 p2'
    omega
  · have := tri hρ p1 p1'
    have := tri hγ p2 p2'
    have := tri hγ q2 p2'
    omega
  · have := tri hρ p1 q1'
    have := tri hγ p2 q2'
    have := tri hγ q2 q2'
    omega
  · have := tri hρ p1 p1'
    have := tri hρ q1 p1'
    have := tri hγ p2 p2'
    have := tri hγ p2 q2'
    omega
  · have := tri hρ p1 p1'
    have := tri hρ p1 q1'
    have := tri hρ q1 p1'
    have := tri hγ p2 p2'
    omega
  · have := tri hρ p1 p1'
    have := tri hρ q1 p1'
    have := tri hγ p2 p2'
    omega
  · have := tri hρ p1 q1'
    have := tri hρ q1 q1'
    have := tri hγ p2 q2'
    omega
  · have := tri hρ p1 p1'
    have := tri hγ p2 p2'
    have := tri hγ p2 q2'
    omega
  · have := tri hρ p1 p1'
    have := tri hρ p1 q1'
    have := tri hγ p2 p2'
    omega
  · have := tri hρ p1 p1'
    omega
  · have := tri hγ p2 q2'
    omega
  · have := tri hρ q1 p1'
    have := tri hγ q2 p2'
    have := tri hγ q2 q2'
    omega
  · have := tri hρ q1 p1'
    have := tri hρ q1 q1'
    have := tri hγ q2 p2'
    omega
  · have := tri hγ q2 p2'
    omega
  · have := tri hρ q1 q1'
    omega

/-- The path of an edge with both ends outside `T'` avoids `T`. -/
theorem seg_free {ρ γ : Fin k' → Fin k} (hm : ∀ i, ρ i.rev = (ρ i).rev) {T : Finset (Fin k × Fin k)}
    {T' : Finset (Fin k' × Fin k')} (hT : Covers ρ γ T T') {p q : Fin k' × Fin k'} (hp : p ∉ T') (hq : q ∉ T')
    {x : Fin k × Fin k} (h : seg ρ γ p q x) : x ∉ T := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := hT
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  obtain ⟨x1, x2⟩ := x
  intro hx
  rcases h with ⟨e, h, e1, l, l'⟩ | ⟨e, h, e1, l, l'⟩ | ⟨h, h0, e, ⟨e1, l⟩ | ⟨e1, l⟩⟩ <;> simp only at e h e1 l
  · obtain rfl := Fin.ext e
    obtain rfl := Fin.ext e1
    rcases l.eq_or_lt with l | l
    · obtain rfl := Fin.ext l
      exact hp (c1 _ _ hx)
    rcases l'.eq_or_lt with l' | l'
    · obtain rfl := Fin.ext l'
      exact hq (c1 _ _ hx)
    exact (c2 _ _ _ h _ l l' hx).elim hp hq
  · obtain rfl := Fin.ext e
    obtain rfl := Fin.ext e1
    rcases l.eq_or_lt with l | l
    · obtain rfl := Fin.ext l
      exact hp (c1 _ _ hx)
    rcases l'.eq_or_lt with l' | l'
    · obtain rfl := Fin.ext l'
      exact hq (c1 _ _ hx)
    exact (c3 _ _ _ h _ l l' hx).elim hp hq
  all_goals
    obtain rfl : q1 = p1.rev := Fin.ext (by rw [Fin.val_rev]; omega)
    obtain rfl := Fin.ext e1
    rcases l.eq_or_lt with l | l
    · obtain rfl := Fin.ext l
      first | exact hp (c1 _ _ hx) | exact hq (c1 _ _ hx)
  · exact (c4 _ _ _ h h0 _ l hx).elim hp hq
  · exact (c5 _ _ _ h h0 _ l (hm p1 ▸ hx)).elim hp hq

/-- The path of an edge, with its length modulo 2. -/
theorem hasPath_seg (hk : Odd k) (hk' : Odd k') {ρ γ : Fin k' → Fin k} (hρ : StrictMono ρ) (hγ : StrictMono γ)
    (hm : ∀ i, ρ i.rev = (ρ i).rev) (h2 : 1 < k') {p q : Fin k' × Fin k'}
    (h : (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) ∨ clos k' p q) :
    ∃ n, HasPath (mob k) (ρ p.1, γ p.2) (ρ q.1, γ q.2) n (seg ρ γ p q) ∧
      Even (n + 1 + ((ρ p.1).val + (γ p.2).val + p.1.val + p.2.val) +
        ((ρ q.1).val + (γ q.2).val + q.1.val + q.2.val)) := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have a := tri hρ p1 q1
  have b := tri hγ p2 q2
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨h, h0, e⟩ <;> simp only at e h
  · subst e
    refine ⟨_, (hasPath_row (ρ p1) (x := γ p2) (y := γ q2) (by rw [Fin.le_def]; omega)).mono
      fun v hv => .inl ⟨rfl, h, hv⟩, ?_⟩
    rw [Nat.even_iff]
    simp only
    omega
  · subst e
    refine ⟨_, (hasPath_col (γ p2) (x := ρ p1) (y := ρ q1) (by rw [Fin.le_def]; omega)).mono
      fun v hv => .inr (.inl ⟨rfl, h, hv⟩), ?_⟩
    rw [Nat.even_iff]
    simp only
    omega
  · simp only at h0
    obtain rfl : q1 = p1.rev := Fin.ext (by rw [Fin.val_rev]; omega)
    have hr : (ρ p1).val + (ρ p1.rev).val + 1 = k := by
      rw [hm, Fin.val_rev]
      omega
    refine ⟨_, (hasPath_row_clos_of_lt hr (x := γ p2) (y := γ q2) (by rw [Fin.lt_def]; omega)).mono
      fun v hv => .inr (.inr ⟨h, h0, e, hv⟩), ?_⟩
    rw [Nat.odd_iff] at hk hk'
    rw [Nat.even_iff]
    have := (γ p2).isLt
    simp only
    omega

/-- **Lemma R** (MOBTERM_TAU8 §1). Keep the rows `ρ`, a set closed under the mirror, and the columns `γ`. If `T'`
covers `T` and `M(k',k')` has an odd-face `K₄` subdivision avoiding `T'`, then `M(k,k)` has one avoiding `T`. -/
theorem lemmaR (hk : Odd k) (hk' : Odd k') (ρ γ : Fin k' → Fin k) (hρ : StrictMono ρ)
    (hγ : StrictMono γ) (hm : ∀ i, ρ i.rev = (ρ i).rev) {T : Finset (Fin k × Fin k)}
    {T' : Finset (Fin k' × Fin k')} (hT : Covers ρ γ T T') (h : HasOddK4 (mob k') T') :
    HasOddK4 (mob k) T := by
  have h2 : ∀ {p q}, (mob k').Adj p q → 1 < k' := by
    intro p q e
    by_contra hk1
    have : Subsingleton (Fin k') := Fin.subsingleton_iff_le_one.2 (by omega)
    exact e.ne (Subsingleton.elim _ _)
  refine h.lift (fun p => (ρ p.1, γ p.2)) (fun p => (ρ p.1).val + (γ p.2).val + p.1.val + p.2.val)
    (fun p q x => seg ρ γ p q x ∨ seg ρ γ q p x) ?_ ?_ ?_ ?_
  · intro p q e
    rw [Prod.mk.injEq] at e
    exact Prod.ext (hρ.injective e.1) (hγ.injective e.2)
  · intro p q e
    have e' := e
    rw [mob, SimpleGraph.fromRel_adj] at e'
    rcases e'.2 with e' | e'
    · obtain ⟨n, hn, hs⟩ := hasPath_seg hk hk' hρ hγ hm (h2 e) e'
      exact ⟨n, hn.mono fun _ => .inl, hs⟩
    · obtain ⟨n, hn, hs⟩ := hasPath_seg hk hk' hρ hγ hm (h2 e) e'
      exact ⟨n, hn.symm.mono fun _ => .inr, by rwa [add_right_comm] at hs⟩
  · intro p q p' q' e _ hne x hx hx'
    have n1 : ¬ (p = p' ∧ q = q') := fun h => hne (by rw [h.1, h.2])
    have n2 : ¬ (p = q' ∧ q = p') := fun h => hne (by rw [h.1, h.2, Sym2.eq_swap])
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · exact seg_inter hρ hγ (h2 e) n1 hx hx'
    · exact (seg_inter hρ hγ (h2 e) n2 hx hx').imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩
    · exact (seg_inter hρ hγ (h2 e) (fun h => n2 h.symm) hx hx').imp fun _ h => ⟨h.1, h.2.1.symm, h.2.2⟩
    · exact (seg_inter hρ hγ (h2 e) (fun h => n1 h.symm) hx hx').imp fun _ h => ⟨h.1, h.2.1.symm, h.2.2.symm⟩
  · rintro p q _ hp hq x (hx | hx)
    · exact seg_free hm hT hp hq hx
    · exact seg_free hm hT hq hp hx

/-- Lemma R in use: three sites of `M(5,5)` are reduced to one site of `M(3,3)`. -/
example (hM : ∀ T' : Finset (Fin 3 × Fin 3), T'.card ≤ 1 → HasOddK4 (mob 3) T') :
    HasOddK4 (mob 5) {(0, 0), (4, 1), (2, 3)} :=
  lemmaR (k' := 3) (by decide) (by decide) ![1, 2, 3] ![2, 3, 4] (by decide) (by decide) (by decide)
    (T' := {(1, 1)}) ⟨by decide, by decide, by decide, by decide, by decide⟩ (hM _ (by decide))

end ErdosSwarm.Erdos530MobiusGrid
