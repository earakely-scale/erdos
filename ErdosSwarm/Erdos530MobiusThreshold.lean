import ErdosSwarm.Erdos530MobiusCases
import ErdosSwarm.Erdos530MobiusDetourCases
import ErdosSwarm.Erdos530MobiusReduce

/-!
# Erdős #530: the exact deletion threshold in the square Möbius grid

Theorem (M) of `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md` §§1–2
and its sharpness. The statements concern odd-face subdivisions in the grid itself.
The application to h-perfection in §3 is separate.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

/-- **Theorem (M)**. After at most `k - 2` deletions from an odd square Möbius grid
of side at least three, there is a subdivision of `K₄` with all four faces odd. -/
theorem hasOddK4_of_card_le {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (T : Finset (Fin k × Fin k))
    (hT : T.card ≤ k - 2) : HasOddK4 (mob k) T := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  obtain rfl | h5 : k = 3 ∨ 5 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  · exact M_three T hT
  have smaller : ∀ T' : Finset (Fin (k - 2) × Fin (k - 2)),
      T'.card ≤ k - 4 → HasOddK4 (mob (k - 2)) T' :=
    fun T' h => ih (k - 2) (by omega) (by obtain ⟨m, rfl⟩ := hk; exact ⟨m - 1, by omega⟩)
      (by omega) T' (by omega)
  -- A double hit lets us omit its pair. Otherwise every pair has at most one hit.
  by_cases hD : DoublePair T
  · obtain ⟨r, hr, p, hp, q, hq, hpq, h1, h2⟩ := hD
    exact hasOddK4_of_double hk h5 smaller hT hr hp hq hpq h1 h2
  have uniqueHit : ∀ r, 2 * r + 1 < k → ∀ p ∈ T, ∀ q ∈ T, OnPair r p → OnPair r q → p = q :=
    fun r hr p hp q hq h1 h2 => by_contra fun h => hD ⟨r, hr, p, hp, q, hq, h, h1, h2⟩
  -- Well separated hits on successive pairs permit the outward detour.
  have far : FarPairs T → HasOddK4 (mob k) T := by
    rintro ⟨r, hr, p, hp, q, hq, h1, h2, a, b, c⟩
    exact hasOddK4_of_far hk hT hr (fun x hx h => uniqueHit r (by omega) x hx p hp h h1)
      (fun x hx h => uniqueHit (r + 1) hr x hx q hq h h2) h2 a b c
  obtain rfl | h7 : k = 5 ∨ 7 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  · rcases cases_five T hT with h | h | h | ⟨p, q, s, rfl, h1, h2, h3, h4⟩
    · exact h
    · exact absurd h hD
    · exact far h
    · exact hasOddK4_of_five (by unfold OnPair at h1; omega) (by unfold OnPair at h2; omega) h3 h4
  · rcases cases_of_seven_le hk h7 T hT with h | h | ⟨p, hp, q, hq, h1, h2, gap⟩ | h
    · exact h
    · exact absurd h hD
    · -- The short gap merges two middle hits when we drop the outer rows.
      by_contra hn
      obtain ⟨o, ho, hor⟩ := pair_hit hk hk3 hT hn 0 (by omega)
      have key (n : ℕ) (h : (q.2.val : ZMod k) = (n : ℕ)) : q.2.val = n % k := by
        have h' := (ZMod.natCast_eq_natCast_iff' q.2.val n k).1 h
        rwa [Nat.mod_eq_of_lt q.2.isLt] at h'
      exact hn (hasOddK4_of_middle_gap hk h5 smaller hT hp hq ho h1 h2 hor
        (gap.imp (fun h => key _ (by push_cast; exact h)) fun h => key _ (by push_cast; exact h)))
    · exact far h

section Sharpness

variable {V : Type*} {G : SimpleGraph V} {T : Finset V}

/-- If the colours predict the wrong parity for a walk, it visits both endpoints
of the only possible monochromatic edge. -/
private theorem walk_exception (c : V → ℕ) (x y : V)
    (hc : ∀ u v, G.Adj u v → u ∉ T → v ∉ T → c u % 2 = c v % 2 →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x))
    {u v : V} (p : G.Walk u v) (ht : ∀ w ∈ p.support, w ∉ T)
    (h : ¬ Even (p.length + c u + c v)) :
    x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact False.elim (h (by simp))
  | @cons u w v e p ih =>
    rw [SimpleGraph.Walk.support_cons] at ht ⊢
    have hw := p.start_mem_support
    by_cases he : c u % 2 = c w % 2
    · rcases hc u w e (ht _ List.mem_cons_self) (ht _ (List.mem_cons_of_mem _ hw)) he with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨e.ne, List.mem_cons_self, List.mem_cons_of_mem _ hw⟩
      · exact ⟨e.ne.symm, List.mem_cons_of_mem _ hw, List.mem_cons_self⟩
    · have h' : ¬ Even (p.length + c w + c v) := by
        rw [SimpleGraph.Walk.length_cons, Nat.even_iff] at h
        rw [Nat.even_iff]
        omega
      obtain ⟨hne, hx, hy⟩ := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz)) h'
      exact ⟨hne, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- A graph that is bipartite after removing at most one edge has no odd-face
`K₄` subdivision. Here the colouring is required only outside `T`. -/
theorem not_hasOddK4_of_one_edge (c : V → ℕ) (x y : V)
    (hc : ∀ u v, G.Adj u v → u ∉ T → v ∉ T → c u % 2 = c v % 2 →
      (u = x ∧ v = y) ∨ (u = y ∧ v = x)) :
    ¬ HasOddK4 G T := by
  rintro ⟨b, P, _, hp, hd, ho⟩
  let bad (i j : Fin 4) := ¬ Even ((P i j).length + c (b i) + c (b j))
  -- Every face has a path with the wrong parity, starting at one of its first two indices.
  have face (i j l : Fin 4) (hij : i < j) (hjl : j < l) :
      ∃ a d, a < d ∧ (a = i ∨ a = j) ∧ bad a d := by
    by_cases h : bad i j
    · exact ⟨i, j, hij, .inl rfl, h⟩
    by_cases h' : bad j l
    · exact ⟨j, l, hjl, .inr rfl, h'⟩
    refine ⟨i, l, hij.trans hjl, .inl rfl, ?_⟩
    have hodd := ho i j l hij hjl
    rw [Nat.odd_iff] at hodd
    simp only [bad, not_not, Nat.even_iff] at h h' ⊢
    omega
  -- Choose two such paths with different first indices by omitting the first
  -- index of the first path from the second face.
  obtain ⟨i, j, hij, hi, h⟩ := face 0 1 2 (by decide) (by decide)
  have other : ∃ a d, a < d ∧ i ≠ a ∧ bad a d := by
    rcases hi with rfl | rfl
    · obtain ⟨a, d, had, ha, h'⟩ := face 1 2 3 (by decide) (by decide)
      exact ⟨a, d, had, by omega, h'⟩
    · obtain ⟨a, d, had, ha, h'⟩ := face 0 2 3 (by decide) (by decide)
      exact ⟨a, d, had, by omega, h'⟩
  obtain ⟨a, d, had, hia, h'⟩ := other
  obtain ⟨hne, hx, hy⟩ := walk_exception c x y hc (P i j) (hp i j hij).2 h
  obtain ⟨_, hx', hy'⟩ := walk_exception c x y hc (P a d) (hp a d had).2 h'
  have meet := hd i j a d hij had (fun he => hia (congrArg Prod.fst he))
  obtain ⟨r, rfl, hr, hr'⟩ := meet x hx hx'
  obtain ⟨s, rfl, hs, hs'⟩ := meet y hy hy'
  exact hne (congrArg b (show r = s by omega))

/-- Sharpness of (M). Delete column zero except for its top site. Only the
closure from the opposite corner can still preserve the colour. -/
theorem exists_not_hasOddK4 {k : ℕ} (hk : Odd k) :
    ∃ T : Finset (Fin k × Fin k), T.card = k - 1 ∧ ¬ HasOddK4 (mob k) T := by
  have hpos : 0 < k := by obtain ⟨m, rfl⟩ := hk; omega
  let z : Fin k := ⟨0, hpos⟩
  let t : Fin k := ⟨k - 1, by omega⟩
  let T := (Finset.univ.erase z) ×ˢ ({z} : Finset (Fin k))
  refine ⟨T, by simp [T, Finset.card_erase_of_mem], ?_⟩
  have seam (p q : Fin k × Fin k) (hq : q ∉ T) (he : clos k p q) :
      p = (t, t) ∧ q = (z, z) := by
    simp only [T, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton, ne_eq, Prod.ext_iff, Fin.ext_iff, z, t, clos] at hq he ⊢
    omega
  refine not_hasOddK4_of_one_edge (fun p => p.1.val + p.2.val) (t, t) (z, z) ?_
  intro p q he hp hq hc
  exact ((parity hk he).2 hc).imp (seam p q hq) fun h => (seam q p hp h).symm

end Sharpness

/-- The minimum number of sites meeting every odd-face `K₄` subdivision is `k - 1`,
including the one-site grid where no deletions are needed. -/
theorem isLeast_card_not_hasOddK4 {k : ℕ} (hk : Odd k) :
    IsLeast {n : ℕ | ∃ T : Finset (Fin k × Fin k), T.card = n ∧ ¬ HasOddK4 (mob k) T}
      (k - 1) := by
  refine ⟨exists_not_hasOddK4 hk, ?_⟩
  rintro n ⟨T, rfl, hn⟩
  by_contra h
  have h3 : 3 ≤ k := by obtain ⟨m, rfl⟩ := hk; omega
  exact hn (hasOddK4_of_card_le hk h3 T (by omega))

end ErdosSwarm.Erdos530MobiusGrid
