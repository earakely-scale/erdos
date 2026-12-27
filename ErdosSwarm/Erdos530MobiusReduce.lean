import ErdosSwarm.Erdos530MobiusLift

/-!
# Erdős #530: the two uses of Lemma R in MOBTERM_TAU9 §1

A Lean step towards Theorem (M) of `experiments/erdos530/upper-terminal-hperfect/MOBTERM_TAU9.md`, formalising two
reductions of its §1. Let `k ≥ 5` be odd and let `T` have at most `k - 2` sites of the grid `M(k,k)`. Suppose that
`M(k-2,k-2)` has an odd-face `K₄` subdivision avoiding any `k - 4` sites (the induction hypothesis of (M)).

**Lean-checked here:** `M(k,k)` has an odd-face `K₄` subdivision avoiding `T` in each of these cases:

* `hasOddK4_of_double`: `T` hits one mirror pair of rows twice. Omit that pair and the columns of the two hits;
* `hasOddK4_of_middle_gap`: `T` has two hits on the middle row whose columns differ by 1 or 2 modulo `k`, and a hit on
  an outer row. Omit the outer rows and the columns of the two middle hits, which then go to one common site.

**Not proved here:** Theorem (M) is not yet formalised; the induction that combines these cases with the detours is
still missing. This module changes no bound on Sidon subsets, so the bounds known for Erdős #530 are the same as
before.
-/

namespace ErdosSwarm.Erdos530MobiusGrid

variable {k k' n : ℕ}

/-- The kept line `d` is next to the line `c`, or is `c` itself: no kept line lies strictly between them. -/
def Near (ρ : Fin k' → Fin k) (c : Fin k) (d : Fin k') : Prop :=
  ∀ a, (ρ a < c → a ≤ d) ∧ (c < ρ a → d ≤ a) ∧ (ρ a = c → a = d)

/-- A hit that lies on no path of the kept lines: its row is omitted, and its column is omitted as well or its row is
not between two kept rows. -/
def Unused (ρ γ : Fin k' → Fin k) (x : Fin k × Fin k) : Prop :=
  (∀ i, ρ i ≠ x.1) ∧ ((∀ a, γ a ≠ x.2) ∨ ∀ i i', ρ i < x.1 → ¬ x.1 < ρ i')

/-- The site `w` of the small grid may stand for the hit `x`: it is next to `x`, or `x` lies on a closure path outside
the kept columns and `w` is the other end of that path. -/
def Stands (ρ γ : Fin k' → Fin k) (x : Fin k × Fin k) (w : Fin k' × Fin k') : Prop :=
  (Near ρ x.1 w.1 ∧ Near γ x.2 w.2) ∨
    (Near ρ x.1 w.1.rev ∧ (((∀ a, γ a < x.2) ∧ w.2.val = 0) ∨ ((∀ a, x.2 < γ a) ∧ w.2.val + 1 = k')))

/-- `T'` covers `T` if every hit is unused or some site of `T'` stands for it. -/
theorem covers_of_stands {ρ γ : Fin k' → Fin k} (hm : ∀ i, ρ i.rev = (ρ i).rev) {T : Finset (Fin k × Fin k)}
    {T' : Finset (Fin k' × Fin k')} (h : ∀ x ∈ T, Unused ρ γ x ∨ ∃ w ∈ T', Stands ρ γ x w) : Covers ρ γ T T' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i a hx
    rcases h _ hx with h | ⟨⟨w1, w2⟩, hw, ⟨h1, h2⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩
    · exact absurd rfl (h.1 i)
    · obtain rfl := (h1 i).2.2 rfl
      obtain rfl := (h2 a).2.2 rfl
      exact hw
    · exact absurd (h2 a) (lt_irrefl _)
    · exact absurd (h2 a) (lt_irrefl _)
  · intro i a a' e c l l' hx
    rcases h _ hx with h | ⟨⟨w1, w2⟩, hw, ⟨h1, h2⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩
    · exact absurd rfl (h.1 i)
    · obtain rfl := (h1 i).2.2 rfl
      have u : a.val ≤ w2.val := (h2 a).1 l
      have u' : w2.val ≤ a'.val := (h2 a').2.1 l'
      rcases (show w2.val = a.val ∨ w2.val = a'.val by omega) with v | v
      · exact .inl (Fin.ext v ▸ hw)
      · exact .inr (Fin.ext v ▸ hw)
    · exact absurd (h2 a') l'.asymm
    · exact absurd (h2 a) l.asymm
  · intro i i' a e r l l' hx
    rcases h _ hx with ⟨-, h | h⟩ | ⟨⟨w1, w2⟩, hw, ⟨h1, h2⟩ | ⟨-, ⟨h2, -⟩ | ⟨h2, -⟩⟩⟩
    · exact absurd rfl (h a)
    · exact absurd l' (h i i' l)
    · obtain rfl := (h2 a).2.2 rfl
      have u : i.val ≤ w1.val := (h1 i).1 l
      have u' : w1.val ≤ i'.val := (h1 i').2.1 l'
      rcases (show w1.val = i.val ∨ w1.val = i'.val by omega) with v | v
      · exact .inl (Fin.ext v ▸ hw)
      · exact .inr (Fin.ext v ▸ hw)
    · exact absurd (h2 a) (lt_irrefl _)
    · exact absurd (h2 a) (lt_irrefl _)
  · intro i a a' e e' c l hx
    rcases h _ hx with h | ⟨⟨w1, w2⟩, hw, ⟨h1, h2⟩ | ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩⟩
    · exact absurd rfl (h.1 i)
    · obtain rfl := (h1 i).2.2 rfl
      have u : a.val ≤ w2.val := (h2 a).1 l
      obtain rfl : w2 = a := Fin.ext (by omega)
      exact .inl hw
    · obtain rfl : w1 = i.rev := by rw [(h1 i).2.2 rfl, Fin.rev_rev]
      obtain rfl : w2 = a' := Fin.ext (by simp only at h2; omega)
      exact .inr hw
    · exact absurd (h2 a) l.asymm
  · intro i a a' e e' c l hx
    rw [← hm] at hx
    rcases h _ hx with h | ⟨⟨w1, w2⟩, hw, ⟨h1, h2⟩ | ⟨h1, ⟨h2, -⟩ | ⟨-, h2⟩⟩⟩
    · exact absurd rfl (h.1 i.rev)
    · obtain rfl := (h1 i.rev).2.2 rfl
      have u : w2.val ≤ a'.val := (h2 a').2.1 l
      obtain rfl : w2 = a' := Fin.ext (by omega)
      exact .inr hw
    · exact absurd (h2 a') l.asymm
    · obtain rfl : i = w1 := Fin.rev_injective ((h1 i.rev).2.2 rfl)
      obtain rfl : w2 = a := Fin.ext (by simp only at h2; omega)
      exact .inl hw

/-- The increasing map from `Fin n` to `Fin (n + 2)` that omits `a < b`. -/
def skip (a b : ℕ) (i : Fin n) : Fin (n + 2) :=
  ⟨if i.val < a then i.val else if i.val + 1 < b then i.val + 1 else i.val + 2, by split_ifs <;> omega⟩

theorem skip_val (a b : ℕ) (i : Fin n) : (i.val < a ∧ (skip a b i).val = i.val) ∨
    (a ≤ i.val ∧ i.val + 1 < b ∧ (skip a b i).val = i.val + 1) ∨
    (a ≤ i.val ∧ b ≤ i.val + 1 ∧ (skip a b i).val = i.val + 2) := by
  simp only [skip]
  split_ifs <;> omega

theorem skip_strictMono (a b : ℕ) : StrictMono (skip (n := n) a b) := by
  intro i j h
  rw [Fin.lt_def] at h ⊢
  have := skip_val a b i
  have := skip_val a b j
  omega

theorem skip_ne {a b : ℕ} (h : a < b) (i : Fin n) : (skip a b i).val ≠ a ∧ (skip a b i).val ≠ b := by
  have := skip_val a b i
  omega

/-- Omitting a mirror pair leaves a mirror-closed set of rows. -/
theorem skip_rev {a b : ℕ} (h : a < b) (hab : a + b + 1 = n + 2) (i : Fin n) :
    skip a b i.rev = (skip a b i).rev := by
  apply Fin.ext
  have := skip_val a b i
  have := skip_val a b i.rev
  rw [Fin.val_rev] at *
  omega

theorem near_skip {a b : ℕ} (c : Fin (n + 2)) {d : ℕ} (hd : d < n)
    (h : (c.val < a ∧ d = c.val) ∨ (a < c.val ∧ c.val < b ∧ d + 1 = c.val) ∨
      (a < b ∧ b < c.val ∧ d + 2 = c.val) ∨ (a < b ∧ c.val = a ∧ (d = a ∨ d + 1 = a)) ∨
      (a < b ∧ c.val = b ∧ (d + 1 = b ∨ d + 2 = b))) : Near (skip a b) c ⟨d, hd⟩ := by
  intro i
  have := skip_val a b i
  simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
  omega

theorem exists_near_skip (hn : 0 < n) {a b : ℕ} (h : a < b) (hb : b < n + 2) (c : Fin (n + 2)) :
    ∃ d : Fin n, Near (skip a b) c d := by
  have hc := c.isLt
  by_cases h1 : c.val < a ∨ (c.val = a ∧ a < n)
  · exact ⟨⟨c.val, by omega⟩, near_skip _ _ (by omega)⟩
  by_cases h2 : c.val ≤ b ∧ 0 < c.val ∧ c.val ≤ n
  · exact ⟨⟨c.val - 1, by omega⟩, near_skip _ _ (by omega)⟩
  exact ⟨⟨c.val - 2, by omega⟩, near_skip _ _ (by omega)⟩

/-- Lemma R for omitted rows `a < b`, a mirror pair, and omitted columns `c < d`: it is enough that the hits outside
`S` are unused or represented in a set `U`, where `S` and `U` have at most `n - 2` sites in total. -/
theorem hasOddK4_of_skip (hk : Odd (n + 2)) (hn : 0 < n)
    (hM : ∀ T' : Finset (Fin n × Fin n), T'.card ≤ n - 2 → HasOddK4 (mob n) T') {T : Finset (Fin (n + 2) × Fin (n + 2))}
    {a b c d : ℕ} (hab : a < b) (hr : a + b + 1 = n + 2) (hcd : c < d) (hd : d < n + 2) (S : Finset (Fin (n + 2) × Fin (n + 2)))
    (U : Finset (Fin n × Fin n)) (hc : S.card + U.card ≤ n - 2)
    (h : ∀ x ∈ T, x ∈ S ∨ Unused (skip (n := n) a b) (skip c d) x ∨ ∃ w ∈ U, Stands (skip a b) (skip c d) x w) :
    HasOddK4 (mob (n + 2)) T := by
  choose f hf using exists_near_skip hn hab (by omega)
  choose g hg using exists_near_skip hn hcd hd
  refine lemmaR hk (by rw [Nat.odd_iff] at *; omega) (skip a b) (skip c d) (skip_strictMono _ _) (skip_strictMono _ _)
    (skip_rev hab hr) (T' := S.image (fun x => (f x.1, g x.2)) ∪ U) (covers_of_stands (skip_rev hab hr) ?_) (hM _ ?_)
  · intro x hx
    rcases h x hx with h | h | ⟨w, hw, h⟩
    · exact .inr ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ h), .inl ⟨hf _, hg _⟩⟩
    · exact .inl h
    · exact .inr ⟨w, Finset.mem_union_right _ hw, h⟩
  · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le _).trans hc)

/-- **Two hits on one mirror pair** (MOBTERM_TAU9 §1). -/
theorem hasOddK4_of_double {k : ℕ} (hk : Odd k) (h5 : 5 ≤ k)
    (hM : ∀ T' : Finset (Fin (k - 2) × Fin (k - 2)), T'.card ≤ k - 4 → HasOddK4 (mob (k - 2)) T')
    {T : Finset (Fin k × Fin k)} (hT : T.card ≤ k - 2) {r : ℕ} (hr : 2 * r + 1 < k) {p q : Fin k × Fin k}
    (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≠ q)
    (hpr : p.1.val = r ∨ p.1.val + r + 1 = k) (hqr : q.1.val = r ∨ q.1.val + r + 1 = k) :
    HasOddK4 (mob k) T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨c, d, hcd, hd, hpc, hqc⟩ : ∃ c d : ℕ, c < d ∧ d < n + 2 ∧ (p.2.val = c ∨ p.2.val = d) ∧ (q.2.val = c ∨ q.2.val = d) := by
    rcases lt_trichotomy p.2.val q.2.val with h | h | h
    · exact ⟨_, _, h, q.2.isLt, .inl rfl, .inr rfl⟩
    · rcases Nat.eq_zero_or_pos p.2.val with h0 | h0
      · exact ⟨0, 1, by omega, by omega, .inl h0, .inl (h ▸ h0)⟩
      · exact ⟨0, _, h0, p.2.isLt, .inr rfl, .inr h.symm⟩
    · exact ⟨_, _, h, p.2.isLt, .inr rfl, .inl rfl⟩
  have hab : r < n + 1 - r := by omega
  have key : ∀ x : Fin (n + 2) × Fin (n + 2), (x.1.val = r ∨ x.1.val + r + 1 = n + 2) →
      (x.2.val = c ∨ x.2.val = d) → Unused (skip (n := n) r (n + 1 - r)) (skip c d) x := by
    intro x h h'
    refine ⟨fun i e => ?_, .inl fun i e => ?_⟩
    · have := skip_ne hab i
      rw [e] at this
      omega
    · have := skip_ne hcd i
      rw [e] at this
      omega
  refine hasOddK4_of_skip hk (by omega) hM hab (by omega) hcd hd ((T.erase p).erase q) ∅ ?_ fun x hx => ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hq⟩), Finset.card_erase_of_mem hp, Finset.card_empty]
    omega
  · by_cases e : x = p
    · exact .inr (.inl (e ▸ key p hpr hpc))
    by_cases e' : x = q
    · exact .inr (.inl (e' ▸ key q hqr hqc))
    exact .inl (Finset.mem_erase.2 ⟨e', Finset.mem_erase.2 ⟨e, hx⟩⟩)

/-- **A short gap on the middle row** (MOBTERM_TAU9 §1), also across the seam. -/
theorem hasOddK4_of_middle_gap {k : ℕ} (hk : Odd k) (h5 : 5 ≤ k)
    (hM : ∀ T' : Finset (Fin (k - 2) × Fin (k - 2)), T'.card ≤ k - 4 → HasOddK4 (mob (k - 2)) T')
    {T : Finset (Fin k × Fin k)} (hT : T.card ≤ k - 2) {p q o : Fin k × Fin k}
    (hp : p ∈ T) (hq : q ∈ T) (ho : o ∈ T) (hpm : 2 * p.1.val + 1 = k) (hqm : 2 * q.1.val + 1 = k)
    (hor : o.1.val = 0 ∨ o.1.val + 1 = k)
    (hgap : q.2.val = (p.2.val + 1) % k ∨ q.2.val = (p.2.val + 2) % k) : HasOddK4 (mob k) T := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hpk := p.2.isLt
  -- the gap without `%`: inside the row, or one of the three positions across the seam
  have hg : (q.2.val = p.2.val + 1 ∨ q.2.val = p.2.val + 2) ∨ (p.2.val = n + 1 ∧ q.2.val = 0) ∨
      (p.2.val = n ∧ q.2.val = 0) ∨ (p.2.val = n + 1 ∧ q.2.val = 1) := by
    rcases hgap with h | h
    · rcases Nat.lt_or_ge (p.2.val + 1) (n + 2) with l | l
      · rw [Nat.mod_eq_of_lt l] at h
        omega
      · rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (by omega)] at h
        omega
    · rcases Nat.lt_or_ge (p.2.val + 2) (n + 2) with l | l
      · rw [Nat.mod_eq_of_lt l] at h
        omega
      · rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt (by omega)] at h
        omega
  have hpq : q ≠ p := fun e => by rw [e] at hg; omega
  have hop : p ≠ o := fun e => by rw [e] at hpm; omega
  have hoq : q ≠ o := fun e => by rw [e] at hqm; omega
  have h01 : 0 < n + 1 := by omega
  have hcard : (((T.erase o).erase p).erase q).card + 1 ≤ n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq, Finset.mem_erase.2 ⟨hoq, hq⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hop, hp⟩), Finset.card_erase_of_mem ho]
    omega
  -- it is enough to find one site that stands for both middle hits
  suffices H : ∃ (c d : ℕ) (w : Fin n × Fin n), c < d ∧ d < n + 2 ∧ Stands (skip 0 (n + 1)) (skip c d) p w ∧
      Stands (skip 0 (n + 1)) (skip c d) q w by
    obtain ⟨c, d, w, hcd, hd, hpw, hqw⟩ := H
    refine hasOddK4_of_skip hk (by omega) hM h01 (by omega) hcd hd (((T.erase o).erase p).erase q) {w}
      (by rwa [Finset.card_singleton]) fun x hx => ?_
    by_cases e : x = o
    · refine .inr (.inl ⟨fun i e' => ?_, .inr fun i i' l l' => ?_⟩)
      · have := skip_ne h01 i
        rw [e', e] at this
        omega
      · rw [e, Fin.lt_def] at l l'
        have := (skip (n := n) 0 (n + 1) i').isLt
        omega
    by_cases e1 : x = p
    · exact .inr (.inr ⟨w, Finset.mem_singleton_self w, e1 ▸ hpw⟩)
    by_cases e2 : x = q
    · exact .inr (.inr ⟨w, Finset.mem_singleton_self w, e2 ▸ hqw⟩)
    exact .inl (Finset.mem_erase.2 ⟨e2, Finset.mem_erase.2 ⟨e1, Finset.mem_erase.2 ⟨e, hx⟩⟩⟩)
  -- the middle row of the small grid, which is its own mirror image
  let m : Fin n := ⟨p.1.val - 1, by omega⟩
  have hmv : m.val = p.1.val - 1 := rfl
  have hmr : m.rev = m := Fin.ext (by rw [Fin.val_rev]; omega)
  have hpN : Near (skip 0 (n + 1)) p.1 m := near_skip _ _ (by omega)
  have hqN : Near (skip 0 (n + 1)) q.1 m := near_skip _ _ (by omega)
  have first : ∀ c d : ℕ, c < d → d = n + 1 → ∀ i : Fin n, (skip c d i).val < n + 1 := by
    intro c d _ _ i
    have := skip_val c d i
    omega
  rcases hg with hg | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hqk := q.2.isLt
    refine ⟨p.2.val, q.2.val, (m, ⟨min p.2.val (n - 1), by omega⟩), by omega, hqk, .inl ⟨hpN, near_skip _ _ ?_⟩,
      .inl ⟨hqN, near_skip _ _ ?_⟩⟩ <;> omega
  · refine ⟨0, n + 1, (m, ⟨0, by omega⟩), h01, by omega, .inr ⟨hmr.symm ▸ hpN, .inl ⟨fun i => ?_, rfl⟩⟩,
      .inl ⟨hqN, near_skip _ _ (by omega)⟩⟩
    rw [Fin.lt_def, h1]
    exact first 0 _ h01 rfl i
  · refine ⟨0, n, (m, ⟨n - 1, by omega⟩), by omega, by omega, .inl ⟨hpN, near_skip _ _ (by omega)⟩,
      .inr ⟨hmr.symm ▸ hqN, .inr ⟨fun i => ?_, by simp only; omega⟩⟩⟩
    rw [Fin.lt_def, h2]
    have := skip_val 0 n i
    omega
  · refine ⟨1, n + 1, (m, ⟨0, by omega⟩), by omega, by omega, .inr ⟨hmr.symm ▸ hpN, .inl ⟨fun i => ?_, rfl⟩⟩,
      .inl ⟨hqN, near_skip _ _ (by omega)⟩⟩
    rw [Fin.lt_def, h1]
    exact first 1 _ (by omega) rfl i

/-- A gap of one column across the seam at `k = 5`: the middle hits are in the columns 4 and 0. -/
example (hM : ∀ T' : Finset (Fin 3 × Fin 3), T'.card ≤ 1 → HasOddK4 (mob 3) T') :
    HasOddK4 (mob 5) {(0, 1), (2, 4), (2, 0)} :=
  hasOddK4_of_middle_gap (p := (2, 4)) (q := (2, 0)) (o := (0, 1)) (by decide) (by decide) hM (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end ErdosSwarm.Erdos530MobiusGrid
