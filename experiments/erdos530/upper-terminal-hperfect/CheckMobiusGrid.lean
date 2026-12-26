import ErdosSwarm

/-!
Fixture for `ErdosSwarm.Erdos530MobiusGrid` (P9cl): the definitions, the parity fact and Lemma F (i), (ii) of
MOBTERM_TAU6, restated. Run from the repository root with `lake env lean -DwarningAsError=true` on this file.
-/

open ErdosSwarm.Erdos530MobiusGrid

example (k : ℕ) (p q : Fin k × Fin k) :
    clos k p q ↔ p.2.val + 1 = k ∧ q.2.val = 0 ∧ p.1.val + q.1.val + 1 = k := Iff.rfl

example (k : ℕ) : mob k = .fromRel fun p q =>
    (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.2 = q.2 ∧ p.1.val + 1 = q.1.val) ∨ clos k p q := rfl

example {V : Type*} (G : SimpleGraph V) (T : Finset V) : HasOddK4 G T ↔
    ∃ (b : Fin 4 → V) (P : ∀ i j, G.Walk (b i) (b j)), b.Injective ∧
      (∀ i j, i < j → (P i j).IsPath ∧ ∀ v ∈ (P i j).support, v ∉ T) ∧
      (∀ i j i' j', i < j → i' < j' → (i, j) ≠ (i', j') →
        ∀ v ∈ (P i j).support, v ∈ (P i' j').support →
          ∃ l, v = b l ∧ (l = i ∨ l = j) ∧ (l = i' ∨ l = j')) ∧
      ∀ i j l, i < j → j < l → Odd ((P i j).length + (P j l).length + (P i l).length) := Iff.rfl

example {k : ℕ} (hk : Odd k) {p q : Fin k × Fin k} (h : (mob k).Adj p q) :
    (clos k p q ∨ clos k q p) ↔ (p.1.val + p.2.val) % 2 = (q.1.val + q.2.val) % 2 := parity hk h

example {k : ℕ} (hk : Odd k) (T : Finset (Fin k × Fin k)) (r r' c c' : Fin k)
    (hr : r < r') (hm : r.val + r'.val + 1 = k) (hc : c < c')
    (h1 : ∀ x, (r, x) ∉ T ∧ (r', x) ∉ T) (h2 : ∀ y, (y, c) ∉ T ∧ (y, c') ∉ T) :
    HasOddK4 (mob k) T := lemmaF_mirror hk T r r' c c' hr hm hc h1 h2

example {k : ℕ} (hk : Odd k) (T : Finset (Fin k × Fin k)) (r r' : Fin k)
    (hr : r < r') (h1 : ∀ x, (r, x) ∉ T ∧ (r', x) ∉ T)
    (h2 : ∀ y c : Fin k, c.val = 0 ∨ c.val + 1 = k → (y, c) ∉ T) :
    HasOddK4 (mob k) T := lemmaF_boundary hk T r r' hr h1 h2

-- the hypotheses can be met: at `k = 3`, deleting the centre leaves rows `0`, `2` and columns `0`, `2` free
example : HasOddK4 (mob 3) {(1, 1)} :=
  lemmaF_mirror (by decide) _ 0 2 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)

example : HasOddK4 (mob 3) {(1, 1)} :=
  lemmaF_boundary (by decide) _ 0 2 (by decide) (by decide) (by decide)

/-- info: 'ErdosSwarm.Erdos530MobiusGrid.parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms parity

/-- info: 'ErdosSwarm.Erdos530MobiusGrid.lemmaF_mirror' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemmaF_mirror

/-- info: 'ErdosSwarm.Erdos530MobiusGrid.lemmaF_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lemmaF_boundary
