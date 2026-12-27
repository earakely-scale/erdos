import ErdosSwarm.Erdos530TwoLengths

/-!
# Erdős #530 BOUND P9do: finite subgraphs of the folded strip are h-perfect

Paper: `experiments/erdos530/upper-marginal-sharp/terminal/TWO_SUMS.md`, §3 to §5, cone case. The
definition `HPerfect` is that of `Erdos530HPerfect`; `walkSum` and `hPerfect_of_odd_offsets` are
those of `Erdos530ParityFunctional`, and `walkSum_eq_sum_range` is from `Erdos530TwoLengths`.

The *folded strip* has the sites `(i, j)` with `i : ℤ` and `0 ≤ j < E`. It has the edges of the
square grid, the folds from `(i, 0)` to `(-i, 0)` and the folds from `(i, E - 1)` to
`(D - i, E - 1)`.

**Lean-checked here**, for `D ≠ 0`:

* `abs_walkSum_stripOffset_le_one`: the offsets `stripOffset` add up to `-1`, `0` or `1` around
  every cycle of the folded strip.
* `hPerfect_of_le_foldedStrip`: a finite graph that maps injectively into the folded strip, edges
  to edges, is h-perfect.

**The proof.** The paper gets the first result from the Jordan curve theorem. Here an integer
`index i l` on the faces replaces it: the face `(i, l)` lies between the columns `i` and `i + 1`
and between the rows `l - 1` and `l`, and its index counts the signed crossings of the cycle with
the ray to its right. The index changes across an edge by the net number of times the cycle uses
that edge, and it is symmetric under the two folds. A cycle uses only two edges at each of its
vertices, so the index on its left is the same number `m` all along, and the index on its right is
`m - 1`. Far to the right the index is `0`. The sum of the offsets is `index 0 0`, minus
`index (D / 2) E` if `D` is even.

**Not Lean-checked:** that the cone case of TWO_SUMS.md is a subgraph of the folded strip, so not
the theorem of that note. No bound for Sidon subsets changes.
-/

namespace ErdosSwarm.Erdos530HPerfect
open SimpleGraph Finset

/-- **The folded strip**: the square grid on `ℤ × Fin E`, with a fold `i ↦ -i` of the first row and
a fold `i ↦ D - i` of the last row. -/
def foldedStrip (D : ℤ) (E : ℕ) : SimpleGraph (ℤ × Fin E) := .fromRel fun p q =>
  (p.2 = q.2 ∧ q.1 = p.1 + 1) ∨ (p.1 = q.1 ∧ q.2.val = p.2.val + 1) ∨
  (p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 + q.1 = 0) ∨
  (p.2.val + 1 = E ∧ q.2.val + 1 = E ∧ p.1 + q.1 = D)

/-- The offset of a step: the change of the parity of `i + j`, and the direction of the step if it
is a fold of the first row, or a fold of the last row and `D` is even. -/
def stripOffset (D : ℤ) (E : ℕ) (p q : ℤ × Fin E) : ℤ :=
  (q.1 + q.2.val) % 2 - (p.1 + p.2.val) % 2 +
    if (p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 + q.1 = 0) ∨
      (Even D ∧ p.2.val + 1 = E ∧ q.2.val + 1 = E ∧ p.1 + q.1 = D)
    then (q.1 - p.1).sign else 0

namespace FoldedStrip

/-- The step from `(a, j)` to `(b, k)` in the strip with rows `0, …, e - 1`: right, left, up, down,
a fold of the first row, or a fold of the last row that is not also a step to the right or left. -/
def IsStep (D e a j b k : ℤ) : Prop :=
  (0 ≤ j ∧ j < e ∧ 0 ≤ k ∧ k < e) ∧
  ((b = a + 1 ∧ k = j) ∨ (b = a - 1 ∧ k = j) ∨ (b = a ∧ k = j + 1) ∨ (b = a ∧ k = j - 1) ∨
    (b = -a ∧ a ≠ 0 ∧ j = 0 ∧ k = 0) ∨
    (b = D - a ∧ b ≠ a ∧ b ≠ a + 1 ∧ b ≠ a - 1 ∧ j + 1 = e ∧ k + 1 = e))

/-- `1` if `x` is to the right of the column `i`, else `0`. -/
def right (i x : ℤ) : ℤ := if i < x then 1 else 0

/-- What a step from `(a, j)` to `(b, k)` adds to the index of the face `(i, l)`. -/
def stepIndex (e i l a j b k : ℤ) : ℤ :=
  if k = j + 1 then if l = k then right i a else 0
  else if k = j - 1 then if l = j then -right i a else 0
  else if b = a + 1 ∨ b = a - 1 then 0
  else if j = 0 ∧ a + b = 0 then if l = 0 then right i b - right i a else 0
  else if l = e then right i a - right i b else 0

/-- `1`, `-1` or `0` if the step from `u` to `v` is that from `y` to `z`, its reverse, or
neither. -/
def net (y z u v : ℤ × ℤ) : ℤ :=
  (if u = y ∧ v = z then 1 else 0) - (if u = z ∧ v = y then 1 else 0)

/-- The site above `(i, j)`. It is `(i, j)` itself if the fold there is a horizontal edge. -/
def up (D e i j : ℤ) : ℤ × ℤ :=
  if j + 1 = e then if D - i = i + 1 ∨ D - i = i - 1 then (i, j) else (D - i, j) else (i, j + 1)

/-- The site below `(i, j)`. -/
def dn (i j : ℤ) : ℤ × ℤ := if j = 0 then (-i, j) else (i, j - 1)

section steps
variable {D e a j b k : ℤ}

lemma stepIndex_right (e i l a j : ℤ) : stepIndex e i l a j (a + 1) j = 0 := by
  unfold stepIndex
  rw [if_neg (by omega), if_neg (by omega), if_pos (.inl rfl)]

lemma stepIndex_left (e i l a j : ℤ) : stepIndex e i l a j (a - 1) j = 0 := by
  unfold stepIndex
  rw [if_neg (by omega), if_neg (by omega), if_pos (.inr rfl)]

lemma stepIndex_add (e i l a j : ℤ) :
    stepIndex e i l a j a (j + 1) = if l = j + 1 then right i a else 0 := by
  unfold stepIndex
  rw [if_pos rfl]

lemma stepIndex_sub (e i l a j : ℤ) :
    stepIndex e i l a j a (j - 1) = if l = j then -right i a else 0 := by
  unfold stepIndex
  rw [if_neg (by omega), if_pos rfl]

lemma stepIndex_fold (e i l a : ℤ) :
    stepIndex e i l a 0 (-a) 0 = if l = 0 then right i (-a) - right i a else 0 := by
  unfold stepIndex
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma stepIndex_fold' (hD : D ≠ 0) (i l : ℤ) (h1 : D - a ≠ a + 1) (h2 : D - a ≠ a - 1) :
    stepIndex e i l a j (D - a) j = if l = e then right i a - right i (D - a) else 0 := by
  unfold stepIndex
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma net_mk (y y' z z' u u' v v' : ℤ) : net (y, y') (z, z') (u, u') (v, v') =
    (if u = y ∧ u' = y' ∧ v = z ∧ v' = z' then 1 else 0) -
      (if u = z ∧ u' = z' ∧ v = y ∧ v' = y' then 1 else 0) := by
  simp only [net, Prod.mk.injEq, and_assoc]

lemma stepIndex_up (hD : D ≠ 0) (h : IsStep D e a j b k) {i r : ℤ} (hr : 0 ≤ r) :
    stepIndex e (i - 1) (r + 1) a j b k - stepIndex e i (r + 1) a j b k =
      net (i, r) (up D e i r) (a, j) (b, k) := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨x, y, hxy, hu⟩ : ∃ x y, up D e i r = (x, y) ∧
      ((r + 1 = e ∧ (D - i = i + 1 ∨ D - i = i - 1) ∧ x = i ∧ y = r) ∨
        (r + 1 = e ∧ ¬ (D - i = i + 1 ∨ D - i = i - 1) ∧ x = D - i ∧ y = r) ∨
        (r + 1 ≠ e ∧ x = i ∧ y = r + 1)) := by
    unfold up
    split_ifs with h1 h2
    · exact ⟨_, _, rfl, .inl ⟨h1, h2, rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr (.inl ⟨h1, h2, rfl, rfl⟩)⟩
    · exact ⟨_, _, rfl, .inr (.inr ⟨h1, rfl, rfl⟩)⟩
  rw [hxy]
  clear hxy
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩
  · simp only [stepIndex_right, net_mk]
    split_ifs <;> omega
  · simp only [stepIndex_left, net_mk]
    split_ifs <;> omega
  · simp only [stepIndex_add, net_mk, right]
    split_ifs <;> omega
  · simp only [stepIndex_sub, net_mk, right]
    split_ifs <;> omega
  · simp only [stepIndex_fold, net_mk, right]
    split_ifs <;> omega
  · obtain rfl : k = j := by omega
    simp only [stepIndex_fold' hD _ _ h2 h3, net_mk, right]
    split_ifs <;> omega

lemma stepIndex_dn (hD : D ≠ 0) (h : IsStep D e a j b k) {i r : ℤ} (hr' : r < e) :
    stepIndex e (i - 1) r a j b k - stepIndex e i r a j b k =
      -net (i, r) (dn i r) (a, j) (b, k) := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨x, y, hxy, hu⟩ : ∃ x y, dn i r = (x, y) ∧
      ((r = 0 ∧ x = -i ∧ y = r) ∨ (r ≠ 0 ∧ x = i ∧ y = r - 1)) := by
    unfold dn
    split_ifs with h1
    · exact ⟨_, _, rfl, .inl ⟨h1, rfl, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨h1, rfl, rfl⟩⟩
  rw [hxy]
  clear hxy
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩
  · simp only [stepIndex_right, net_mk]
    split_ifs <;> omega
  · simp only [stepIndex_left, net_mk]
    split_ifs <;> omega
  · simp only [stepIndex_add, net_mk, right]
    split_ifs <;> omega
  · simp only [stepIndex_sub, net_mk, right]
    split_ifs <;> omega
  · simp only [stepIndex_fold, net_mk, right]
    split_ifs <;> omega
  · obtain rfl : k = j := by omega
    simp only [stepIndex_fold' hD _ _ h2 h3, net_mk, right]
    split_ifs <;> omega

/-- `1` if `(x, y)` is in the row `r`, to the right of the column `i`, else `0`. -/
def half (i r : ℤ) (u : ℤ × ℤ) : ℤ := if u.2 = r ∧ i < u.1 then 1 else 0

lemma stepIndex_row (hD : D ≠ 0) (h : IsStep D e a j b k) {i r : ℤ} (hr : 0 ≤ r) (hr' : r < e) :
    stepIndex e i (r + 1) a j b k - stepIndex e i r a j b k =
      net (i, r) (i + 1, r) (a, j) (b, k) - (half i r (b, k) - half i r (a, j)) := by
  obtain ⟨h0, h⟩ := h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩
  · simp only [stepIndex_right, net_mk, half]
    split_ifs <;> omega
  · simp only [stepIndex_left, net_mk, half]
    split_ifs <;> omega
  · simp only [stepIndex_add, net_mk, right, half]
    split_ifs <;> omega
  · simp only [stepIndex_sub, net_mk, right, half]
    split_ifs <;> omega
  · simp only [stepIndex_fold, net_mk, right, half]
    split_ifs <;> omega
  · obtain rfl : k = j := by omega
    simp only [stepIndex_fold' hD _ _ h2 h3, net_mk, right, half]
    split_ifs <;> omega

lemma stepIndex_symm_zero (h : IsStep D e a j b k) (i : ℤ) :
    stepIndex e (-i - 1) 0 a j b k = stepIndex e i 0 a j b k := by
  obtain ⟨h0, h⟩ := h
  unfold stepIndex right
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩ <;>
    split_ifs <;> omega

lemma stepIndex_symm_top (h : IsStep D e a j b k) (i : ℤ) :
    stepIndex e (D - i - 1) e a j b k = stepIndex e i e a j b k := by
  obtain ⟨h0, h⟩ := h
  unfold stepIndex right
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩ <;>
    split_ifs <;> omega

/-- The index on the left of the step from `(a, j)` to `(b, k)` is `m`. -/
structure LeftIs (D e : ℤ) (I : ℤ → ℤ → ℤ) (m a j b k : ℤ) : Prop where
  rt : b = a + 1 → k = j → I a (j + 1) = m
  lt : b = a - 1 → k = j → I (a - 1) j = m
  up : (b, k) = up D e a j → I (a - 1) (j + 1) = m
  dn : (b, k) = dn a j → I a j = m

/-- The same, seen from the end of the step. -/
structure LeftIs' (D e : ℤ) (I : ℤ → ℤ → ℤ) (m a j b k : ℤ) : Prop where
  lt : a = b - 1 → j = k → I (b - 1) (k + 1) = m
  rt : a = b + 1 → j = k → I b k = m
  dn : (a, j) = FoldedStrip.dn b k → I (b - 1) k = m
  up : (a, j) = FoldedStrip.up D e b k → I b (k + 1) = m

lemma exists_leftIs (hD : D ≠ 0) (I : ℤ → ℤ → ℤ) (h : IsStep D e a j b k) :
    ∃ m, LeftIs D e I m a j b k := by
  obtain ⟨h0, h⟩ := h
  have hu : (b, k) = up D e a j → (j + 1 = e ∧ b = D - a ∧ k = j) ∨ (j + 1 = e ∧ b = a ∧ k = j) ∨
      (b = a ∧ k = j + 1) := by
    unfold up
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have hu' : (b, k) = up D e a j → j + 1 = e → b ≠ a + 1 ∧ b ≠ a - 1 := by
    unfold up
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have hd : (b, k) = dn a j → (j = 0 ∧ k = j ∧ b = -a) ∨ (b = a ∧ k = j - 1) := by
    unfold dn
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  rcases h with h | h | h | h | h | h
  · exact ⟨I a (j + 1), fun _ _ => rfl, by omega, fun g => by have := hu g; have := hu' g; omega,
      fun g => by have := hd g; omega⟩
  · exact ⟨I (a - 1) j, by omega, fun _ _ => rfl, fun g => by have := hu g; have := hu' g; omega,
      fun g => by have := hd g; omega⟩
  · exact ⟨I (a - 1) (j + 1), by omega, by omega, fun _ => rfl, fun g => by have := hd g; omega⟩
  · exact ⟨I a j, by omega, by omega, fun g => by have := hu g; omega, fun _ => rfl⟩
  · exact ⟨I a j, by omega, by omega, fun g => by have := hu g; omega, fun _ => rfl⟩
  · exact ⟨I (a - 1) (j + 1), by omega, by omega, fun _ => rfl, fun g => by have := hd g; omega⟩

lemma LeftIs.arrive {I : ℤ → ℤ → ℤ} {m : ℤ} (h : LeftIs D e I m a j b k)
    (hs : IsStep D e a j b k) (h0 : ∀ i, I (-i - 1) 0 = I i 0)
    (h1 : ∀ i, I (D - i - 1) e = I i e) : LeftIs' D e I m a j b k := by
  obtain ⟨hr, hs⟩ := hs
  constructor
  · rintro rfl rfl
    exact h.rt (by ring) rfl
  · rintro rfl rfl
    simpa using h.lt (by ring) rfl
  · intro e'
    unfold FoldedStrip.dn at e'
    split_ifs at e' with hk <;> rw [Prod.mk.injEq] at e' <;> obtain ⟨rfl, rfl⟩ := e'
    · subst hk
      rw [← h.dn (by simp [FoldedStrip.dn]), ← h0]
      congr 1
      ring
    · have := h.up (by unfold FoldedStrip.up; rw [if_neg (by omega)]; simp)
      simpa using this
  · intro e'
    unfold FoldedStrip.up at e'
    split_ifs at e' with hk hk' <;> rw [Prod.mk.injEq] at e' <;> obtain ⟨rfl, rfl⟩ := e'
    · omega
    · rw [← h.up (by
        unfold FoldedStrip.up
        rw [if_pos hk, if_neg (by omega)]
        simp), hk, ← h1]
    · exact h.dn (by unfold FoldedStrip.dn; rw [if_neg (by omega)]; simp)

/-- **Turning at a vertex** keeps the index on the left, if the index changes only across the two
edges that are used there. -/
lemma LeftIs'.turn {I : ℤ → ℤ → ℤ} {m c n : ℤ} (hD : D ≠ 0) {F : ℤ × ℤ → ℤ}
    (h : LeftIs' D e I m a j b k)
    (hw : IsStep D e a j b k) (hv : IsStep D e b k c n) (hne : ¬ (a = c ∧ j = n))
    (hU : I (b - 1) (k + 1) - I b (k + 1) = F (FoldedStrip.up D e b k))
    (hB : I (b - 1) k - I b k = -F (FoldedStrip.dn b k))
    (hR : I b (k + 1) - I b k = F (b + 1, k))
    (hL : I (b - 1) (k + 1) - I (b - 1) k = -F (b - 1, k))
    (hF : ∀ x y, ¬ (x = a ∧ y = j) → ¬ (x = c ∧ y = n) → F (x, y) = 0) :
    LeftIs D e I m b k c n := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  -- the four neighbours of `(b, k)` are different, or `(b, k)` itself
  have hw' : (a, j) = (b - 1, k) ∨ (a, j) = (b + 1, k) ∨ (a, j) = FoldedStrip.dn b k ∨
      (a, j) = FoldedStrip.up D e b k := by
    obtain ⟨h0, h⟩ := hw
    unfold FoldedStrip.up FoldedStrip.dn
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  have key : ∀ x y, (x, y) ≠ (a, j) → (x, y) ≠ (c, n) → F (x, y) = 0 := fun x y p q =>
    hF x y (fun e => p (by rw [e.1, e.2])) fun e => q (by rw [e.1, e.2])
  have key : ∀ z, z ≠ (a, j) → z ≠ (c, n) → F z = 0 := fun ⟨x, y⟩ => key x y
  have hwb : (a, j) ≠ (b, k) := fun h => by
    obtain ⟨h0, hs⟩ := hw
    rw [Prod.mk.injEq] at h
    omega
  have hvb : (c, n) ≠ (b, k) := fun h => by
    obtain ⟨h0, hs⟩ := hv
    rw [Prod.mk.injEq] at h
    omega
  have n1 : (b - 1, k) ≠ (b + 1, k) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have n2 : (b - 1, k) ≠ FoldedStrip.dn b k := by
    unfold FoldedStrip.dn; split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  have n3 : (b + 1, k) ≠ FoldedStrip.dn b k := by
    unfold FoldedStrip.dn; split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  have n4 : (b - 1, k) ≠ FoldedStrip.up D e b k := by
    unfold FoldedStrip.up; split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  have n5 : (b + 1, k) ≠ FoldedStrip.up D e b k := by
    unfold FoldedStrip.up; split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega
  have n6 : FoldedStrip.up D e b k = FoldedStrip.dn b k → FoldedStrip.dn b k = (b, k) := by
    unfold FoldedStrip.up FoldedStrip.dn
    split_ifs <;> simp only [Prod.mk.injEq, and_true] <;> omega
  have n7 : (a, j) = FoldedStrip.up D e b k → (a, j) ≠ FoldedStrip.dn b k := fun h h' =>
    hwb (h'.trans (n6 (h.symm.trans h')))
  have n8 : (c, n) = FoldedStrip.up D e b k → (c, n) ≠ FoldedStrip.dn b k := fun h h' =>
    hvb (h'.trans (n6 (h.symm.trans h')))
  clear n6
  have hne : (a, j) ≠ (c, n) := fun h => hne (by simpa using h)
  generalize hU' : FoldedStrip.up D e b k = U at *
  generalize hB' : FoldedStrip.dn b k = B at *
  have h1' : (a, j) = (b - 1, k) → I (b - 1) (k + 1) = m := fun h => by
    rw [Prod.mk.injEq] at h; exact h1 h.1 h.2
  have h2' : (a, j) = (b + 1, k) → I b k = m := fun h => by
    rw [Prod.mk.injEq] at h; exact h2 h.1 h.2
  have main : ((c, n) = (b + 1, k) → I b (k + 1) = m) ∧ ((c, n) = (b - 1, k) → I (b - 1) k = m) ∧
      ((c, n) = U → I (b - 1) (k + 1) = m) ∧ ((c, n) = B → I b k = m) := by
    have k1 := key (b + 1, k)
    have k2 := key (b - 1, k)
    have k3 := key U
    have k4 := key B
    clear hF h1 h2 hw hv key hU' hB'
    generalize (b + 1, k) = R at *
    generalize (b - 1, k) = L at *
    generalize (a, j) = w at *
    generalize (c, n) = v at *
    generalize (b, k) = u at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> rcases hw' with rfl | rfl | rfl | rfl <;> grind

  exact ⟨fun p q => main.1 (by rw [p, q]), fun p q => main.2.1 (by rw [p, q]),
    fun h => main.2.2.1 (h.trans hU'), fun h => main.2.2.2 (h.trans hB')⟩

end steps

/-- A closed sequence of sites without other repetitions, along the edges of the strip. -/
structure IsLoop (D e : ℤ) (l : ℕ) (p : ℕ → ℤ × ℤ) : Prop where
  three_le : 3 ≤ l
  closed : p l = p 0
  inj : ∀ i j, i < l → j < l → p i = p j → i = j
  step : ∀ i, i < l → IsStep D e (p i).1 (p i).2 (p (i + 1)).1 (p (i + 1)).2

/-- How often the loop goes from `y` to `z`, minus how often it goes back. -/
def flow (l : ℕ) (p : ℕ → ℤ × ℤ) (y z : ℤ × ℤ) : ℤ := ∑ i ∈ range l, net y z (p i) (p (i + 1))

/-- The index of the face `(i, r)`. -/
def index (e : ℤ) (l : ℕ) (p : ℕ → ℤ × ℤ) (i r : ℤ) : ℤ :=
  ∑ t ∈ range l, stepIndex e i r (p t).1 (p t).2 (p (t + 1)).1 (p (t + 1)).2

lemma flow_swap (l : ℕ) (p : ℕ → ℤ × ℤ) (y z : ℤ × ℤ) : flow l p z y = -flow l p y z := by
  unfold flow net
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma flow_eq_zero {l : ℕ} {p : ℕ → ℤ × ℤ} {y z : ℤ × ℤ}
    (h1 : ∀ i < l, ¬ (p i = y ∧ p (i + 1) = z)) (h2 : ∀ i < l, ¬ (p i = z ∧ p (i + 1) = y)) :
    flow l p y z = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  unfold net
  rw [if_neg (h1 i hi), if_neg (h2 i hi), sub_zero]

namespace IsLoop
variable {D e : ℤ} {l : ℕ} {p : ℕ → ℤ × ℤ}

lemma inj_succ (h : IsLoop D e l p) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e : p (i + 1) = p (j + 1)) : i = j := by
  have h3 := h.three_le
  rcases (show i + 1 < l ∨ i + 1 = l by omega) with hi' | hi' <;>
    rcases (show j + 1 < l ∨ j + 1 = l by omega) with hj' | hj'
  · have := h.inj _ _ hi' hj' e
    omega
  · rw [hj', h.closed] at e
    have := h.inj _ _ hi' (by omega) e
    omega
  · rw [hi', h.closed] at e
    have := h.inj _ _ (by omega) hj' e
    omega
  · omega

/-- No edge is used in both directions. -/
lemma not_back (h : IsLoop D e l p) {i j : ℕ} (hi : i < l) (hj : j < l)
    (e1 : p j = p (i + 1)) (e2 : p (j + 1) = p i) : False := by
  have h3 := h.three_le
  rcases (show i + 1 < l ∨ i + 1 = l by omega) with hi' | hi'
  · obtain rfl := h.inj _ _ hj hi' e1
    rcases (show i + 1 + 1 < l ∨ i + 1 + 1 = l by omega) with hj' | hj'
    · have := h.inj _ _ hj' hi e2
      omega
    · rw [hj', h.closed] at e2
      have := h.inj _ _ (by omega) hi e2
      omega
  · rw [hi', h.closed] at e1
    obtain rfl := h.inj _ _ hj (by omega) e1
    have := h.inj _ _ (by omega) hi e2
    omega

lemma flow_eq_one (h : IsLoop D e l p) {i : ℕ} (hi : i < l) : flow l p (p i) (p (i + 1)) = 1 := by
  unfold flow
  rw [sum_eq_single_of_mem i (mem_range.2 hi)]
  · unfold net
    rw [if_pos ⟨rfl, rfl⟩, if_neg fun e => h.not_back hi hi e.1 e.2, sub_zero]
  · intro j hj hne
    rw [mem_range] at hj
    unfold net
    rw [if_neg fun e => hne (h.inj _ _ hj hi e.1), if_neg fun e => h.not_back hi hj e.1 e.2,
      sub_zero]

/-- At an inner vertex, only the edges to its two neighbours are used. -/
lemma flow_eq_zero_of_ne (h : IsLoop D e l p) {i : ℕ} (hi : i + 1 < l) {z : ℤ × ℤ} (h1 : z ≠ p i)
    (h2 : z ≠ p (i + 1 + 1)) : flow l p (p (i + 1)) z = 0 := by
  refine flow_eq_zero (fun j hj e => ?_) fun j hj e => ?_
  · obtain rfl := h.inj _ _ hj hi e.1
    exact h2 e.2.symm
  · obtain rfl := h.inj_succ hj (by omega) e.2
    exact h1 e.1.symm

lemma index_up (h : IsLoop D e l p) (hD : D ≠ 0) (i : ℤ) {r : ℤ} (hr : 0 ≤ r) :
    index e l p (i - 1) (r + 1) - index e l p i (r + 1) = flow l p (i, r) (up D e i r) := by
  unfold index flow
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun t ht => stepIndex_up hD (h.step t (mem_range.1 ht)) hr

lemma index_dn (h : IsLoop D e l p) (hD : D ≠ 0) (i : ℤ) {r : ℤ} (hr : r < e) :
    index e l p (i - 1) r - index e l p i r = -flow l p (i, r) (dn i r) := by
  unfold index flow
  rw [← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun t ht => stepIndex_dn hD (h.step t (mem_range.1 ht)) hr

lemma index_row (h : IsLoop D e l p) (hD : D ≠ 0) (i : ℤ) {r : ℤ} (hr : 0 ≤ r) (hr' : r < e) :
    index e l p i (r + 1) - index e l p i r = flow l p (i, r) (i + 1, r) := by
  have h0 : ∑ t ∈ range l, (half i r (p (t + 1)) - half i r (p t)) = 0 := by
    rw [sum_range_sub fun t => half i r (p t), h.closed, sub_self]
  unfold index flow
  rw [← sum_sub_distrib, ← sub_zero (∑ t ∈ range l, net _ _ _ _), ← h0, ← sum_sub_distrib]
  exact sum_congr rfl fun t ht => stepIndex_row hD (h.step t (mem_range.1 ht)) hr hr'

lemma index_symm_zero (h : IsLoop D e l p) (i : ℤ) : index e l p (-i - 1) 0 = index e l p i 0 :=
  sum_congr rfl fun t ht => stepIndex_symm_zero (h.step t (mem_range.1 ht)) i

lemma index_symm_top (h : IsLoop D e l p) (i : ℤ) :
    index e l p (D - i - 1) e = index e l p i e :=
  sum_congr rfl fun t ht => stepIndex_symm_top (h.step t (mem_range.1 ht)) i

/-- The index on the left is the same all along the loop. -/
lemma exists_left (h : IsLoop D e l p) (hD : D ≠ 0) :
    ∃ m, ∀ i, i < l →
      LeftIs D e (index e l p) m (p i).1 (p i).2 (p (i + 1)).1 (p (i + 1)).2 := by
  have h3 := h.three_le
  obtain ⟨m, hm⟩ := exists_leftIs hD (index e l p) (h.step 0 (by omega))
  refine ⟨m, fun i => ?_⟩
  induction i with
  | zero => exact fun _ => hm
  | succ i ih =>
    intro hi
    have hi' : i < l := by omega
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h.step (i + 1) hi
    refine ((ih hi').arrive (h.step i hi') h.index_symm_zero h.index_symm_top).turn hD
      (F := flow l p (p (i + 1))) (h.step i hi') (h.step (i + 1) hi)
      (fun e => h.not_back hi' hi rfl (Prod.ext e.1 e.2).symm) (h.index_up hD _ h1)
      (h.index_dn hD _ h2) (h.index_row hD _ h1 h2) ?_ fun x y hx hy =>
        h.flow_eq_zero_of_ne hi (fun e => hx ⟨by rw [← e], by rw [← e]⟩)
          fun e => hy ⟨by rw [← e], by rw [← e]⟩
    have := h.index_row hD ((p (i + 1)).1 - 1) h1 h2
    rw [sub_add_cancel, flow_swap] at this
    exact this

/-- In every row, the index changes only between `m - 1` and `m`, and it is `0` far to the right. So
if it is not `0`, then `0` is one of these two values. -/
lemma index_eq_zero_or (h : IsLoop D e l p) (hD : D ≠ 0) : ∃ m, ∀ i r, 0 ≤ r → r ≤ e →
    index e l p i r = 0 ∨ (0 ≤ m ∧ m ≤ 1 ∧ m - 1 ≤ index e l p i r ∧ index e l p i r ≤ m) := by
  obtain ⟨m, hm⟩ := h.exists_left hD
  refine ⟨m, fun i r hr hr' => ?_⟩
  set I := index e l p with hI
  have hs := h.step 0 (by have := h.three_le; omega)
  have he : 0 < e := by
    obtain ⟨h1, -⟩ := hs
    omega
  -- the value changes by a step to the left only between `m - 1` and `m`
  have change : ∀ x, I (x - 1) r = I x r ∨ (I (x - 1) r = m ∧ I x r = m - 1) ∨
      (I (x - 1) r = m - 1 ∧ I x r = m) := fun x => by
    rcases (show r = 0 ∨ 1 ≤ r by omega) with rfl | h1
    · have e1 := h.index_dn hD x he
      rw [← hI] at e1
      by_cases h1 : ∃ t < l, p t = (x, 0) ∧ p (t + 1) = dn x 0
      · obtain ⟨t, ht, e2, e3⟩ := h1
        have hf := h.flow_eq_one ht
        have hl := (hm t ht).dn (by rw [Prod.mk.eta, e2, e3])
        rw [e2] at hl
        rw [e2, e3] at hf
        exact .inr (.inr ⟨by linarith, hl⟩)
      · by_cases h2 : ∃ t < l, p t = dn x 0 ∧ p (t + 1) = (x, 0)
        · obtain ⟨t, ht, e2, e3⟩ := h2
          have hf := h.flow_eq_one ht
          have hl := (hm t ht).dn (by rw [Prod.mk.eta, e2, e3]; simp [dn])
          have hl' : I (-x) 0 = m := by simpa [e2, dn] using hl
          have hx := h.index_symm_zero (-x)
          rw [← hI, neg_neg, hl'] at hx
          rw [e2, e3, flow_swap] at hf
          exact .inr (.inl ⟨hx, by linarith⟩)
        · rw [flow_eq_zero (fun t ht e => h1 ⟨t, ht, e⟩) fun t ht e => h2 ⟨t, ht, e⟩] at e1
          omega
    · obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by ring⟩
      have e1 := h.index_up hD x (r := r) (by omega)
      rw [← hI] at e1
      by_cases h1 : ∃ t < l, p t = (x, r) ∧ p (t + 1) = up D e x r
      · obtain ⟨t, ht, e2, e3⟩ := h1
        have hf := h.flow_eq_one ht
        have hl := (hm t ht).up (by rw [Prod.mk.eta, e2, e3])
        rw [e2] at hl
        rw [e2, e3] at hf
        exact .inr (.inl ⟨hl, by linarith⟩)
      · by_cases h2 : ∃ t < l, p t = up D e x r ∧ p (t + 1) = (x, r)
        · obtain ⟨t, ht, e2, e3⟩ := h2
          have hf := h.flow_eq_one ht
          have hl := (hm t ht).arrive (h.step t ht) h.index_symm_zero h.index_symm_top
          have hl := hl.up (by rw [Prod.mk.eta, e2, e3])
          rw [e3] at hl
          rw [e2, e3, flow_swap] at hf
          exact .inr (.inr ⟨by linarith, hl⟩)
        · rw [flow_eq_zero (fun t ht e => h1 ⟨t, ht, e⟩) fun t ht e => h2 ⟨t, ht, e⟩] at e1
          omega
  -- far to the right, the value is `0`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ t ≤ l, (p t).1 ≤ M := by
    refine ⟨∑ t ∈ range (l + 1), |(p t).1|, fun t ht => (le_abs_self _).trans ?_⟩
    exact single_le_sum (f := fun t => |(p t).1|) (fun t _ => abs_nonneg _)
      (mem_range.2 (by omega))
  have far : ∀ x, M ≤ x → I x r = 0 := fun x hx => by
    refine sum_eq_zero fun t ht => ?_
    rw [mem_range] at ht
    have h1 := hM t ht.le
    have h2 := hM (t + 1) ht
    unfold stepIndex right
    rw [if_neg (c := x < (p t).1) (by omega), if_neg (c := x < (p (t + 1)).1) (by omega)]
    simp
  have all : ∀ n : ℕ, ∀ x, M ≤ x + n →
      I x r = 0 ∨ (0 ≤ m ∧ m ≤ 1 ∧ m - 1 ≤ I x r ∧ I x r ≤ m) := by
    intro n
    induction n with
    | zero => exact fun x hx => .inl (far x (by simpa using hx))
    | succ n ih =>
      intro x hx
      have h1 := ih (x + 1) (by push_cast at hx; linarith)
      have h2 := change (x + 1)
      rw [add_sub_cancel_right] at h2
      omega
  exact all (M - i).toNat i (by have := Int.self_le_toNat (M - i); linarith)

end IsLoop

/-- The site of the plane grid of a site of the strip. -/
def toPlane {E : ℕ} (u : ℤ × Fin E) : ℤ × ℤ := (u.1, (u.2.val : ℤ))

lemma toPlane_injective {E : ℕ} : Function.Injective (toPlane (E := E)) := by
  rintro ⟨a, j⟩ ⟨b, k⟩ h
  simp only [toPlane, Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 (Fin.ext h.2)

lemma isStep_of_adj {D : ℤ} {E : ℕ} {u v : ℤ × Fin E} (h : (foldedStrip D E).Adj u v) :
    IsStep D E (toPlane u).1 (toPlane u).2 (toPlane v).1 (toPlane v).2 := by
  obtain ⟨a, j, hj⟩ := u
  obtain ⟨b, k, hk⟩ := v
  simp only [foldedStrip, fromRel_adj, ne_eq, Prod.mk.injEq, Fin.mk.injEq] at h
  simp only [IsStep, toPlane]
  omega

/-- The direction of a fold is the change of the index at the faces that contain the centres of the
folds. -/
lemma sign_eq_stepIndex {D e a j b k : ℤ} (hD : D ≠ 0) (h : IsStep D e a j b k) :
    (if (j = 0 ∧ k = 0 ∧ a + b = 0) ∨ (Even D ∧ j + 1 = e ∧ k + 1 = e ∧ a + b = D)
      then (b - a).sign else 0) =
      stepIndex e 0 0 a j b k - if Even D then stepIndex e (D / 2) e a j b k else 0 := by
  obtain ⟨h0, h⟩ := h
  simp only [Int.even_iff]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl, rfl⟩ |
      ⟨rfl, h1, h2, h3, h4, h5⟩
  · rw [if_neg (by omega), stepIndex_right, stepIndex_right]
    simp
  · rw [if_neg (by omega), stepIndex_left, stepIndex_left]
    simp
  · rw [if_neg (by omega), stepIndex_add, stepIndex_add]
    split_ifs <;> omega
  · rw [if_neg (by omega), stepIndex_sub, stepIndex_sub]
    split_ifs <;> omega
  · rw [if_pos (by omega), stepIndex_fold, stepIndex_fold, if_pos rfl]
    unfold right
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [Int.sign_eq_one_of_pos (by omega)]
      split_ifs <;> omega
    · rw [Int.sign_eq_neg_one_of_neg (by omega)]
      split_ifs <;> omega
  · obtain rfl : k = j := by omega
    rw [stepIndex_fold' hD _ _ h2 h3, stepIndex_fold' hD _ _ h2 h3]
    unfold right
    rcases Int.emod_two_eq_zero_or_one D with hp | hp
    · rw [if_pos (.inr ⟨hp, h4, h4, by ring⟩)]
      rcases lt_or_gt_of_ne h1 with h | h
      · rw [Int.sign_eq_neg_one_of_neg (by omega)]
        split_ifs <;> omega
      · rw [Int.sign_eq_one_of_pos (by omega)]
        split_ifs <;> omega
    · rw [if_neg (by omega)]
      split_ifs <;> omega

/-- The offset of a step is a coboundary plus the change of the index at the faces that contain the
centres of the folds. -/
lemma stripOffset_eq {D : ℤ} {E : ℕ} (hD : D ≠ 0) {u v : ℤ × Fin E}
    (h : (foldedStrip D E).Adj u v) :
    stripOffset D E u v = ((v.1 + v.2.val) % 2 - (u.1 + u.2.val) % 2) +
      (stepIndex E 0 0 (toPlane u).1 (toPlane u).2 (toPlane v).1 (toPlane v).2 -
        if Even D then
          stepIndex E (D / 2) E (toPlane u).1 (toPlane u).2 (toPlane v).1 (toPlane v).2
        else 0) := by
  unfold stripOffset
  rw [add_right_inj, ← sign_eq_stepIndex hD (isStep_of_adj h)]
  simp only [toPlane]
  exact if_congr (or_congr (by omega) (and_congr_right fun _ => by omega)) rfl rfl

end FoldedStrip

open FoldedStrip

/-- **The offsets around a cycle** of the folded strip add up to `-1`, `0` or `1`. -/
theorem abs_walkSum_stripOffset_le_one {D : ℤ} {E : ℕ} (hD : D ≠ 0) {v : ℤ × Fin E}
    (c : (foldedStrip D E).Walk v v) (hc : c.IsCycle) : |walkSum (stripOffset D E) c| ≤ 1 := by
  have hl : IsLoop D E c.length fun i => toPlane (c.getVert i) :=
    { three_le := hc.three_le_length
      closed := by simp
      inj := fun i j hi hj e => hc.getVert_injOn' (show i ≤ c.length - 1 by omega)
        (show j ≤ c.length - 1 by omega) (toPlane_injective e)
      step := fun i hi => isStep_of_adj (c.adj_getVert_succ hi) }
  obtain ⟨m, hm⟩ := hl.index_eq_zero_or hD
  have h1 := hm 0 0 le_rfl (by positivity)
  have h2 := hm (D / 2) E (by positivity) le_rfl
  have key : walkSum (stripOffset D E) c = index E c.length (fun i => toPlane (c.getVert i)) 0 0 -
      if Even D then index E c.length (fun i => toPlane (c.getVert i)) (D / 2) E else 0 := by
    rw [walkSum_eq_sum_range,
      sum_congr rfl fun i hi => stripOffset_eq hD (c.adj_getVert_succ (mem_range.1 hi)),
      sum_add_distrib, sum_range_sub fun i => ((c.getVert i).1 + (c.getVert i).2.val) % 2]
    simp only [Walk.getVert_length, Walk.getVert_zero, sub_self, zero_add, sum_sub_distrib]
    split_ifs
    · rfl
    · simp [index]
  rw [key, abs_le]
  split_ifs <;> omega

lemma stripOffset_anti (D : ℤ) (E : ℕ) (p q : ℤ × Fin E) :
    stripOffset D E q p = -stripOffset D E p q := by
  have h : ((q.2.val = 0 ∧ p.2.val = 0 ∧ q.1 + p.1 = 0) ∨
      (Even D ∧ q.2.val + 1 = E ∧ p.2.val + 1 = E ∧ q.1 + p.1 = D)) ↔
      ((p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 + q.1 = 0) ∨
      (Even D ∧ p.2.val + 1 = E ∧ q.2.val + 1 = E ∧ p.1 + q.1 = D)) := by
    rw [add_comm q.1]
    tauto
  unfold stripOffset
  rw [if_congr h rfl rfl, ← neg_sub q.1 p.1, Int.sign_neg]
  split_ifs <;> ring

lemma stripOffset_odd {D : ℤ} {E : ℕ} {p q : ℤ × Fin E} (h : (foldedStrip D E).Adj p q) :
    Odd (stripOffset D E p q) := by
  obtain ⟨a, i, hi⟩ := p
  obtain ⟨b, j, hj⟩ := q
  simp only [foldedStrip, fromRel_adj, ne_eq, Prod.mk.injEq, Fin.mk.injEq] at h
  simp only [stripOffset, Int.odd_iff, Int.even_iff]
  rcases lt_trichotomy (b - a) 0 with hs | hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs]; split_ifs <;> omega
  · rw [hs, Int.sign_zero]; split_ifs <;> omega
  · rw [Int.sign_eq_one_of_pos hs]; split_ifs <;> omega

/-- **Finite subgraphs of the folded strip are h-perfect**: so is every finite graph with an
injective map to the sites of the strip that takes edges to edges. -/
theorem hPerfect_of_le_foldedStrip {V : Type*} [Finite V] {G : SimpleGraph V} {D : ℤ} {E : ℕ}
    (hD : D ≠ 0) (ψ : V → ℤ × Fin E) (hψ : Function.Injective ψ)
    (hG : G ≤ (foldedStrip D E).comap ψ) : HPerfect G := by
  let φ : G →g foldedStrip D E := ⟨ψ, fun h => hG h⟩
  refine hPerfect_of_odd_offsets (fun a b => stripOffset D E (ψ a) (ψ b))
    (fun u v _ => stripOffset_anti _ _ _ _) (fun u v h => stripOffset_odd (hG h)) fun v c hc => ?_
  have := abs_walkSum_stripOffset_le_one hD (c.map φ) (hc.map (f := φ) hψ)
  simp only [walkSum, Walk.darts_map, List.map_map] at this ⊢
  exact this

/-- For example, the 5-cycle: its sites are `(-2, 0), …, (2, 0)`, and the edge from `4` to `0` is
the fold from `(2, 0)` to `(-2, 0)`. -/
example : HPerfect (cycleGraph 5) := by
  refine hPerfect_of_le_foldedStrip (D := 1) (E := 2) one_ne_zero (fun v => ((v.val : ℤ) - 2, 0))
    (fun u v h => ?_) fun u v h => ?_
  · simpa [Fin.ext_iff] using h
  · rw [cycleGraph_adj] at h
    simp only [comap_adj, foldedStrip, fromRel_adj]
    revert u v
    decide

end ErdosSwarm.Erdos530HPerfect
