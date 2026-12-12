import ErdosSwarm.Erdos530Gap9295.Data

/-!
# The edge-row centers of the plan-9295 row of Erdős #530, and `EdgeRows` per length

This is Gap93's `EdgeCenters` for the plan-9295 `EdgeRows`. The lengths are
`300 ≤ n ≤ 1536`. The progression centers `n − 768 ≤ i ≤ n/2` are taken at every even `n`.
The capped center `i = n − 768` (right arm `768`) is taken at every `n ≥ 768`. `centers n`
lists the capped center first and then the progression centers other than it.

* `mem_centers`: `i ∈ centers n` iff `i ≤ n` and the arms `a = i`, `b = n − i` satisfy the
  hypotheses `ArmPair` of `EdgeRows` (`a ≤ b ≤ 768`, `300 ≤ a + b`, `2 ∣ a + b ∨ b = 768`).
* `edgeRows_iff_lengthRows`: `EdgeRows` holds iff every length `n ∈ lengths` has
  `LengthRows n`. That means rows at every edge shift `s ≤ 327 ∨ n < s + 327` of every
  center in `centers n`, with `EdgeRows`'s exact shoulder conclusions (`CenterRows`).
* Counts, by kernel computation: `136900` progression centers and `769` capped centers,
  `385` of them shared, so `137284` centers in all. `card_armPairs` counts the arm pairs
  `a, b ≤ 768` of `EdgeRows`.
-/

namespace ErdosSwarm.Erdos530Gap9295.EdgeCenters

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap9295

/-- The arm hypotheses of `EdgeRows` for the left arm `a` and the right arm `b`. -/
def ArmPair (a b : ℕ) : Prop := a ≤ b ∧ b ≤ 768 ∧ 300 ≤ a + b ∧ (2 ∣ a + b ∨ b = 768)

instance (a b : ℕ) : Decidable (ArmPair a b) := by unfold ArmPair; infer_instance

/-- The lengths `300 ≤ n ≤ 1536`. -/
def lengths : List ℕ := List.range' 300 1237

/-- The capped center `i = n − 768` (right arm `768`) of a length `768 ≤ n ≤ 1536`. -/
def cappedCenters (n : ℕ) : List ℕ := if 768 ≤ n ∧ n ≤ 1536 then [n - 768] else []

/-- The progression centers `n − 768 ≤ i ≤ n/2` of an even length `n ≥ 300`. -/
def gridCenters (n : ℕ) : List ℕ :=
  if 300 ≤ n ∧ 2 ∣ n then List.range' (n - 768) (n / 2 + 1 - (n - 768)) else []

/-- The centers of length `n`: the capped center, then the progression centers other
than it. -/
def centers (n : ℕ) : List ℕ := cappedCenters n ++ (gridCenters n).filter (· ∉ cappedCenters n)

theorem mem_lengths {n : ℕ} : n ∈ lengths ↔ 300 ≤ n ∧ n ≤ 1536 := by
  simp only [lengths, List.mem_range'_1]; omega

theorem mem_cappedCenters {n i : ℕ} :
    i ∈ cappedCenters n ↔ 768 ≤ n ∧ n ≤ 1536 ∧ i = n - 768 := by
  unfold cappedCenters; split_ifs with h <;> simp <;> omega

theorem mem_gridCenters {n i : ℕ} :
    i ∈ gridCenters n ↔ 300 ≤ n ∧ 2 ∣ n ∧ n - 768 ≤ i ∧ 2 * i ≤ n := by
  unfold gridCenters; split_ifs with h
  · simp only [List.mem_range'_1]; omega
  · simp only [List.not_mem_nil, false_iff]; omega

theorem mem_centers {n i : ℕ} : i ∈ centers n ↔ i ≤ n ∧ ArmPair i (n - i) := by
  simp only [centers, List.mem_append, List.mem_filter, decide_eq_true_eq, mem_cappedCenters,
    mem_gridCenters, ArmPair]
  omega

/-- The enumeration in arm coordinates `a = i`, `b = n − i`. -/
theorem mem_centers_add {a b : ℕ} : a ∈ centers (a + b) ↔ ArmPair a b := by
  rw [mem_centers, Nat.add_sub_cancel_left]; simp

theorem nodup_centers (n : ℕ) : (centers n).Nodup := by
  rw [centers, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · unfold cappedCenters; split_ifs <;> simp
  · refine List.Nodup.filter _ ?_
    unfold gridCenters; split_ifs
    · exact List.nodup_range' _
    · exact List.nodup_nil
  · intro x hx y hy hxy
    subst hxy
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact hy.2 hx

theorem centers_eq_nil {n : ℕ} (hn : ¬(300 ≤ n ∧ n ≤ 1536)) : centers n = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  have := (mem_centers.1 hi).2
  simp only [ArmPair] at this
  omega

/-- An odd length has only its capped center. -/
theorem centers_of_odd {n : ℕ} (hn : ¬ 2 ∣ n) : centers n = cappedCenters n := by
  have : gridCenters n = [] := by unfold gridCenters; rw [if_neg (by omega)]
  simp [centers, this]

/- ## The edge rows, center by center and length by length -/

/-- The rows of center `i` of length `n` at every edge shift, with the shoulder conclusions of
`EdgeRows` for the arms `a = i`, `b = n − i`. -/
def CenterRows (n i : ℕ) : Prop :=
  ∀ s ≤ n, (s ≤ 327 ∨ n < s + 327) →
    ∃ c : Nodes n → ℝ, RowOK n i s c ∧
      (n - i = 768 → Shoulder i (i + 384) c) ∧ (i = 768 → Shoulder i (i - 384) c)

/-- The edge rows of every center of length `n`. -/
def LengthRows (n : ℕ) : Prop := ∀ i ∈ centers n, CenterRows n i

theorem lengthRows_of_not_mem {n : ℕ} (hn : n ∉ lengths) : LengthRows n := by
  intro i hi
  rw [centers_eq_nil (mem_lengths.not.1 hn)] at hi
  simp at hi

/-- Assembly: the per-length rows give `EdgeRows`. -/
theorem edgeRows_of_lengthRows (h : ∀ n ∈ lengths, LengthRows n) : EdgeRows := by
  intro a b hab hb hn h2 s hs hedge
  have harm : ArmPair a b := ⟨hab, hb, hn, h2⟩
  have hlen : a + b ∈ lengths := mem_lengths.2 ⟨hn, by omega⟩
  obtain ⟨c, hc, h1, h2⟩ := h (a + b) hlen a (mem_centers_add.2 harm) s hs hedge
  exact ⟨c, hc, fun hb' => h1 (by omega), h2⟩

theorem lengthRows_of_edgeRows (h : EdgeRows) (n : ℕ) : LengthRows n := by
  intro i hi s hs hedge
  obtain ⟨hin, hab, hb, hn, h2⟩ := mem_centers.1 hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left] at hab hb hn h2 ⊢
  exact h i b hab hb hn h2 s hs hedge

theorem edgeRows_iff_lengthRows : EdgeRows ↔ ∀ n ∈ lengths, LengthRows n :=
  ⟨fun h n _ => lengthRows_of_edgeRows h n, edgeRows_of_lengthRows⟩

/-- The even-length cases of `EdgeRows` (`2 ∣ a + b` in place of `2 ∣ a + b ∨ b = 768`)
from the even lengths `300 ≤ n ≤ 1536`. The odd lengths are the capped centers alone. -/
theorem even_rows_of_lengthRows (h : ∀ n, 300 ≤ n → n ≤ 1536 → 2 ∣ n → LengthRows n) :
    ∀ a b : ℕ, a ≤ b → b ≤ 768 → 300 ≤ a + b → 2 ∣ a + b → ∀ s ≤ a + b,
      (s ≤ 327 ∨ a + b < s + 327) →
      ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) := by
  intro a b hab hb hn h2 s hs hedge
  have harm : ArmPair a b := ⟨hab, hb, hn, Or.inl h2⟩
  obtain ⟨c, hc, h1, h2⟩ := h (a + b) hn (by omega) h2 a (mem_centers_add.2 harm) s hs hedge
  exact ⟨c, hc, fun hb' => h1 (by omega), h2⟩

/- ## Counts -/

/-- The `136900` progression centers (arm pairs with `2 ∣ a + b`). -/
theorem grid_count : (lengths.map fun n => (gridCenters n).length).sum = 136900 := by
  decide +kernel

/-- The `769` capped centers (`b = 768`). -/
theorem capped_count : (lengths.map fun n => (cappedCenters n).length).sum = 769 := by
  decide +kernel

/-- The `385` capped centers that are also progression centers. -/
theorem overlap_count :
    (lengths.map fun n => ((cappedCenters n).filter (· ∈ gridCenters n)).length).sum = 385 := by
  decide +kernel

/-- The `137284 = 136900 + 769 − 385` distinct centers. -/
theorem centers_count : (lengths.map fun n => (centers n).length).sum = 137284 := by
  decide +kernel

/-- The arm pairs `(a, b) = (i, n − i)`, length by length. -/
def armPairs : List (ℕ × ℕ) := lengths.flatMap fun n => (centers n).map fun i => (i, n - i)

theorem mem_armPairs {p : ℕ × ℕ} : p ∈ armPairs ↔ ArmPair p.1 p.2 := by
  obtain ⟨a, b⟩ := p
  simp only [armPairs, List.mem_flatMap, List.mem_map, mem_lengths, Prod.mk.injEq]
  constructor
  · rintro ⟨n, -, i, hi, rfl, rfl⟩
    exact (mem_centers.1 hi).2
  · intro h
    have hn := h.2.2.1
    have hb := h.2.1
    have ha := h.1
    exact ⟨a + b, ⟨hn, by omega⟩, a, mem_centers_add.2 h, rfl, by omega⟩

theorem nodup_armPairs : armPairs.Nodup := by
  rw [armPairs, List.nodup_flatMap]
  refine ⟨fun n _ => (nodup_centers n).map_on ?_, ?_⟩
  · intro x _ y _ hxy
    exact (Prod.mk.injEq _ _ _ _ ▸ hxy).1
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 300) (n := 1237))
    intro n m hn hm hnm p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, hij⟩ := hq
    simp only [Prod.mk.injEq] at hij
    have := (mem_centers.1 hi).1
    have := (mem_centers.1 hj).1
    omega

theorem length_armPairs : armPairs.length = 137284 := by
  rw [armPairs, List.length_flatMap]
  simpa using centers_count

/-- The arm pairs of `EdgeRows`: `137284` pairs `a ≤ b ≤ 768`. -/
theorem card_armPairs :
    ((Finset.range 769 ×ˢ Finset.range 769).filter fun p => ArmPair p.1 p.2).card = 137284 := by
  have : ((Finset.range 769 ×ˢ Finset.range 769).filter fun p => ArmPair p.1 p.2) =
      armPairs.toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_toFinset,
      mem_armPairs]
    exact ⟨And.right, fun h => ⟨⟨by have := h.1; have := h.2.1; omega, by have := h.2.1; omega⟩, h⟩⟩
  rw [this, List.toFinset_card_of_nodup nodup_armPairs, length_armPairs]

end ErdosSwarm.Erdos530Gap9295.EdgeCenters
