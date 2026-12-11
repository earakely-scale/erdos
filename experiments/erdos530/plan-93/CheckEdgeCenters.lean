import ErdosSwarm

/-!
# Checks for the edge-row centers and the per-length assembly of `EdgeRows`

The enumeration is restated with its arm equivalence, and the assembly of `EdgeRows` from the
per-length rows is restated in both directions. The kernel checks the lengths `288`, `654`
(off the stride, below `768`: no center), `768` (the shared center `0` listed once), `769`
(the capped singleton `1`) and `1536` (the last center `768`, where both shoulder
implications fire), and the four counts. The Boolean per-length packed-cover check
`lengthCoversOK` and its assembly `edgeRows_of_lengthCoversOK` are restated, with two kernel
evaluations (vacuous at `654`, failing at `769` without records).
-/

open ErdosSwarm.Erdos530Gap93 ErdosSwarm.Erdos530Gap93.EdgeCenters

example {n i : ℕ} : i ∈ centers n ↔ i ≤ n ∧ ArmPair i (n - i) := mem_centers

example {a b : ℕ} : a ∈ centers (a + b) ↔
    a ≤ b ∧ b ≤ 768 ∧ 288 ≤ a + b ∧ (8 ∣ a + b ∨ b = 768) := mem_centers_add

example (n : ℕ) : (centers n).Nodup := nodup_centers n

example (h : ∀ n ∈ lengths, ∀ i ∈ centers n, ∀ s ≤ n, (s ≤ 327 ∨ n < s + 327) →
    ∃ c : Nodes n → ℝ, RowOK n i s c ∧
      (n - i = 768 → Shoulder i (i + 384) c) ∧ (i = 768 → Shoulder i (i - 384) c)) :
    EdgeRows :=
  edgeRows_of_lengthRows h

example : EdgeRows ↔ ∀ n ∈ lengths, LengthRows n := edgeRows_iff_lengthRows

example {n : ℕ} : n ∈ lengths ↔ 288 ≤ n ∧ n ≤ 1536 := mem_lengths

open CombinedDecoder EdgeCover in
example (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    {n i : ℕ} (hi : i ∈ centers n) {records : List (ℕ × ℕ)}
    (h : checkCover n (packedCostOK tb i (n - i)) records = true) : CenterRows n i :=
  centerRows_of_cover tb ht hi h

open CombinedDecoder EdgeCover in
example (tb : Tables) (records : ℕ → ℕ → List (ℕ × ℕ)) (n : ℕ) :
    lengthCoversOK tb records n =
      (centers n).all fun i => checkCover n (packedCostOK tb i (n - i)) (records n i) := rfl

open CombinedDecoder in
example (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    (records : ℕ → ℕ → List (ℕ × ℕ)) (h : ∀ n ∈ lengths, lengthCoversOK tb records n = true) :
    EdgeRows :=
  edgeRows_of_lengthCoversOK tb ht records h

/- The Boolean check is vacuous off the stride below `768` and fails without records. -/

open CombinedDecoder in
example : lengthCoversOK tableSpec (fun _ _ => []) 654 = true := by decide +kernel

open CombinedDecoder in
example : lengthCoversOK tableSpec (fun _ _ => []) 769 = false := by decide +kernel

/- The five lengths. -/

example : centers 288 = List.range' 0 145 := by decide +kernel
example : centers 654 = [] := by decide +kernel
example : centers 768 = List.range' 0 385 := by decide +kernel
example : cappedCenters 768 = [0] ∧ 0 ∈ gridCenters 768 := by decide +kernel
example : centers 769 = [1] := by decide +kernel
example : centers 1536 = [768] := by decide +kernel
example : centers 287 = [] ∧ centers 1537 = [] ∧ centers 1544 = [] := by decide +kernel

example : LengthRows 654 := fun i hi => by
  rw [show centers 654 = [] by decide +kernel] at hi
  simp at hi

/-- The capped singleton: its row at an edge shift carries the right shoulder. -/
example (h : LengthRows 769) {s : ℕ} (hs : s ≤ 327) :
    ∃ c : Nodes 769 → ℝ, RowOK 769 1 s c ∧ Shoulder 1 385 c := by
  obtain ⟨c, hc, h1, -⟩ := h 1 (by decide +kernel) s (by omega) (Or.inl hs)
  exact ⟨c, hc, h1 rfl⟩

/-- The last center `a = b = 768`: both shoulder implications fire. -/
example (h : LengthRows 1536) {s : ℕ} (hs : s ≤ 1536) (he : s ≤ 327 ∨ 1536 < s + 327) :
    ∃ c : Nodes 1536 → ℝ, RowOK 1536 768 s c ∧ Shoulder 768 1152 c ∧ Shoulder 768 384 c := by
  obtain ⟨c, hc, h1, h2⟩ := h 768 (by decide +kernel) s hs he
  exact ⟨c, hc, h1 rfl, h2 rfl⟩

/- The counts. -/

example : (lengths.map fun n => (gridCenters n).length).sum = 34501 := grid_count
example : (lengths.map fun n => (cappedCenters n).length).sum = 769 := capped_count
example : (lengths.map fun n => ((cappedCenters n).filter (· ∈ gridCenters n)).length).sum =
    97 := overlap_count
example : (lengths.map fun n => (centers n).length).sum = 35173 := centers_count
example : ((Finset.range 769 ×ˢ Finset.range 769).filter fun p => ArmPair p.1 p.2).card =
    35173 := card_armPairs

/--
info: 'ErdosSwarm.Erdos530Gap93.EdgeCenters.edgeRows_of_lengthRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms edgeRows_of_lengthRows

/--
info: 'ErdosSwarm.Erdos530Gap93.EdgeCenters.edgeRows_iff_lengthRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms edgeRows_iff_lengthRows

/--
info: 'ErdosSwarm.Erdos530Gap93.EdgeCenters.card_armPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms card_armPairs

/--
info: 'ErdosSwarm.Erdos530Gap93.EdgeCenters.edgeRows_of_lengthCoversOK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms edgeRows_of_lengthCoversOK
