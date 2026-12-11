import ErdosSwarm.Erdos530Gap93.EdgeCover

/-!
# The edge-row centers of the 93/100 row of Erdős #530, and `EdgeRows` per length

`experiments/erdos530/upper-slope2/certificate.py` checks, for each length `288 ≤ n ≤ 1536`,
first the capped center `i = n − 768` when `n ≥ 768`, and then, when `8 ∣ n`, the remaining
progression centers `n − 768 ≤ i ≤ n/2` (natural subtraction). `centers n` is that list, in
that order, with the shared boundary center `n − 768` of a multiple of eight `n ≥ 768` listed
once (`nodup_centers`).

* `mem_centers`: `i ∈ centers n` iff `i ≤ n` and the arms `a = i`, `b = n − i` satisfy the
  hypotheses `ArmPair` of `EdgeRows` (`a ≤ b ≤ 768`, `288 ≤ a + b`, `8 ∣ a + b ∨ b = 768`).
* `edgeRows_iff_lengthRows`: `EdgeRows` holds iff every length `n ∈ lengths` has
  `LengthRows n`, the rows at every edge shift `s ≤ 327 ∨ n < s + 327` of every center in
  `centers n`, with `EdgeRows`'s exact shoulder conclusions (`CenterRows`).
* Counts, by kernel computation: `34501` progression centers, `769` capped centers, `97` of
  them shared, `35173` centers in all (`card_armPairs`: the arm pairs `a, b ≤ 768` of
  `EdgeRows`).
* `edgeRows_of_lengthCoversOK`: with the shift intervals of `EdgeCover`, one Boolean check per
  length, `lengthCoversOK tb records n` (a passing packed cover at every center of
  `centers n`), discharges `EdgeRows`.
-/

namespace ErdosSwarm.Erdos530Gap93.EdgeCenters

open ErdosSwarm.Erdos530Gap93

/-- The arm hypotheses of `EdgeRows` for the left arm `a` and the right arm `b`. -/
def ArmPair (a b : ℕ) : Prop := a ≤ b ∧ b ≤ 768 ∧ 288 ≤ a + b ∧ (8 ∣ a + b ∨ b = 768)

instance (a b : ℕ) : Decidable (ArmPair a b) := by unfold ArmPair; infer_instance

/-- The lengths `288 ≤ n ≤ 1536`. -/
def lengths : List ℕ := List.range' 288 1249

/-- The capped center `i = n − 768` (right arm `768`) of a length `768 ≤ n ≤ 1536`. -/
def cappedCenters (n : ℕ) : List ℕ := if 768 ≤ n ∧ n ≤ 1536 then [n - 768] else []

/-- The progression centers `n − 768 ≤ i ≤ n/2` of a multiple of eight `n ≥ 288`. -/
def gridCenters (n : ℕ) : List ℕ :=
  if 288 ≤ n ∧ 8 ∣ n then List.range' (n - 768) (n / 2 + 1 - (n - 768)) else []

/-- `certificate.py`'s centers of length `n`, in its order: the capped center, then the
progression centers other than it. -/
def centers (n : ℕ) : List ℕ := cappedCenters n ++ (gridCenters n).filter (· ∉ cappedCenters n)

theorem mem_lengths {n : ℕ} : n ∈ lengths ↔ 288 ≤ n ∧ n ≤ 1536 := by
  simp only [lengths, List.mem_range'_1]; omega

theorem mem_cappedCenters {n i : ℕ} :
    i ∈ cappedCenters n ↔ 768 ≤ n ∧ n ≤ 1536 ∧ i = n - 768 := by
  unfold cappedCenters; split_ifs with h <;> simp <;> omega

theorem mem_gridCenters {n i : ℕ} :
    i ∈ gridCenters n ↔ 288 ≤ n ∧ 8 ∣ n ∧ n - 768 ≤ i ∧ 2 * i ≤ n := by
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

theorem centers_eq_nil {n : ℕ} (hn : ¬(288 ≤ n ∧ n ≤ 1536)) : centers n = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro i hi
  have := (mem_centers.1 hi).2
  simp only [ArmPair] at this
  omega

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

/-- Assembly: the per-length checks give `EdgeRows`. -/
theorem edgeRows_of_lengthRows (h : ∀ n ∈ lengths, LengthRows n) : EdgeRows := by
  intro a b hab hb hn h8 s hs hedge
  have harm : ArmPair a b := ⟨hab, hb, hn, h8⟩
  have hlen : a + b ∈ lengths := mem_lengths.2 ⟨hn, by omega⟩
  obtain ⟨c, hc, h1, h2⟩ := h (a + b) hlen a (mem_centers_add.2 harm) s hs hedge
  exact ⟨c, hc, fun hb' => h1 (by omega), h2⟩

theorem lengthRows_of_edgeRows (h : EdgeRows) (n : ℕ) : LengthRows n := by
  intro i hi s hs hedge
  obtain ⟨hin, hab, hb, hn, h8⟩ := mem_centers.1 hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left] at hab hb hn h8 ⊢
  exact h i b hab hb hn h8 s hs hedge

theorem edgeRows_iff_lengthRows : EdgeRows ↔ ∀ n ∈ lengths, LengthRows n :=
  ⟨fun h n _ => lengthRows_of_edgeRows h n, edgeRows_of_lengthRows⟩

/- ## Per-length packed covers -/

open CombinedDecoder EdgeCover

/-- A passing packed cover (`EdgeCover.checkCover` with `EdgeCover.packedCostOK`) at center
`i` of length `n` gives `CenterRows n i`. -/
theorem centerRows_of_cover (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    {n i : ℕ} (hi : i ∈ centers n) {records : List (ℕ × ℕ)}
    (h : checkCover n (packedCostOK tb i (n - i)) records = true) : CenterRows n i := by
  obtain ⟨hin, harm⟩ := mem_centers.1 hi
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  rw [Nat.add_sub_cancel_left] at harm h
  obtain ⟨_, hb, hn, _⟩ := harm
  intro s hs hedge
  obtain ⟨c, hc, h1, h2⟩ := rows_of_packed_cover tb ht hn (by omega) h s hs hedge
  exact ⟨c, hc, fun h' => h1 (by omega), h2⟩

/-- The Boolean check of one length: a passing packed cover at every center of `centers n`,
with the records `records n i` of center `i`. -/
def lengthCoversOK (tb : Tables) (records : ℕ → ℕ → List (ℕ × ℕ)) (n : ℕ) : Bool :=
  (centers n).all fun i => checkCover n (packedCostOK tb i (n - i)) (records n i)

theorem lengthRows_of_lengthCoversOK (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    {records : ℕ → ℕ → List (ℕ × ℕ)} {n : ℕ} (h : lengthCoversOK tb records n = true) :
    LengthRows n := fun i hi =>
  centerRows_of_cover tb ht hi (List.all_eq_true.1 h i hi)

/-- Assembly from the per-length Boolean checks. -/
theorem edgeRows_of_lengthCoversOK (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    (records : ℕ → ℕ → List (ℕ × ℕ)) (h : ∀ n ∈ lengths, lengthCoversOK tb records n = true) :
    EdgeRows :=
  edgeRows_of_lengthRows fun n hn => lengthRows_of_lengthCoversOK tb ht (h n hn)

/- ## Counts -/

/-- The `34501` progression centers (arm pairs with `8 ∣ a + b`). -/
theorem grid_count : (lengths.map fun n => (gridCenters n).length).sum = 34501 := by
  decide +kernel

/-- The `769` capped centers (`b = 768`). -/
theorem capped_count : (lengths.map fun n => (cappedCenters n).length).sum = 769 := by
  decide +kernel

/-- The `97` capped centers that are also progression centers. -/
theorem overlap_count :
    (lengths.map fun n => ((cappedCenters n).filter (· ∈ gridCenters n)).length).sum = 97 := by
  decide +kernel

/-- The `35173 = 34501 + 769 − 97` distinct centers. -/
theorem centers_count : (lengths.map fun n => (centers n).length).sum = 35173 := by
  decide +kernel

/-- The arm pairs `(a, b) = (i, n − i)`, length by length in `certificate.py`'s order. -/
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
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range' (s := 288) (n := 1249))
    intro n m hn hm hnm p hp hq
    simp only [List.mem_map] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, hij⟩ := hq
    simp only [Prod.mk.injEq] at hij
    have := (mem_centers.1 hi).1
    have := (mem_centers.1 hj).1
    omega

theorem length_armPairs : armPairs.length = 35173 := by
  rw [armPairs, List.length_flatMap]
  simpa using centers_count

/-- The arm pairs of `EdgeRows`: `35173` pairs `a ≤ b ≤ 768`. -/
theorem card_armPairs :
    ((Finset.range 769 ×ˢ Finset.range 769).filter fun p => ArmPair p.1 p.2).card = 35173 := by
  have : ((Finset.range 769 ×ˢ Finset.range 769).filter fun p => ArmPair p.1 p.2) =
      armPairs.toFinset := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, List.mem_toFinset,
      mem_armPairs]
    exact ⟨And.right, fun h => ⟨⟨by have := h.1; have := h.2.1; omega, by have := h.2.1; omega⟩, h⟩⟩
  rw [this, List.toFinset_card_of_nodup nodup_armPairs, length_armPairs]

end ErdosSwarm.Erdos530Gap93.EdgeCenters
