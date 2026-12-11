import ErdosSwarm.Erdos530Gap93.SegmentPack

/-!
# Shift coverage of the edge certificates for Erdős #530

The interval endpoints in `experiments/erdos530/plan-93/sample_lookup.py` are indices
in the ordered list of edge shifts. At lengths above 654, an interval containing indices
327 and 328 splits into two physical segments. The same records supply the partition check
and the cost checks. Each capped arm prescribes its own cut, as in
`experiments/erdos530/upper-slope2/NOTES.md` §3. The accepted `SegmentPack` cost theorem
then supplies witnesses for the covered shifts.
-/

namespace ErdosSwarm.Erdos530Gap93.EdgeCover

/-- Number of shifts in the edge list for length `n`. -/
def shiftCount (n : ℕ) : ℕ := min n 654 + 1

/-- Physical shift at edge-list index `k`. -/
def shiftAt (n k : ℕ) : ℕ :=
  if k ≤ 327 then k else n - 654 + k

/-- Physical shifts occur in strictly increasing order across the gap as well. -/
theorem shiftAt_strictMono (n : ℕ) : StrictMono (shiftAt n) := by
  intro k l h
  unfold shiftAt
  split_ifs <;> omega

/-- Inclusive physical segments of an inclusive interval of edge-list indices. -/
def segments (n lo hi : ℕ) : List (ℕ × ℕ) :=
  if n ≤ 654 then [(lo, hi)] else
    (if lo ≤ 327 then [(lo, min hi 327)] else []) ++
    (if 327 < hi then [(n - 654 + max lo 328, n - 654 + hi)] else [])

/-- The indices in range enumerate precisely the physical shifts in `EdgeRows`. -/
theorem exists_index_iff (n s : ℕ) :
    (∃ k < shiftCount n, shiftAt n k = s) ↔ s ≤ n ∧ (s ≤ 327 ∨ n < s + 327) := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    unfold shiftCount at hk
    unfold shiftAt
    split_ifs <;> omega
  · rintro ⟨hs, hedge⟩
    by_cases h : s ≤ 327
    · exact ⟨s, by unfold shiftCount; omega, by simp [shiftAt, h]⟩
    · refine ⟨s - (n - 654), by unfold shiftCount; omega, ?_⟩
      unfold shiftAt
      split_ifs <;> omega

/-- The physical segments represent exactly the indices of the record, including when
the record crosses the gap. -/
theorem mem_segments_iff (n lo hi s : ℕ) :
    (∃ p ∈ segments n lo hi, p.1 ≤ s ∧ s ≤ p.2) ↔
      ∃ k, lo ≤ k ∧ k ≤ hi ∧ shiftAt n k = s := by
  by_cases hn : n ≤ 654
  · have he (k : ℕ) : shiftAt n k = k := by simp [shiftAt, Nat.sub_eq_zero_of_le hn]
    simp [segments, hn, he]
  · have hsegs : (∃ p ∈ segments n lo hi, p.1 ≤ s ∧ s ≤ p.2) ↔
        (lo ≤ s ∧ s ≤ min hi 327) ∨
        (n - 654 + max lo 328 ≤ s ∧ s ≤ n - 654 + hi) := by
      by_cases hl : lo ≤ 327 <;> by_cases hh : 327 < hi <;>
        simp [segments, hn, hl, hh] <;> omega
    rw [hsegs]
    constructor
    · rintro (h | h)
      · exact ⟨s, h.1, by omega, by rw [shiftAt, if_pos (by omega)]⟩
      · refine ⟨s - (n - 654), by omega, by omega, ?_⟩
        rw [shiftAt, if_neg (by omega)]
        omega
    · rintro ⟨k, hlow, hhigh, rfl⟩
      unfold shiftAt
      split_ifs <;> omega

/-- Segments of a nonempty in-range index interval have ordered endpoints in the host. -/
theorem segments_valid {n lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < shiftCount n)
    {p : ℕ × ℕ} (hp : p ∈ segments n lo hi) : p.1 ≤ p.2 ∧ p.2 ≤ n := by
  unfold shiftCount at hhi
  obtain ⟨x, y⟩ := p
  change x ≤ y ∧ y ≤ n
  by_cases hn : n ≤ 654
  · simp [segments, hn] at hp
    omega
  · by_cases hl : lo ≤ 327 <;> by_cases hh : 327 < hi <;>
      simp [segments, hn, hl, hh] at hp <;> omega

/-- Scan consecutive inclusive records from `next` up to the exclusive endpoint `stop`. -/
private def scan (check : ℕ × ℕ → Bool) (stop : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], next => next == stop
  | p :: rest, next =>
    decide (p.1 = next ∧ p.1 ≤ p.2 ∧ p.2 < stop) &&
      (check p && scan check stop rest (p.2 + 1))

/-- A complete partition of the edge indices whose records all pass `check`. -/
def checkCover (n : ℕ) (check : ℕ × ℕ → Bool) (records : List (ℕ × ℕ)) : Bool :=
  scan check (shiftCount n) records 0

/-- Cost proofs for individual records can be combined with a partition check on the same list. -/
theorem checkCover_iff (n : ℕ) (check : ℕ × ℕ → Bool) (records : List (ℕ × ℕ)) :
    checkCover n check records = true ↔ checkCover n (fun _ => true) records = true ∧
      ∀ p ∈ records, check p = true := by
  suffices h : ∀ next, scan check (shiftCount n) records next = true ↔
      scan (fun _ => true) (shiftCount n) records next = true ∧
        ∀ p ∈ records, check p = true from h 0
  induction records with
  | nil => simp [scan]
  | cons p rest ih =>
    intro next
    simp [scan, ih, and_assoc, and_left_comm]

private theorem interval_of_scan {check : ℕ × ℕ → Bool} {stop k : ℕ}
    {records : List (ℕ × ℕ)} {next : ℕ} (h : scan check stop records next = true)
    (hk₀ : next ≤ k) (hk₁ : k < stop) :
    ∃ p ∈ records, check p = true ∧ p.1 ≤ k ∧ k ≤ p.2 ∧ p.2 < stop := by
  induction records generalizing next with
  | nil =>
    simp [scan] at h
    omega
  | cons p rest ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hnext, _, hstop⟩, hp, hrest⟩ := h
    by_cases hk : k ≤ p.2
    · exact ⟨p, List.mem_cons_self, hp, hnext ▸ hk₀, hk, hstop⟩
    · obtain ⟨q, hq, hq'⟩ := ih hrest (by omega)
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- Every physical edge shift belongs to a valid segment of a passing record in this list. -/
theorem checked_interval_of_edge {n s : ℕ} {check : ℕ × ℕ → Bool} {records : List (ℕ × ℕ)}
    (h : checkCover n check records = true) (hs : s ≤ n) (hedge : s ≤ 327 ∨ n < s + 327) :
    ∃ p ∈ records, check p = true ∧ p.1 ≤ p.2 ∧ p.2 < shiftCount n ∧
      ∃ seg ∈ segments n p.1 p.2, seg.1 ≤ s ∧ s ≤ seg.2 := by
  obtain ⟨k, hk, hks⟩ := (exists_index_iff n s).2 ⟨hs, hedge⟩
  obtain ⟨p, hp, hpass, hlo, hhi, hstop⟩ := interval_of_scan h (Nat.zero_le k) hk
  exact ⟨p, hp, hpass, hlo.trans hhi, hstop, (mem_segments_iff ..).2 ⟨k, hlo, hhi, hks⟩⟩

/-- Cuts halfway along each capped arm, in the order used by the decoder. -/
def armCuts (a b : ℕ) : List ℕ :=
  (if b = 768 then [a + 384] else []) ++ (if a = 768 then [a - 384] else [])

/-- Each listed cut supports a radius-192 window and is at distance 384 from the center. -/
theorem armCuts_valid {a b q : ℕ} (hq : q ∈ armCuts a b) :
    192 ≤ q ∧ q + 192 ≤ a + b ∧ Nat.dist q a = 384 := by
  by_cases hr : b = 768 <;> by_cases hl : a = 768 <;>
    simp [armCuts, hr, hl] at hq <;> unfold Nat.dist <;> omega

/-- A partition at a fixed arm pair supplies all the edge rows and both prescribed shoulders
when each passing record supplies its decoded witness on its physical segments. -/
theorem rows_of_checkCover {a b : ℕ}
    {check : ℕ × ℕ → Bool} {records : List (ℕ × ℕ)}
    (h : checkCover (a + b) check records = true)
    (sound : ∀ p ∈ records, check p = true →
      (∀ seg ∈ segments (a + b) p.1 p.2, seg.1 ≤ seg.2 ∧ seg.2 ≤ a + b) →
      ∀ s, (∃ seg ∈ segments (a + b) p.1 p.2, seg.1 ≤ s ∧ s ≤ seg.2) →
        ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
          ∀ q ∈ armCuts a b, 384 ≤ Nat.dist q a → Shoulder a q c)
    (s : ℕ) (hs : s ≤ a + b) (hedge : s ≤ 327 ∨ a + b < s + 327) :
    ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
      (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) := by
  obtain ⟨p, hp, hpass, hlo, hhi, hseg⟩ := checked_interval_of_edge h hs hedge
  obtain ⟨c, hrow, hcuts⟩ := sound p hp hpass (fun _ => segments_valid hlo hhi) s hseg
  have shoulder (q : ℕ) (hq : q ∈ armCuts a b) : Shoulder a q c :=
    hcuts q hq (armCuts_valid hq).2.2.ge
  exact ⟨c, hrow, fun hr => shoulder _ (by simp [armCuts, hr]),
    fun hl => shoulder _ (by simp [armCuts, hl])⟩

open CombinedDecoder

/-- The accepted packed reference cost on the physical segments and cuts of one record. -/
def packedCostOK (tb : Tables) (a b : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (cost tb (a + b) a (SegmentPack.packedRow (a + b) a (segments (a + b) p.1 p.2))
    (armCuts a b) ≤ limit (a + b))

/-- A passing packed cover at one center supplies all its real witnesses. -/
theorem rows_of_packed_cover (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    {a b : ℕ} (hn₀ : 288 ≤ a + b) (hn₁ : a + b ≤ 1536) {records : List (ℕ × ℕ)}
    (h : checkCover (a + b) (packedCostOK tb a b) records = true) :
    ∀ s ≤ a + b, (s ≤ 327 ∨ a + b < s + 327) →
      ∃ c : Nodes (a + b) → ℝ, RowOK (a + b) a s c ∧
        (b = 768 → Shoulder a (a + 384) c) ∧ (a = 768 → Shoulder a (a - 384) c) := by
  apply rows_of_checkCover h
  intro p _ hpass _ s hs
  obtain ⟨⟨lo, hi⟩, hmem, hlo, hhi⟩ := hs
  have hcuts (q : ℕ) (hq : q ∈ armCuts a b) : 192 ≤ q ∧ q + 192 ≤ a + b := by
    obtain ⟨h₁, h₂, _⟩ := armCuts_valid hq
    exact ⟨h₁, h₂⟩
  exact ⟨_, SegmentPack.rowOK_and_shoulders_of_cost_packedRow hmem hlo hhi tb (armCuts a b)
    ht hn₀ hn₁ hcuts (of_decide_eq_true hpass)⟩

/-- A passing packed cover at every required arm pair discharges `EdgeRows`. -/
theorem edgeRows_of_packed_covers (tb : Tables) (ht : tb.finalTents = tableSpec.finalTents)
    (records : ℕ → ℕ → List (ℕ × ℕ))
    (h : ∀ a b : ℕ, a ≤ b → b ≤ 768 → 288 ≤ a + b → (8 ∣ a + b ∨ b = 768) →
      checkCover (a + b) (packedCostOK tb a b) (records a b) = true) : EdgeRows := by
  intro a b hab hb hn hgrid
  exact rows_of_packed_cover tb ht hn (by omega) (h a b hab hb hn hgrid)

end ErdosSwarm.Erdos530Gap93.EdgeCover
