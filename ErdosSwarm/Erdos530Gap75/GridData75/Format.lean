import ErdosSwarm.Erdos530Gap75.GridCoverage
import ErdosSwarm.Erdos530Gap75.GridProfiles
import ErdosSwarm.Erdos530Gap75.Alloc32Table

/-! # Rows, witnesses and rectangles of the 74/75 grid certificate -/

namespace ErdosSwarm.Erdos530Gap75.GridData75

open GridCoverage75

/-- A level and the packed digits of the 65 mass bins, in increasing bin order. -/
structure Witness where
  level : ℕ
  bins : ℕ

/-- Inclusive bounds on the centre `i` and its distance `k` to the other overlap end. -/
structure Rectangle where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Rectangle.mask (r : Rectangle) : ℕ := rectBits r.a r.b r.c r.d

def Rectangle.Contains (r : Rectangle) (i k : ℕ) : Prop :=
  r.a ≤ i ∧ i ≤ r.b ∧ r.c ≤ k ∧ k ≤ r.d

/-- Rectangles from one allocation row using the same witness. -/
structure Batch where
  witness : Witness
  rects : List Rectangle

def Batch.mask (b : Batch) : ℕ := unionBits Rectangle.mask b.rects

/-- Input lists of one checker call. The witness index is local to the part. -/
def partWitnesses (part : List Batch) : List (ℕ × ℕ) :=
  part.map fun b => (b.witness.bins, b.witness.level)

def Rectangle.indexed (r : Rectangle) (w : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (r.a, r.b, r.c, r.d, w)

def partBlocks (part : List Batch) (start : ℕ := 0) : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  match part with
  | [] => []
  | b :: rest => b.rects.map (·.indexed start) ++ partBlocks rest (start + 1)

theorem mem_partBlocks {part : List Batch} {b : Batch} {r : Rectangle}
    (hb : b ∈ part) (hr : r ∈ b.rects) (start : ℕ := 0) :
    ∃ w, r.indexed w ∈ partBlocks part start := by
  induction part generalizing start with
  | nil => simp at hb
  | cons head tail ih =>
    rcases List.mem_cons.mp hb with rfl | h
    · exact ⟨start, List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩
    · obtain ⟨w, hw⟩ := ih h (start + 1)
      exact ⟨w, List.mem_append_right _ hw⟩

/-- A row is split into parts so that separate Lean files can check its rectangles. -/
structure Row where
  entry : Alloc32Row
  mem : entry ∈ alloc32Rows
  profiles : Profiles entry
  parts : List (List Batch)
  covered : covers entry.lo entry.hi (unionBits (unionBits Batch.mask) parts) = true

theorem Row.exists_rectangle (r : Row) {i k : ℕ} (hk : k ≤ 512)
    (hlo : r.entry.lo ≤ i + k) (hhi : i + k ≤ r.entry.hi) :
    ∃ part ∈ r.parts, ∃ batch ∈ part, ∃ rect ∈ batch.rects, rect.Contains i k := by
  have h := covers_cell r.covered hlo hhi
  obtain ⟨part, hp, hm⟩ := (unionBits_spec _ _ _).1 h
  obtain ⟨batch, hb, hm⟩ := (unionBits_spec _ _ _).1 hm
  obtain ⟨rect, hr, hm⟩ := (unionBits_spec _ _ _).1 hm
  exact ⟨part, hp, batch, hb, rect, hr, (rectBits_spec hk).1 hm⟩

end ErdosSwarm.Erdos530Gap75.GridData75
