import ErdosSwarm.Erdos530Gap93.FastLookup
import Mathlib.Tactic.Eval
import Mathlib.Tactic.FinCases

/-!
# Shared tables for the Erdős #530 edge-row replay

The decoder reuses one height row, 136 center rows and 327 rows for each endpoint,
giving 791 packed words. Elaboration produces the literals from the definitions.
The kernel checks the center payments against the interpolation formula. Each
endpoint digit can then be checked by reading the corresponding center payment.
The decoder's trial tent, combined kernel and five final tents are checked separately.
-/

namespace ErdosSwarm.Erdos530Gap93.ReplayTables

open ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.CombinedDecoder (Tables tableSpec cost tentTable windows combinedWeight)
open ErdosSwarm.Erdos530Gap93.LookupAssembly (assemble segmentTables)
open ErdosSwarm.Erdos530Gap94.GridCheck (ones)
open ErdosSwarm.Erdos530Gap94.GridSound (lane pack96 pack96_eq lane_pack)
open ErdosSwarm.Erdos530Gap428.Packed (ev_congr)

-- Two short list lookups select an eight-word block and then a word within it.
private def tabulate (count : ℕ) (f : ℕ → ℕ) : List (List ℕ) :=
  (List.range ((count + 7) / 8)).map fun b =>
    (List.range (min 8 (count - 8 * b))).map fun k => f (8 * b + k)

private def readWord (table : List (List ℕ)) (i : ℕ) : ℕ :=
  (table.getD (i / 8) []).getD (i % 8) 0

private def centers : List (List ℕ) := eval% tabulate 136 FastLookup.centerRow
private def lefts : List (List ℕ) := eval% tabulate 327 FastLookup.leftRow
private def rights : List (List ℕ) := eval% tabulate 327 FastLookup.rightRow

/-- The heights at the 383 source offsets. -/
def heightWord : ℕ := eval% FastLookup.heightRow

/-- Payments at a common center depth, indexed from 0 through 135. -/
def centerWord : ℕ → ℕ := readWord centers

/-- Payments determined by the left endpoint, indexed from 0 through 326. -/
def leftWord : ℕ → ℕ := readWord lefts

/-- Payments determined by the right endpoint, indexed from 0 through 326. -/
def rightWord : ℕ → ℕ := readWord rights

/-- The fixed inputs to the ten trial iterations, two combined iterations and final cost. -/
def decoder : Tables where
  trial := eval% tentTable 146 737
  combined := eval% pack96 (fun k => combinedWeight (Nat.dist k 191)) 383
  finalTents := eval% windows.map fun p => tentTable p.1 p.2

theorem heightWord_eq : heightWord = FastLookup.heightRow := by decide +kernel

theorem decoder_eq : decoder = tableSpec := by decide +kernel

-- Separate declarations keep the kernel reductions for each part of the table bounded.
private abbrev Blocks (P : ℕ → Prop) (start count : ℕ) : Prop :=
  ∀ b : Fin count, ∀ k : Fin 8, P (8 * (start + b.val) + k.val)

private theorem append_blocks {P : ℕ → Prop} {s a b : ℕ}
    (h₁ : Blocks P s a) (h₂ : Blocks P (s + a) b) : Blocks P s (a + b) := by
  intro j k
  by_cases hj : j.val < a
  · exact h₁ ⟨j.val, hj⟩ k
  · have hj' := j.isLt
    let j' : Fin b := ⟨j.val - a, by omega⟩
    have e : s + a + j'.val = s + j.val := by dsimp [j']; omega
    simpa only [e] using h₂ j' k

private theorem of_blocks {P : ℕ → Prop} {groups n : ℕ} (hlen : n ≤ 8 * groups)
    (h : Blocks (fun i => i < n → P i) 0 groups)
    {i : ℕ} (hi : i < n) : P i := by
  let b : Fin groups := ⟨i / 8, by omega⟩
  let k : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have e : 8 * b.val + k.val = i := Nat.div_add_mod i 8
  simpa only [Nat.zero_add, e] using h b k (by simpa only [Nat.zero_add, e] using hi)

private abbrev CenterSpec (d : ℕ) := d < 136 → centerWord d = FastLookup.centerRow d

private theorem centers₀ : Blocks CenterSpec 0 6 := by intro b; fin_cases b <;> decide +kernel
private theorem centers₁ : Blocks CenterSpec 6 6 := by intro b; fin_cases b <;> decide +kernel
private theorem centers₂ : Blocks CenterSpec 12 5 := by intro b; fin_cases b <;> decide +kernel

private theorem center_blocks : Blocks CenterSpec 0 17 :=
  append_blocks (s := 0) (a := 6) (b := 11) centers₀
    (append_blocks (s := 6) (a := 6) (b := 5) centers₁ centers₂)

theorem centerWord_eq {d : ℕ} (hd : d ≤ 135) : centerWord d = FastLookup.centerRow d :=
  of_blocks (P := fun t => centerWord t = FastLookup.centerRow t)
    (n := 136) (groups := 17) (by decide) center_blocks (by omega)

-- Read the appropriate center word at each lane of an endpoint word.
private def gather (depth : ℕ → ℕ) : ℕ :=
  pack96 (fun k => (centerWord (depth k) >>> (96 * k)) &&& (2^96 - 1)) 383

private theorem gather_eq (depth : ℕ → ℕ) (hd : ∀ k, depth k ≤ 135) :
    gather depth = FastLookup.payRow depth := by
  unfold gather FastLookup.payRow
  rw [pack96_eq, pack96_eq]
  apply ev_congr
  intro k hk
  rw [centerWord_eq (hd k), Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  change lane (FastLookup.centerRow (depth k)) k = _
  have hfit (j : ℕ) : payNum (Nat.dist j 191) (depth k) < 2^96 := by
    have h := (SegmentRow.payNum_le_height (Nat.dist j 191) (depth k)).trans
      (SegmentPack.height_le_zero _)
    rw [SegmentPack.height_zero] at h
    exact h.trans_lt (by decide)
  exact ((lane_pack (len := 383) fun j _ => hfit j).2 k).trans (if_pos hk)

private abbrev LeftSpec (a : ℕ) :=
  a < 327 → leftWord a = gather (fun j => min 135 (a + j - 191))

private abbrev RightSpec (t : ℕ) :=
  t < 327 → rightWord t = gather (fun j => min 135 (t + 191 - j))

private theorem lefts₀ : Blocks LeftSpec 0 14 := by intro b; fin_cases b <;> decide +kernel
private theorem lefts₁ : Blocks LeftSpec 14 14 := by intro b; fin_cases b <;> decide +kernel
private theorem lefts₂ : Blocks LeftSpec 28 13 := by intro b; fin_cases b <;> decide +kernel

private theorem rights₀ : Blocks RightSpec 0 14 := by intro b; fin_cases b <;> decide +kernel
private theorem rights₁ : Blocks RightSpec 14 14 := by intro b; fin_cases b <;> decide +kernel
private theorem rights₂ : Blocks RightSpec 28 13 := by intro b; fin_cases b <;> decide +kernel

private theorem endpoint_blocks {P : ℕ → Prop}
    (h₀ : Blocks P 0 14) (h₁ : Blocks P 14 14) (h₂ : Blocks P 28 13) : Blocks P 0 41 :=
  append_blocks (s := 0) (a := 14) (b := 27) h₀
    (append_blocks (s := 14) (a := 14) (b := 13) h₁ h₂)

theorem leftWord_eq {a : ℕ} (ha : a ≤ 326) : leftWord a = FastLookup.leftRow a :=
  (of_blocks (P := fun t => leftWord t = gather (fun j => min 135 (t + j - 191)))
    (n := 327) (groups := 41) (by decide) (endpoint_blocks lefts₀ lefts₁ lefts₂)
    (by omega : a < 327)).trans
      (gather_eq _ fun _ => min_le_left _ _)

theorem rightWord_eq {t : ℕ} (ht : t ≤ 326) : rightWord t = FastLookup.rightRow t :=
  (of_blocks (P := fun a => rightWord a = gather (fun j => min 135 (a + 191 - j)))
    (n := 327) (groups := 41) (by decide) (endpoint_blocks rights₀ rights₁ rights₂)
    (by omega : t < 327)).trans
      (gather_eq _ fun _ => min_le_left _ _)

/-- The row evaluated by the replay at an arbitrary list of physical shift segments. -/
def row (n i : ℕ) (segs : List (ℕ × ℕ)) : ℕ :=
  assemble (ones 383) heightWord (centerWord (min 135 (min i (n - i))))
    (segs.map (segmentTables n leftWord rightWord))

theorem row_eq (n i : ℕ) (segs : List (ℕ × ℕ)) :
    row n i segs = FastLookup.fastRow n i segs := by
  unfold row FastLookup.fastRow
  rw [heightWord_eq, centerWord_eq (min_le_left _ _)]
  apply congrArg
  apply List.map_congr_left
  intro s _
  simp only [segmentTables, leftWord_eq (min_le_right _ _), rightWord_eq (min_le_right _ _)]

theorem cost_eq (n i : ℕ) (segs : List (ℕ × ℕ)) (cuts : List ℕ) :
    cost decoder n i (row n i segs) cuts =
      cost tableSpec n i (FastLookup.fastRow n i segs) cuts := by
  rw [decoder_eq, row_eq]

end ErdosSwarm.Erdos530Gap93.ReplayTables
