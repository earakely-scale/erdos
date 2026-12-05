import ErdosSwarm.Erdos530Gap75.Alloc32Table
import ErdosSwarm.Erdos530Gap75.Data

/-!
# The published R = 32 allocation for the 74/75 grid

`alloc32Num` computes the integer numerator of formula (5)'s height in
`experiments/erdos530/upper-smaller-k3/NOTES.md`, §2. The allocation is zero outside
the table domain `0 ≤ i ≤ l ≤ 512`.
-/

namespace ErdosSwarm.Erdos530Gap75

/-- The six magnitude bands begin at 0, 12, 24, 40, 56 and 80. The first row
in each band is for nonpositive displacements, including zero. -/
def alloc32Band (d : ℤ) : ℕ :=
  let n := d.natAbs
  let b := if n < 12 then 0 else if n < 24 then 1 else if n < 40 then 2
    else if n < 56 then 3 else if n < 80 then 4 else 5
  2 * b + if 0 < d then 1 else 0

theorem alloc32Band_of_large {d : ℤ} (h : 80 ≤ d.natAbs) :
    alloc32Band d = 10 + if 0 < d then 1 else 0 := by
  dsimp only [alloc32Band]
  split_ifs <;> omega

/-- The allocation entry for an overlap, in the order used by the grid certificate. -/
def alloc32Row? (l : ℕ) : Option Alloc32Row :=
  alloc32Rows.find? fun row => decide (row.lo ≤ l ∧ l ≤ row.hi)

/-- Every grid overlap has a table entry. -/
theorem alloc32Row?_isSome {l : ℕ} (hl : l ≤ 512) : (alloc32Row? l).isSome := by
  have h : ∀ l < 513, (alloc32Row? l).isSome = true := by decide +kernel
  exact h l (Nat.lt_succ_of_le hl)

/-- A certificate block using this row can select it by the two endpoint inequalities. -/
theorem alloc32Row?_of_mem {l : ℕ} {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) : alloc32Row? l = some row := by
  have ordered : alloc32Rows.Pairwise (fun a b => a.hi < b.lo) := by decide +kernel
  unfold alloc32Row?
  generalize alloc32Rows = rows at hr ordered ⊢
  induction rows with
  | nil => simp at hr
  | cons a rest ih =>
    obtain ⟨prior, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp hr with rfl | hrest
    · simp [hlo, hhi]
    · have := prior row hrest
      have h : ¬ l ≤ a.hi := by omega
      simpa [List.find?_cons, h] using ih hrest later

private def alloc32BandHeight (l : ℕ) (i : ℤ) (band : ℕ) : Fin 16385 :=
  if 0 ≤ i ∧ i ≤ (l : ℤ) then
    match alloc32Row? l with
    | some row => row.height band i.toNat (l - i.toNat)
    | none => 0
  else 0

/-- Integer numerator of `P_l(i,d)`, in units of `1/16384`. -/
def alloc32Num (l : ℕ) (i d : ℤ) : ℕ :=
  (alloc32BandHeight l i (alloc32Band d)).val

theorem alloc32Num_le (l : ℕ) (i d : ℤ) : alloc32Num l i d ≤ 16384 :=
  Nat.le_of_lt_succ (alloc32BandHeight l i (alloc32Band d)).isLt

theorem alloc32Num_of_row {l : ℕ} {i d : ℤ} {row : Alloc32Row}
    (h : alloc32Row? l = some row) (h₀ : 0 ≤ i) (h₁ : i ≤ (l : ℤ)) :
    alloc32Num l i d = (row.height (alloc32Band d) i.toNat (l - i.toNat)).val := by
  simp [alloc32Num, alloc32BandHeight, h, h₀, h₁]

theorem alloc32Num_congr_band (l : ℕ) (i : ℤ) {d d' : ℤ}
    (h : alloc32Band d = alloc32Band d') : alloc32Num l i d = alloc32Num l i d' := by
  simp only [alloc32Num, h]

/-- The allocation used by the published coupled-shift grid certificate. -/
noncomputable def alloc32 : Allocation where
  height l i d := (alloc32Num l i d : ℝ) / 16384
  mem l i d := by
    constructor
    · positivity
    · apply (div_le_one (by norm_num : (0 : ℝ) < 16384)).2
      exact_mod_cast alloc32Num_le l i d

@[simp] theorem alloc32_height (l : ℕ) (i d : ℤ) :
    alloc32.height l i d = (alloc32Num l i d : ℝ) / 16384 := rfl

end ErdosSwarm.Erdos530Gap75
