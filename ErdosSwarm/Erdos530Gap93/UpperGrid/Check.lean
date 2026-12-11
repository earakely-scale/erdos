import ErdosSwarm.Erdos530Gap93.BoundaryReplay

/-!
# A common partition for the long progression lengths of Erdős #530

Ten intervals of edge-shift indices serve every admissible center at all 65 lengths.
Each center uses its own decoded charges and its prescribed arm cuts. `certify_upper_length`
checks the centers of a given length in bounded groups and assembles their row witnesses.
-/

namespace ErdosSwarm.Erdos530Gap93.UpperGrid

open EdgeCenters

/-- Inclusive right endpoints in the ordered list of 655 physical edge shifts. -/
def ends : List ℕ := eval% ((include_str "../../../experiments/erdos530/plan-93/upper-grid-ends.txt").trimAscii.toString.splitOn " ").filterMap String.toNat?

def passes (n i : ℕ) : Bool :=
  BoundaryReplay.checkEnds ReplayTables.decoder (ReplayTables.row n i) i (n - i) ends

/-- Every center in the half-open interval passes the cost and coverage checks. -/
def Covered (n first stop : ℕ) : Prop := ∀ i, first ≤ i → i < stop → passes n i = true

theorem covered_of_fin {n first stop : ℕ}
    (h : ∀ k : Fin (stop - first), passes n (first + k.val) = true) : Covered n first stop := by
  intro i hlo hhi
  have hi : first + (i - first) = i := by omega
  simpa only [hi] using h ⟨i - first, by omega⟩

theorem join {n first mid stop : ℕ} (hl : Covered n first mid) (hr : Covered n mid stop) :
    Covered n first stop := by
  intro i hlo hhi
  rcases lt_or_ge i mid with hm | hm
  · exact hl i hlo hm
  · exact hr i hm hhi

theorem lengthRows_of_covered {n : ℕ} (hn₀ : 288 ≤ n) (hn₁ : n ≤ 1536)
    (h : Covered n (n - 768) (n / 2 + 1)) : LengthRows n := by
  intro i hi
  obtain ⟨hin, hab, hb, _⟩ := mem_centers.mp hi
  have checked := h i (by omega) (by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hin
  unfold passes at checked
  rw [Nat.add_sub_cancel_left] at checked
  intro s hs hedge
  obtain ⟨c, hc, hr, hl⟩ := BoundaryReplay.rows_of_checkEnds
    (congrArg CombinedDecoder.Tables.finalTents ReplayTables.decoder_eq)
    (ReplayTables.row_eq (i + b) i) hn₀ hn₁ checked s hs hedge
  exact ⟨c, hc, fun he => hr (by omega), hl⟩

/-- Length rows for consecutive quotients of the progression by eight. -/
def Band (first stop : ℕ) : Prop := ∀ k, first ≤ k → k < stop → LengthRows (8 * k)

theorem joinBands {first mid stop : ℕ} (hl : Band first mid) (hr : Band mid stop) :
    Band first stop := by
  intro k hlo hhi
  rcases lt_or_ge k mid with hm | hm
  · exact hl k hlo hm
  · exact hr k hm hhi

/-- Each center gets its own kernel comparison. Grouping their proofs bounds the size
of the length theorem, which joins the adjacent groups and applies `lengthRows_of_covered`. -/
macro "certify_upper_length " result:ident n:num : command => do
  let length := n.getNat
  let first := length - 768
  let stop := length / 2 + 1
  unless 1024 ≤ length && length ≤ 1536 && length % 8 == 0 do
    Lean.Macro.throwError "expected a multiple of eight between 1024 and 1536"
  let mut commands := #[]
  let mut proofs : Array (Lean.TSyntax `term) := #[]
  for k in [0:(stop - first + 15) / 16] do
    let lo := first + 16 * k
    let a := Lean.quote lo
    let b := Lean.quote (min (lo + 16) stop)
    let name := Lean.mkIdent (result.getId.appendAfter s!"_from_{lo}")
    commands := commands.push (← `(command| private theorem $name : Covered $n $a $b := by
      apply covered_of_fin
      intro k
      fin_cases k <;> decide +kernel))
    proofs := proofs.push (← `(term| $name:ident))
  let mut proof := proofs.back!
  for left in proofs.pop.reverse do
    proof ← `(term| join $left $proof)
  commands := commands.push (← `(command| theorem $result : EdgeCenters.LengthRows $n :=
    lengthRows_of_covered (by decide) (by decide) $proof))
  return ⟨Lean.mkNullNode (commands.map (·.raw))⟩

/-- Check the multiples of eight from `first` through `last`, inclusive. -/
macro "certify_upper_band " result:ident first:num last:num : command => do
  let a := first.getNat
  let b := last.getNat
  unless 1024 ≤ a && a ≤ b && b ≤ 1536 && a % 8 == 0 && b % 8 == 0 do
    Lean.Macro.throwError "expected an interval of upper-grid lengths"
  let mut commands := #[]
  let mut proofs : Array (Lean.TSyntax `term) := #[]
  for k in [a / 8:b / 8 + 1] do
    let n := Lean.quote (8 * k)
    let name := Lean.mkIdent (result.getId.appendAfter s!"_rows_{8 * k}")
    commands := commands.push (← `(command| certify_upper_length $name $n))
    proofs := proofs.push (← `(term| $name:ident))
  let start := Lean.quote (a / 8)
  let stop := Lean.quote (b / 8 + 1)
  commands := commands.push (← `(command| theorem $result : Band $start $stop := by
    intro k hlo hhi
    interval_cases k
    exacts [$proofs,*]))
  return ⟨Lean.mkNullNode (commands.map (·.raw))⟩

end ErdosSwarm.Erdos530Gap93.UpperGrid
