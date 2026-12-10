import ErdosSwarm

/-! Root-import checks for brief G1b: soundness of the packed grid checker of the 47/50 plan. -/

open ErdosSwarm.Erdos530Gap94 ErdosSwarm.Erdos530Gap94.GridCheck ErdosSwarm.Erdos530Gap94.GridSound

-- G1b: a passing block certifies `IntegerRow` at every centre and `Shoulder` at every cut.
example {sh : Shapes} (hsh : ShapesOK sh) {p : Profiles} {n lo hi steps cut1 cut2 : ℕ}
    (h : check sh p n lo hi steps cut1 cut2 = true) :
    ∃ c : Nodes n → ℕ, ∀ i, lo ≤ i → i ≤ hi → IntegerRow n i GridCheck.unit c ∧
      (cut1 ≠ 0 → Shoulder i cut1 (fun j => (c j : ℝ) / GridCheck.unit)) ∧
      (cut2 ≠ 0 → Shoulder i cut2 (fun j => (c j : ℝ) / GridCheck.unit)) :=
  rows_of_check hsh h

-- With G2 `row_of_integer`, one real charge vector satisfies `RowOK` at every centre of the block.
example {sh : Shapes} (hsh : ShapesOK sh) {p : Profiles} {n lo hi steps cut1 cut2 : ℕ}
    (h : check sh p n lo hi steps cut1 cut2 = true) :
    ∃ c : Nodes n → ℝ, ∀ i, lo ≤ i → i ≤ hi → RowOK n i c := by
  obtain ⟨c, hc⟩ := rows_of_check hsh h
  exact ⟨_, fun i hlo hhi =>
    row_of_integer (bounds_of_check h).1 (by norm_num [GridCheck.unit]) (hc i hlo hhi).1⟩

-- Shard by shard: every 36-bit record of a passing `replay` gives its block's rows.
example {sh : Shapes} (hsh : ShapesOK sh) {p : Profiles} {count codes k : ℕ}
    (h : replay sh p count codes = true) (hk : k < count) :
    let code := (codes >>> (36 * k)) &&& (2 ^ 36 - 1)
    let n := code &&& 4095
    let lo := (code >>> 12) &&& 2047
    let mode := code >>> 34
    ∃ c : Nodes n → ℕ, ∀ i, lo ≤ i → i ≤ lo + ((code >>> 23) &&& 31) →
      IntegerRow n i GridCheck.unit c ∧
      ((if mode == 0 then 0 else lo + (n - lo) / 2) ≠ 0 →
        Shoulder i (if mode == 0 then 0 else lo + (n - lo) / 2) (fun j => (c j : ℝ) / GridCheck.unit)) ∧
      ((if mode == 2 then lo / 2 else 0) ≠ 0 →
        Shoulder i (if mode == 2 then lo / 2 else 0) (fun j => (c j : ℝ) / GridCheck.unit)) :=
  rows_of_check hsh (check_of_replay h hk)

-- `ShapesOK` is satisfiable: the `pack96` tables meet it by `rfl`. G1c must show the shard's
-- literal tables are these (for instance with `decide +kernel`).
example : ShapesOK ⟨pack96 kTab 371, pack96 bTab 371, pack96 (fun t => bTab t ^ 2) 371,
    pack96 pTab 84, pack96 prTab 84, pack96 (fun t => pTab t ^ 2) 84,
    pack96 (fun t => prTab t ^ 2) 84⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'ErdosSwarm.Erdos530Gap94.GridSound.rows_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rows_of_check

/-- info: 'ErdosSwarm.Erdos530Gap94.GridSound.check_of_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_of_replay

/-- info: 'ErdosSwarm.Erdos530Gap94.GridSound.bounds_of_check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms bounds_of_check
