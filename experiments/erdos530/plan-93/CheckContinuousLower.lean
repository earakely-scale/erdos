import ErdosSwarm

/-!
# Checks for the continuous lower bound G4′–G5′ of the 93/100 plan (Erdős #530)

`continuous_lower` is restated token for token from `Plan.lean` and closed by the library theorem
in `ContinuousLower.lean`. Its use in `finite_width` through G3′ `stretch_rows` is replayed from
`BaseRows`, which `Plan.lean` still derives from the open `edge_rows`. The examples restate the
four steps: the broad part `T` is positive semidefinite (G4a), the row inequality (6) and its
rescaled form at every center (G4b), the phase identity and the phase inequality (G4c), and the
phase mean of the rounded kernel with the bound on the incidence weight (G4d). Concrete checks:
the empty measure, and the rounded nodes of a translation at `n = 288`.
-/

open Finset ErdosSwarm ErdosSwarm.Erdos530Gap93
open ErdosSwarm.Erdos530Gap93.ContinuousLowerProof

theorem continuous_lower' (_hr : AllRows) : ContinuousLower := continuous_lower _hr

/-- The plan's use: G3′ turns the base rows into all rows. -/
example (hb : BaseRows) : ContinuousLower := continuous_lower (stretch_rows hb)

/-- G4a: `T = K − (287/1024) I` is positive semidefinite on the nodes. -/
example (n : ℕ) (x : Nodes n → ℝ) :
    0 ≤ ∑ j : Nodes n, ∑ k : Nodes n, x j * x k * broad (Nat.dist j.val k.val) :=
  broadForm_self_nonneg n x

/-- G4b, (6): masses `z ≥ 0` against any trial charges `c`. -/
example (n i s : ℕ) (c z : Nodes n → ℝ) (hz : ∀ j, 0 ≤ z j) :
    2 * ∑ j, z j - rowCost n i s c ≤
      (∑ j : Nodes n, ∑ k : Nodes n, z j * z k * K (Nat.dist j.val k.val)) +
        ∑ j, localRow n i s j * z j :=
  row_lower n i s c z hz

/-- G4b at every center `i ≤ n` (reflecting `j ↦ n − j` when `2i > n`), with `R = n/240`. -/
example (hr : AllRows) {n : ℕ} (hn : 288 ≤ n) (h8 : 8 ∣ n) {i s : ℕ} (hi : i ≤ n) (hs : s ≤ n)
    (X : Nodes n → ℝ) (hX : ∀ j, 0 ≤ X j) :
    2 * ∑ j, X j - n / 240 + beta ≤
      240 * (∑ j : Nodes n, ∑ k : Nodes n, X j * X k * K (Nat.dist j.val k.val)) +
        ∑ j, localRow n i s j * X j :=
  row_bound hr hn h8 hi hs X hX

/-- G4c: at a phase `v`, the incidence weight is the local row of the rounded outsider. -/
example {n : ℕ} {neg : Bool} {c v y z : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hy' : neg = true → ((⌊240 * y + v⌋ : ℤ) : ℝ) ≠ 240 * y + v)
    (hz' : neg = true → ((⌊240 * z + v⌋ : ℤ) : ℝ) ≠ 240 * z + v)
    (j : Nodes n) (hj : (j.val : ℤ) = node v z) :
    phaseWeight ((n : ℝ) / 240) neg c v y z =
      localRow n (node v y).toNat (phaseCenter n neg c v y) j :=
  phaseWeight_eq_localRow hv0 hv1 hy hgy hy' hz' j hj

/-- G4c: the row inequality at one phase, for the rounded masses. -/
example (hr : AllRows) {n : ℕ} (hn : 288 ≤ n) (h8 : 8 ∣ n) {neg : Bool}
    {c v y : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) (hy : y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hgy : Erdos530Gap103.isoR neg c y ∈ Set.Icc (0 : ℝ) ((n : ℝ) / 240))
    (hy' : neg = true → ((⌊240 * y + v⌋ : ℤ) : ℝ) ≠ 240 * y + v)
    {S : Finset ℕ} {z mass : ℕ → ℝ} (hz : ∀ j ∈ S, z j ∈ Set.Icc 0 ((n : ℝ) / 240))
    (hm : ∀ j ∈ S, 0 ≤ mass j)
    (hz' : ∀ j ∈ S, neg = true → ((⌊240 * z j + v⌋ : ℤ) : ℝ) ≠ 240 * z j + v) :
    2 * (∑ j ∈ S, mass j) - (n : ℝ) / 240 + beta ≤
      (∑ j ∈ S, ∑ k ∈ S, mass j * mass k * (240 * K (node v (z j) - node v (z k)).natAbs)) +
        ∑ j ∈ S, mass j * phaseWeight ((n : ℝ) / 240) neg c v y (z j) :=
  phase_lower hr hn h8 hv0 hv1 hy hgy hy' hz hm hz'

/-- G4d: the phase mean of `240 K` between two rounded points is `W`. -/
example (x x' : ℝ) : ∫ v in (0 : ℝ)..1, 240 * K (node v x - node v x').natAbs = W (x - x') :=
  (integral_kernel_floor x x').2

/-- G4d: the incidence weight is bounded uniformly in the phase, hence integrable. -/
example (R : ℝ) (neg : Bool) (c v y z : ℝ) : |phaseWeight R neg c v y z| ≤ 960 :=
  abs_phaseWeight_le R neg c v y z

/-- The empty measure: (5) reduces to `β ≤ R`. -/
example (hr : AllRows) : beta ≤ (288 : ℝ) / 240 := by
  have h := continuous_lower hr 288 le_rfl (by norm_num) 0 ⟨le_rfl, by norm_num⟩ false 0
    (by norm_num [Erdos530Gap103.isoR]) ∅ (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  simpa using h

/-- A translation at `n = 288`, phase `1/2`: the outsider `1/240` rounds to node `1`, and its
image under `z ↦ z + 1/240` rounds to node `2`, the image center. -/
example : node (1 / 2) (1 / 240) = 1 ∧ phaseCenter 288 false (1 / 240) (1 / 2) (1 / 240) = 2 := by
  constructor
  · rw [node, Int.floor_eq_iff]
    norm_num
  · have h : node (imagePhase false (1 / 240) (1 / 2)) (Erdos530Gap103.isoR false (1 / 240) (1 / 240))
        = 2 := by
      rw [node, imagePhase, Erdos530Gap103.isoR, Int.floor_eq_iff]
      have hf : Int.fract ((if false = true then -(1 / 2 : ℝ) else 1 / 2) - 240 * (1 / 240)) =
          1 / 2 := by
        have hfl : ⌊(1 / 2 : ℝ) - 240 * (1 / 240)⌋ = -1 := by
          rw [Int.floor_eq_iff]
          norm_num
        simp only [Bool.false_eq_true, if_false]
        rw [Int.fract, hfl]
        norm_num
      rw [hf]
      norm_num
    simp only [phaseCenter, Bool.false_eq_true, if_false, h]
    rfl

/--
info: 'continuous_lower'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lower'

/--
info: 'ErdosSwarm.Erdos530Gap93.continuous_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lower

/--
info: 'ErdosSwarm.Erdos530Gap93.ContinuousLowerProof.phase_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms phase_lower
