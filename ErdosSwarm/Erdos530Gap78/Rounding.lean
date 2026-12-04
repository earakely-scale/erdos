import ErdosSwarm.Erdos530Gap78.Data
import ErdosSwarm.Erdos530Gap103.Rounding

/-!
# Common rounding for the endpoint score in Erdős #530

In §2 of `experiments/erdos530/upper-smaller-k2/NOTES.md`, one shift rounds the
centre and every seed point to the mesh of step `1/24`. Each pair keeps its
kernel weight in expectation. On the support of the rounded kernel, a single
oriented endpoint bounds the transported profile for every seed point.
-/

namespace ErdosSwarm.Erdos530Gap78

open Finset MeasureTheory
open Erdos530Gap103 (isoR shiftMeasure shiftStep shiftStep_eq shiftStep_integrable
  integral_shiftStep_eq exists_shift_le_integral tent_cell)

noncomputable section

/-- The kernel at the grid difference `n` (mesh `1/24`). -/
def gridWeight (n : ℤ) : ℝ := kernel ((n : ℝ) / 24)

/-- `f_i`: the least value of `ψ` at the host nodes `i − 1, i, i + 1`. -/
def fLow (i : ℤ) : ℝ :=
  min (if 1 ≤ i then psi (((i - 1 : ℤ) : ℝ) / 24) else 1)
    (min (psi ((i : ℝ) / 24)) (if i + 1 ≤ 768 then psi (((i + 1 : ℤ) : ℝ) / 24) else 1))

/-- `e_r`: the left profile at `max(0, r − 2)/24`. -/
def eProf (r : ℤ) : ℝ := profile (((max 0 (r - 2) : ℤ) : ℝ) / 24)

/-- The node score of §2 at node `j` for the centre `i` and the peak `peak`: `none` is the
row with zero profile; `some (right, k)` is a profile at the rounded endpoint `k`, extending
rightward (`right`) or leftward. Exterior nodes (`r < 0`) get the full weight. -/
def nodeScore (i : ℤ) (peak : Option (Bool × ℤ)) (j : ℤ) : ℝ :=
  match peak with
  | none => gridWeight (j - i) * (1 + fLow i) / 2
  | some (right, k) =>
    let r := if right then j - k else k - j
    if r < 0 then gridWeight (j - i) else gridWeight (j - i) * (1 + fLow i - eProf r) / 2

/-- The peaks allowed by `g(t) ∈ [0, 32]`: `k ≤ i` rightward, `k ≥ i` leftward. -/
def Admissible (i : ℤ) : Option (Bool × ℤ) → Prop
  | none => True
  | some (right, k) => if right then k ≤ i else i ≤ k

/-! ## Interpolation and the centre weight -/

private theorem heights_antitone : Antitone (fun j => profileHeights.getD j 0) := by
  apply antitone_nat_of_succ_le
  intro j
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> norm_num [profileHeights]

private theorem profile_far {x : ℝ} (hx : 4 ≤ x) : profile x = 0 := by
  simp [profile, hx]

/-- Interpolating the list with default height zero also covers the last, constant piece. -/
private theorem profile_interp {x : ℝ} (hx : 0 ≤ x) :
    profile x = (profileHeights.getD ⌊2 * x⌋₊ 0 * (1 - (2 * x - ⌊2 * x⌋₊)) +
      profileHeights.getD (⌊2 * x⌋₊ + 1) 0 * (2 * x - ⌊2 * x⌋₊)) / 1000 := by
  by_cases h : 4 ≤ x
  · have zero_height (j : ℕ) (hj : 8 ≤ j) : profileHeights.getD j 0 = 0 := by
      rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> simp_all [profileHeights]
    have hj : 8 ≤ ⌊2 * x⌋₊ := Nat.le_floor (by push_cast; linarith)
    rw [profile_far h, zero_height _ hj, zero_height _ (by omega)]
    ring
  · simp [profile, not_lt.mpr hx, h]

/-- The piecewise linear profile is nonincreasing on the nonnegative half-line. -/
private theorem profile_anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : profile b ≤ profile a := by
  rw [profile_interp (ha.trans hab), profile_interp ha, div_le_div_iff_of_pos_right (by norm_num)]
  have ha₁ := Nat.lt_floor_add_one (2 * a)
  have hb₀ : (⌊2 * b⌋₊ : ℝ) ≤ 2 * b := Nat.floor_le (by linarith)
  have hij : ⌊2 * a⌋₊ ≤ ⌊2 * b⌋₊ := Nat.floor_le_floor (by linarith)
  generalize ⌊2 * a⌋₊ = i at *
  generalize ⌊2 * b⌋₊ = j at *
  have hi := heights_antitone (Nat.le_succ i)
  rcases hij.eq_or_lt with heq | hlt
  · subst j
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (by linarith : 0 ≤ 2 * b - 2 * a)]
  · have hj := heights_antitone (Nat.le_succ j)
    have hmid := heights_antitone (show i + 1 ≤ j from hlt)
    nlinarith only [hmid,
      mul_nonneg (sub_nonneg.mpr hi) (by linarith only [ha₁] : 0 ≤ 1 - (2 * a - i)),
      mul_nonneg (sub_nonneg.mpr hj) (by linarith only [hb₀] : 0 ≤ 2 * b - j)]

private theorem psi_left {x : ℝ} (hx : 0 ≤ x) (hfar : x ≤ 28) :
    psi x = profile x := by
  rw [psi, if_pos ⟨hx, by linarith⟩, profile_far (x := 32 - x) (by linarith), add_zero]

private theorem psi_right {x : ℝ} (hfar : 4 ≤ x) (hx : x ≤ 32) :
    psi x = profile (32 - x) := by
  rw [psi, if_pos ⟨by linarith, hx⟩, profile_far hfar, zero_add]

private theorem profile_le_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : profile x ≤ 1 := by
  have h := profile_anti (a := 0) le_rfl hx
  have h₀ : profile 0 = 1 := by norm_num [profile, profileHeights]
  rwa [h₀] at h

private theorem psi_le_one_in {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 32) : psi x ≤ 1 := by
  rcases le_or_gt x 16 with h | h
  · rw [psi_left hx.1 (by linarith)]
    exact profile_le_one_of_nonneg hx.1
  · rw [psi_right (by linarith) hx.2]
    exact profile_le_one_of_nonneg (sub_nonneg.mpr hx.2)

private def roundNode (x V : ℝ) : ℤ := ⌊24 * x + V⌋

private theorem roundNode_mem {x V : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 32)
    (hV : V ∈ Set.Ico (0 : ℝ) 1) : roundNode x V ∈ Icc (0 : ℤ) 768 := by
  refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr (by linarith only [hx.1, hV.1]), ?_⟩
  have h : ⌊24 * x + V⌋ < 769 := Int.floor_lt.mpr (by push_cast; linarith only [hx.2, hV.2])
  exact Int.le_of_lt_add_one h

/-- A neighbour of the rounded centre lies farther in from its nearest endpoint. -/
private theorem fLow_le {t V : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32)
    (hV : V ∈ Set.Ico (0 : ℝ) 1) : fLow (roundNode t V) ≤ psi t := by
  let i := roundNode t V
  have hi : (i : ℝ) ≤ 24 * t + V := Int.floor_le _
  have hi' : 24 * t + V < (i : ℝ) + 1 := Int.lt_floor_add_one _
  change fLow i ≤ psi t
  unfold fLow
  rcases le_or_gt t 16 with h | h
  · have hmem : i + 1 ≤ 768 := by
      exact_mod_cast (show (i : ℝ) + 1 ≤ 768 by linarith only [hi, h, hV.2])
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [if_pos hmem]
    push_cast
    have ht' : t ≤ ((i : ℝ) + 1) / 24 := by linarith only [hi', hV.1]
    rw [psi_left (ht.1.le.trans ht') (by linarith only [hi, h, hV.2]),
      psi_left ht.1.le (by linarith)]
    exact profile_anti ht.1.le ht'
  · have hmem : 1 ≤ i := by
      exact_mod_cast (show (1 : ℝ) ≤ i by linarith only [hi', h, hV.1])
    refine (min_le_left _ _).trans ?_
    rw [if_pos hmem]
    push_cast
    have ht' : ((i : ℝ) - 1) / 24 ≤ t := by linarith only [hi, hV.2]
    rw [psi_right (by linarith only [hi', h, hV.1]) (ht'.trans ht.2.le),
      psi_right (by linarith) ht.2.le]
    exact profile_anti (sub_nonneg.mpr ht.2.le) (by linarith only [ht'])

/-! ## Transport to the nearer endpoint -/

/-- Distance directed from the endpoint into the host, in real or grid coordinates. -/
private def inward {α : Type*} [Sub α] (right : Bool) (p x : α) : α :=
  if right then x - p else p - x

private def peakIndex (right : Bool) (p : ℝ) : ℤ := if right then ⌊24 * p⌋ else ⌈24 * p⌉

/-- Rounding the endpoint outwards preserves the sign on its inward side, and costs
less than two mesh steps in distance. -/
private theorem inward_round (right : Bool) (p y V : ℝ) (hV : V ∈ Set.Ico (0 : ℝ) 1) :
    (0 ≤ inward right p y → 0 ≤ inward right (peakIndex right p) (roundNode y V)) ∧
      ((inward right (peakIndex right p) (roundNode y V) : ℤ) : ℝ) - 2 ≤ 24 * inward right p y := by
  cases right <;> simp only [inward, peakIndex, roundNode, Bool.false_eq_true, if_false, if_true]
  · constructor
    · intro h
      have h' : ((⌊24 * y + V⌋ : ℤ) : ℝ) < ((⌈24 * p⌉ + 1 : ℤ) : ℝ) := by
        push_cast
        linarith only [Int.floor_le (24 * y + V), Int.le_ceil (24 * p), h, hV.2]
      have : ⌊24 * y + V⌋ < ⌈24 * p⌉ + 1 := by exact_mod_cast h'
      omega
    · push_cast
      linarith only [Int.lt_floor_add_one (24 * y + V), Int.ceil_lt_add_one (24 * p), hV.1]
  · constructor
    · intro h
      exact sub_nonneg.mpr (Int.floor_le_floor (by linarith only [h, hV.1]))
    · push_cast
      linarith only [Int.floor_le (24 * y + V), Int.lt_floor_add_one (24 * p), hV.2]

private theorem profile_le_eProf {u : ℝ} {n : ℤ} (hu : 0 ≤ u) (hn : (n : ℝ) - 2 ≤ 24 * u) :
    profile u ≤ eProf n := by
  have h0 : (0 : ℝ) ≤ ((max 0 (n - 2) : ℤ) : ℝ) := by exact_mod_cast le_max_left 0 (n - 2)
  have h1 : ((max 0 (n - 2) : ℤ) : ℝ) ≤ 24 * u := by
    push_cast
    exact max_le (by positivity) hn
  exact profile_anti (by positivity) (by linarith only [h1])

private theorem eProf_nonneg (n : ℤ) : 0 ≤ eProf n := by
  let u : ℝ := ((max 0 (n - 2) : ℤ) : ℝ) / 24
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have h := profile_anti hu (le_max_right 4 u)
  rwa [profile_far (le_max_left 4 u)] at h

/-- Choose the preimage of the endpoint nearest the transported centre. All interior
images within six units of that centre see only this endpoint profile. -/
private theorem endpoint_geometry (neg : Bool) (r t : ℝ)
    (hgt : isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    ∃ (right : Bool) (p : ℝ), 0 ≤ inward right p t ∧
      ∀ y, isoR neg r y ∈ Set.Icc (0 : ℝ) 32 → 0 ≤ inward right p y ∧
        (|y - t| < 6 → psi (isoR neg r y) = profile (inward right p y)) := by
  have dist (y : ℝ) : |isoR neg r y - isoR neg r t| = |y - t| := by
    cases neg
    · simp [isoR]
    · simp [isoR, abs_sub_comm]
      congr 1
      ring
  rcases le_or_gt (isoR neg r t) 16 with ht | ht
  · obtain ⟨right, p, hp⟩ : ∃ (right : Bool) (p : ℝ), ∀ y, inward right p y = isoR neg r y := by
      cases neg
      · exact ⟨true, -r, fun y => by simp [inward, isoR]⟩
      · exact ⟨false, r, fun y => by simp [inward, isoR]; ring⟩
    refine ⟨right, p, (hp t).symm ▸ hgt.1, ?_⟩
    intro y hy
    rw [hp]
    refine ⟨hy.1, fun hnear => psi_left hy.1 ?_⟩
    linarith only [ht, (abs_lt.mp ((dist y).trans_lt hnear)).2]
  · obtain ⟨right, p, hp⟩ : ∃ (right : Bool) (p : ℝ), ∀ y, inward right p y = 32 - isoR neg r y := by
      cases neg
      · exact ⟨false, 32 - r, fun y => by simp [inward, isoR]; ring⟩
      · exact ⟨true, r - 32, fun y => by simp [inward, isoR]; ring⟩
    refine ⟨right, p, (hp t).symm ▸ sub_nonneg.mpr hgt.2, ?_⟩
    intro y hy
    rw [hp]
    refine ⟨sub_nonneg.mpr hy.2, fun hnear => psi_right ?_ hy.2⟩
    linarith only [ht, (abs_lt.mp ((dist y).trans_lt hnear)).1]

private theorem gridWeight_nonneg (n : ℤ) : 0 ≤ gridWeight n := by
  unfold gridWeight kernel
  positivity

/-- With physical separation at least six, even one mesh step of rounding error leaves
the two nodes outside the tent of half-width five. -/
private theorem gridWeight_far {y t V : ℝ} (h : 6 ≤ |y - t|) :
    gridWeight (roundNode y V - roundNode t V) = 0 := by
  have fy : (roundNode y V : ℝ) ≤ 24 * y + V := Int.floor_le _
  have fy' : 24 * y + V < (roundNode y V : ℝ) + 1 := Int.lt_floor_add_one _
  have ft : (roundNode t V : ℝ) ≤ 24 * t + V := Int.floor_le _
  have ft' : 24 * t + V < (roundNode t V : ℝ) + 1 := Int.lt_floor_add_one _
  have hd : (120 : ℝ) ≤ |((roundNode y V - roundNode t V : ℤ) : ℝ)| := by
    push_cast
    rcases le_or_gt t y with hty | hty
    · rw [abs_of_nonneg (sub_nonneg.mpr hty)] at h
      exact le_trans (by linarith only [fy', ft, h]) (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr hty.le)] at h
      exact le_trans (by linarith only [ft', fy, h]) (neg_le_abs _)
  unfold gridWeight kernel
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    max_eq_left (by linarith only [hd]), max_eq_left (by linarith only [hd])]
  ring

private def scoreFactor (t gy : ℝ) : ℝ :=
  if gy ∈ Set.Icc (0 : ℝ) 32 then (1 + psi t - psi gy) / 2 else 1

private theorem score_eq (t y gy : ℝ) :
    score t y gy = kernel (y - t) * scoreFactor t gy := by
  simp only [score, scoreFactor, Set.mem_Icc]
  split <;> ring

private theorem nodeScore_eq (right : Bool) (k i j : ℤ) :
    nodeScore i (some (right, k)) j = gridWeight (j - i) *
      (if inward right k j < 0 then 1 else (1 + fLow i - eProf (inward right k j)) / 2) := by
  simp only [nodeScore, inward]
  split_ifs <;> ring

/-- For one shift, every node score is bounded by its rounded kernel weight times the
original score coefficient, with the same admissible peak for all seed points. -/
private theorem rounded_scores {t V : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32)
    (hV : V ∈ Set.Ico (0 : ℝ) 1) (neg : Bool) (r : ℝ)
    (hgt : isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    ∃ peak, Admissible (roundNode t V) peak ∧
      ∀ y, nodeScore (roundNode t V) peak (roundNode y V) ≤
        gridWeight (roundNode y V - roundNode t V) * scoreFactor t (isoR neg r y) := by
  obtain ⟨right, p, htp, hgeom⟩ := endpoint_geometry neg r t hgt
  let k := peakIndex right p
  let i := roundNode t V
  refine ⟨some (right, k), ?_, ?_⟩
  · have h := (inward_round right p t V hV).1 htp
    cases right <;> simpa [Admissible, inward, k] using h
  · intro y
    let j := roundNode y V
    let n := inward right k j
    rw [nodeScore_eq]
    change gridWeight (j - i) * (if n < 0 then 1 else (1 + fLow i - eProf n) / 2) ≤
      gridWeight (j - i) * scoreFactor t (isoR neg r y)
    have hf : fLow i ≤ psi t := fLow_le ht hV
    by_cases hy : isoR neg r y ∈ Set.Icc (0 : ℝ) 32
    · obtain ⟨hu, hprofile⟩ := hgeom y hy
      obtain ⟨hsign, hdist⟩ := inward_round right p y V hV
      rw [if_neg (not_lt.mpr (hsign hu)), scoreFactor, if_pos hy]
      rcases lt_or_ge |y - t| 6 with hnear | hfar
      · apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _)
        have hp : psi (isoR neg r y) ≤ eProf n := (hprofile hnear).le.trans (profile_le_eProf hu hdist)
        linarith only [hf, hp]
      · have hz : gridWeight (j - i) = 0 := gridWeight_far hfar
        simp only [hz, zero_mul, le_refl]
    · rw [scoreFactor, if_neg hy]
      apply mul_le_mul_of_nonneg_left _ (gridWeight_nonneg _)
      split_ifs
      · exact le_rfl
      · linarith only [hf, psi_le_one_in ⟨ht.1.le, ht.2.le⟩, eProf_nonneg n]

/-! ## Averaging the kernel of each pair -/

private theorem kernel_grid (x : ℝ) : kernel (x / 24) =
    7 / 10 / 5 * max 0 (1 - |x| / ((120 : ℤ) : ℝ)) +
    3 / 10 * 24 * max 0 (1 - |x| / ((1 : ℤ) : ℝ)) := by
  unfold kernel
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  push_cast
  ring_nf

private theorem kernel_cell (n : ℤ) (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    kernel ((n + d) / 24) = (1 - d) * kernel (n / 24 : ℝ) + d * kernel ((n + 1) / 24 : ℝ) := by
  rw [kernel_grid, kernel_grid, kernel_grid,
    tent_cell (by norm_num : (0 : ℤ) < 120) n d h0 h1, tent_cell (by norm_num : (0 : ℤ) < 1) n d h0 h1]
  ring

private theorem integral_kernel (x z : ℝ) :
    ∫ V, shiftStep gridWeight (24 * x) (24 * z) V ∂shiftMeasure = kernel (x - z) := by
  have h := integral_shiftStep_eq (h := fun u => kernel (u / 24)) kernel_cell (24 * x) (24 * z)
  rw [show (24 * x - 24 * z) / 24 = x - z by ring] at h
  exact h

/-- One common shift of the mesh gives an admissible peak and rounded seed coordinates
whose grid energy plus weighted score is at most the original continuous value. -/
theorem rounding {ι : Type*} (S : Finset ι) (y : ι → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ a ∈ S, y a ∈ Set.Ioo (0 : ℝ) 32) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 32)
    (neg : Bool) (r : ℝ) (hgt : Erdos530Gap103.isoR neg r t ∈ Set.Icc (0 : ℝ) 32) :
    ∃ (J : ι → ℤ) (i : ℤ) (peak : Option (Bool × ℤ)),
      (∀ a ∈ S, J a ∈ Icc (0 : ℤ) 768) ∧ i ∈ Icc (0 : ℤ) 768 ∧ Admissible i peak ∧
      w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, gridWeight (J a - J a') +
          2 * sCoef * w * ∑ a ∈ S, nodeScore i peak (J a) ≤
        w ^ 2 * ∑ a ∈ S, ∑ a' ∈ S, kernel (y a - y a') +
          2 * sCoef * w * ∑ a ∈ S, score t (y a) (Erdos530Gap103.isoR neg r (y a)) := by
  let step (x z : ℝ) := shiftStep gridWeight (24 * x) (24 * z)
  have integrable_step (x z : ℝ) : Integrable (step x z) shiftMeasure := shiftStep_integrable _ _ _
  let factor (a : ι) := scoreFactor t (isoR neg r (y a))
  let energy (V : ℝ) := ∑ a ∈ S, ∑ b ∈ S, step (y a) (y b) V
  let charge (V : ℝ) := ∑ a ∈ S, step (y a) t V * factor a
  have iE : Integrable energy shiftMeasure :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => integrable_step _ _
  have iC : Integrable charge shiftMeasure :=
    integrable_finsetSum _ fun a _ => (integrable_step _ _).mul_const (factor a)
  have meanE : ∫ V, energy V ∂shiftMeasure = ∑ a ∈ S, ∑ b ∈ S, kernel (y a - y b) := by
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => integrable_step (y a) (y b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => integrable_step (y a) (y b)]
    exact Finset.sum_congr rfl fun b _ => integral_kernel _ _
  have meanC : ∫ V, charge V ∂shiftMeasure = ∑ a ∈ S, score t (y a) (isoR neg r (y a)) := by
    rw [integral_finsetSum _ fun a _ => (integrable_step (y a) t).mul_const (factor a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_mul_const, score_eq, ← integral_kernel (y a) t]
  let total (V : ℝ) := w ^ 2 * energy V + 2 * sCoef * w * charge V
  have iTotal : Integrable total shiftMeasure := (iE.const_mul _).add (iC.const_mul _)
  obtain ⟨V, hV, hmean⟩ := exists_shift_le_integral iTotal
  obtain ⟨peak, hadm, hscores⟩ := rounded_scores ht hV neg r hgt
  refine ⟨fun a => roundNode (y a) V, roundNode t V, peak,
    fun a ha => roundNode_mem (hy a ha) hV, roundNode_mem ht hV, hadm, ?_⟩
  have node_step (x z : ℝ) : gridWeight (roundNode x V - roundNode z V) = step x z V :=
    shiftStep_eq _ _ _ hV
  have energy_eq : ∑ a ∈ S, ∑ b ∈ S, gridWeight (roundNode (y a) V - roundNode (y b) V) = energy V :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => node_step _ _
  have charge_le : ∑ a ∈ S, nodeScore (roundNode t V) peak (roundNode (y a) V) ≤ charge V := by
    refine Finset.sum_le_sum fun a _ => ?_
    exact (hscores (y a)).trans_eq (congrArg (· * factor a) (node_step (y a) t))
  have hcoef : 0 ≤ 2 * sCoef * w := mul_nonneg (by norm_num [sCoef]) hw
  calc
    _ ≤ total V := by
      rw [energy_eq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left charge_le hcoef)
    _ ≤ ∫ V, total V ∂shiftMeasure := hmean
    _ = _ := by
      rw [integral_add (iE.const_mul _) (iC.const_mul _), integral_const_mul, integral_const_mul,
        meanE, meanC]

end

end ErdosSwarm.Erdos530Gap78
