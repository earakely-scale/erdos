import ErdosSwarm.Erdos530Gap75.GridBridge

/-!
# The integer side of the 74/75 grid certificate that does not depend on a checker (brief A3b-3)

`verify.py` of `experiments/erdos530/grid-certificate-75/` computes the broad potential of a
witness from the doubly summed masses `F(q) = Σ_k (q − k)₊ b_k` (`ramp`): a tent of width `m` is
a second difference of the ramp. `conv_add_ramp` is that identity for the integer potential
`conv` of `GridWitness.lean`, and `placementCert_of_floors` restates `PlacementCert` with the
rounded quantities of `verify.py` (`x`, `cost`, `z`) written as the floors it computes.
The second half works on natural indices, as a checker does: `placementCert_of_nat` for one
placement and `placementCert_of_block`, `numberedLower_of_block` for a whole rectangle of
placements in one table row, where the share numerators are bounded through `ShareOK` (interval
bounds on the two profiles of the row, `le_alloc32ShareNum_block_knots/_radius`).
Nothing here depends on how a checker stores its data.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset

/-- `F(q) = Σ_k (q − k)₊ b_k`, the doubly summed masses (`prefix` of `verify.py`). -/
noncomputable def ramp (b : ℤ → ℕ) (q : ℤ) : ℕ := ∑ k ∈ Icc (0 : ℤ) 512, (q - k).toNat * b k

/-- The masses up to the node `q` (`accumulate(mass)` of `verify.py`). -/
noncomputable def massUpTo (b : ℤ → ℕ) (q : ℤ) : ℕ := ∑ k ∈ Icc (0 : ℤ) 512, if k ≤ q then b k else 0

theorem ramp_of_nonpos (b : ℤ → ℕ) {q : ℤ} (hq : q ≤ 0) : ramp b q = 0 := by
  unfold ramp
  refine sum_eq_zero fun k hk => ?_
  rw [mem_Icc] at hk
  rw [Int.toNat_of_nonpos (by omega), zero_mul]

theorem massUpTo_of_neg (b : ℤ → ℕ) {q : ℤ} (hq : q < 0) : massUpTo b q = 0 := by
  unfold massUpTo
  refine sum_eq_zero fun k hk => ?_
  rw [mem_Icc] at hk
  rw [if_neg (by omega)]

/-- The ramp is the running sum of the running sums of the masses. -/
theorem ramp_succ (b : ℤ → ℕ) (q : ℤ) : ramp b (q + 1) = ramp b q + massUpTo b q := by
  unfold ramp massUpTo
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [show (q + 1 - k).toNat = (q - k).toNat + 1 by omega]
    ring
  · rw [show (q + 1 - k).toNat = (q - k).toNat by omega, add_zero]

theorem massUpTo_succ (b : ℤ → ℕ) (q : ℤ) :
    massUpTo b (q + 1) = massUpTo b q + if 0 ≤ q + 1 ∧ q + 1 ≤ 512 then b (q + 1) else 0 := by
  unfold massUpTo
  have key : ∀ k ∈ Icc (0 : ℤ) 512, (if k ≤ q + 1 then b k else 0) =
      (if k ≤ q then b k else 0) + if k = q + 1 then b k else 0 := by
    intro k _
    by_cases h1 : k ≤ q
    · rw [if_pos (by omega), if_pos h1, if_neg (by omega), add_zero]
    · by_cases h2 : k = q + 1
      · rw [if_pos (by omega), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (by omega), if_neg h1, if_neg h2]
  rw [sum_congr rfl key, sum_add_distrib, sum_ite_eq' (Icc (0 : ℤ) 512) (q + 1) b]
  simp only [mem_Icc]

theorem massUpTo_of_le (b : ℤ → ℕ) {q : ℤ} (hq : 512 ≤ q) : massUpTo b q = massUpTo b 512 := by
  unfold massUpTo
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Icc] at hk
  rw [if_pos (by omega), if_pos hk.2]

/-- A tent of width `m` is a second difference of the ramp. -/
theorem tent_add_ramp (m : ℕ) (n : ℤ) :
    (m - n.natAbs) + 2 * n.toNat = (n + m).toNat + (n - m).toNat := by
  omega

/-- The broad kernel as a combination of second differences of the ramp. -/
theorem broadK_add_ramp (n : ℤ) :
    broadK n + 2 * 1293830 * n.toNat =
      705600 * ((n + 16).toNat + (n - 16).toNat) + 88200 * ((n + 32).toNat + (n - 32).toNat) +
      137200 * ((n + 48).toNat + (n - 48).toNat) + 110250 * ((n + 64).toNat + (n - 64).toNat) +
      35280 * ((n + 80).toNat + (n - 80).toNat) + 181300 * ((n + 96).toNat + (n - 96).toNat) +
      36000 * ((n + 112).toNat + (n - 112).toNat) := by
  unfold broadK
  omega

/-- **The potential by second differences** (`prepare` of `verify.py`): with
`COEFS = (705600, 88200, 137200, 110250, 35280, 181300, 36000)`, of sum `1293830`,
`conv b j = Σ_h COEFS_h (F(j + 16h) + F(j − 16h) − 2F(j))`. -/
theorem conv_add_ramp (b : ℤ → ℕ) (j : ℤ) :
    conv b j + 2 * 1293830 * ramp b j =
      705600 * (ramp b (j + 16) + ramp b (j - 16)) + 88200 * (ramp b (j + 32) + ramp b (j - 32)) +
      137200 * (ramp b (j + 48) + ramp b (j - 48)) + 110250 * (ramp b (j + 64) + ramp b (j - 64)) +
      35280 * (ramp b (j + 80) + ramp b (j - 80)) + 181300 * (ramp b (j + 96) + ramp b (j - 96)) +
      36000 * (ramp b (j + 112) + ramp b (j - 112)) := by
  unfold conv ramp
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h := broadK_add_ramp (j - k)
  have e : ∀ c : ℤ, j - k + c = j + c - k := fun c => by ring
  have e' : ∀ c : ℤ, j - k - c = j - c - k := fun c => by ring
  simp only [e, e'] at h
  calc broadK (j - k) * b k + 2 * 1293830 * ((j - k).toNat * b k)
      = (broadK (j - k) + 2 * 1293830 * (j - k).toNat) * b k := by ring
    _ = _ := by rw [h]; ring

/- ## The share numerator inside one table row -/

theorem alloc32ShareNum_of_lt {l : ℕ} (i : ℤ) {j : ℤ} (h : (l : ℤ) < j) :
    alloc32ShareNum l i j = 32768 := if_pos h

/-- `share_num` of `verify.py` read in the table row of the overlap: for nodes `i, j ≤ l` it is
`H + h(i, l − i) − h(l − j, j)` in the band of `j − i`, `H = 16384`. -/
theorem alloc32ShareNum_of_row {l : ℕ} {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) :
    alloc32ShareNum l i j =
      16384 + (row.height (alloc32Band ((j : ℤ) - i)) i (l - i)).val -
        (row.height (alloc32Band ((j : ℤ) - i)) (l - j) j).val := by
  have hrow := alloc32Row?_of_mem hr hlo hhi
  unfold alloc32ShareNum
  rw [if_neg (by omega), alloc32Num_of_row hrow (by omega) (by omega),
    alloc32Num_of_row hrow (by omega) (by omega), Int.toNat_natCast,
    show ((l : ℤ) - j).toNat = l - j by omega, show l - (l - j) = j by omega]

/-- A lower bound for the share numerator from a lower bound `own` for the height at the node
and an upper bound `partner` for the height at the partner node. It also holds when the
partner is outside the overlap, where the numerator is `2H`. -/
theorem le_alloc32ShareNum {l : ℕ} {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) {i j : ℕ} (hi : i ≤ l) {own partner : ℕ}
    (hown : own ≤ 16384)
    (h : j ≤ l → own ≤ (row.height (alloc32Band ((j : ℤ) - i)) i (l - i)).val ∧
      (row.height (alloc32Band ((j : ℤ) - i)) (l - j) j).val ≤ partner) :
    16384 + own - partner ≤ alloc32ShareNum l i j := by
  by_cases hj : j ≤ l
  · rw [alloc32ShareNum_of_row hr hlo hhi hi hj]
    have := h hj
    omega
  · rw [alloc32ShareNum_of_lt (i : ℤ) (by omega)]
    omega

/- ## Heights through the profiles of a row -/

open private Alloc32Row.radiusProfile Alloc32Row.blend Alloc32Row.knotProfile
  Alloc32Row.knotProfile.go from ErdosSwarm.Erdos530Gap75.Alloc32Profile

/-- The ordinates of one signed band of a table row, as natural numbers. -/
def Alloc32Row.ord (row : Alloc32Row) (band k : ℕ) : ℕ :=
  ((row.heights.getD band #[]).getD k 0).val

theorem Alloc32Row.height_knots {row : Alloc32Row} {nodes : List ℕ}
    (hs : row.shape = .knots nodes) (band x y : ℕ) :
    row.height band x y = row.profile band false x := by
  simp only [Alloc32Row.height, hs]

theorem Alloc32Row.height_radius {row : Alloc32Row} {r : ℕ} (hs : row.shape = .radius r)
    (band x y : ℕ) :
    row.height band x y = if x < r then row.profile band false x else row.profile band true y := by
  simp only [Alloc32Row.height, hs]

/-- A profile of a radius row, as `decode` of `verify.py` computes it: linear interpolation
(rounded down) between ordinates eight nodes apart, the left ordinates starting at index `0`,
the right ones at `r/8`, both ending at the common ordinate of index `2(r/8)`. -/
theorem Alloc32Row.profile_radius {row : Alloc32Row} {r : ℕ} (hs : row.shape = .radius r)
    (band : ℕ) (right : Bool) (x : ℕ) :
    (row.profile band right x).val =
      if x / 8 < r / 8 then
        ((8 - x % 8) * row.ord band ((if right then r / 8 else 0) + x / 8) +
          x % 8 * row.ord band (if x / 8 + 1 = r / 8 then 2 * (r / 8)
            else (if right then r / 8 else 0) + x / 8 + 1)) / (8 - x % 8 + x % 8)
      else row.ord band (2 * (r / 8)) := by
  simp only [Alloc32Row.profile, hs, Alloc32Row.radiusProfile, Alloc32Row.ord]
  split_ifs <;> rfl

/-- Beyond the radius both profiles of a radius row take the common ordinate. -/
theorem Alloc32Row.profile_radius_of_le {row : Alloc32Row} {r : ℕ} (hs : row.shape = .radius r)
    (h8 : 8 ∣ r) (band : ℕ) (right : Bool) {x : ℕ} (hx : r ≤ x) :
    (row.profile band right x).val = row.ord band (2 * (r / 8)) := by
  rw [Alloc32Row.profile_radius hs, if_neg (by omega)]

/-- The common ordinate of a radius row is the value of both profiles at the radius, the last
position a checker has to store. -/
theorem Alloc32Row.ord_common {row : Alloc32Row} {r : ℕ} (hs : row.shape = .radius r)
    (h8 : 8 ∣ r) (band : ℕ) (right : Bool) :
    row.ord band (2 * (r / 8)) = (row.profile band right r).val :=
  (Alloc32Row.profile_radius_of_le hs h8 band right le_rfl).symm

/-- Every radius of the table is a multiple of eight (`verify.py` requires it of a radius
entry), so `x < r` is `x / 8 < r / 8`. -/
theorem alloc32Rows_radius_dvd {row : Alloc32Row} (hr : row ∈ alloc32Rows) {r : ℕ}
    (hs : row.shape = .radius r) : 8 ∣ r := by
  have h : alloc32Rows.all (fun row =>
      match row.shape with
      | .radius r => r % 8 == 0
      | .knots _ => true) = true := by decide +kernel
  have h' := List.all_eq_true.mp h row hr
  rw [hs] at h'
  exact Nat.dvd_of_mod_eq_zero (by simpa using h')

/-- The profile of a knot row as a function on natural numbers: `decode` of `verify.py`, read
at one node. `left` is the knot before the list and `j` its index. -/
def knotVal (ys : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, j, [] => ys j
  | left, j, right :: rest =>
    if x < right then ((right - x) * ys j + (x - left) * ys (j + 1)) / (right - x + (x - left))
    else knotVal ys x right (j + 1) rest

theorem knotProfile_go_val (ys : Array (Fin 16385)) (x left j : ℕ) (rest : List ℕ) :
    (Alloc32Row.knotProfile.go ys x left j rest).val =
      knotVal (fun k => (ys.getD k 0).val) x left j rest := by
  induction rest generalizing left j with
  | nil => rfl
  | cons right rest ih =>
    simp only [Alloc32Row.knotProfile.go, knotVal]
    split_ifs
    · rfl
    · exact ih right (j + 1)

theorem Alloc32Row.profile_knots {row : Alloc32Row} {first : ℕ} {rest : List ℕ}
    (hs : row.shape = .knots (first :: rest)) (band : ℕ) (right : Bool) (x : ℕ) :
    (row.profile band right x).val = knotVal (row.ord band) x first 0 rest := by
  simp only [Alloc32Row.profile, hs, Alloc32Row.knotProfile]
  exact knotProfile_go_val _ x first 0 rest

/-- Between two knots the profile is the rounded-down interpolation, whatever came before. -/
theorem knotVal_of_lt (ys : ℕ → ℕ) {x left right : ℕ} (j : ℕ) (rest : List ℕ) (h : x < right) :
    knotVal ys x left j (right :: rest) =
      ((right - x) * ys j + (x - left) * ys (j + 1)) / (right - x + (x - left)) := by
  rw [knotVal, if_pos h]

theorem knotVal_of_le (ys : ℕ → ℕ) {x left right : ℕ} (j : ℕ) (rest : List ℕ) (h : right ≤ x) :
    knotVal ys x left j (right :: rest) = knotVal ys x right (j + 1) rest := by
  rw [knotVal, if_neg (by omega)]

/-- The share numerator in a knot row is bounded below through the single profile: `own` below
the profile at the node, `partner` above it at the partner's distance from the right end. -/
theorem le_alloc32ShareNum_knots {l : ℕ} {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    {nodes : List ℕ} (hs : row.shape = .knots nodes)
    (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) {i j : ℕ} (hi : i ≤ l) {own partner : ℕ}
    (hown_le : own ≤ 16384)
    (hown : own ≤ (row.profile (alloc32Band ((j : ℤ) - i)) false i).val)
    (hpartner : j ≤ l → (row.profile (alloc32Band ((j : ℤ) - i)) false (l - j)).val ≤ partner) :
    16384 + own - partner ≤ alloc32ShareNum l i j := by
  refine le_alloc32ShareNum hr hlo hhi hi hown_le fun hj => ?_
  rw [Alloc32Row.height_knots hs, Alloc32Row.height_knots hs]
  exact ⟨hown, hpartner hj⟩

/-- The share numerator in a radius row: the height at distances `x, y` from the two ends is
the left profile at `x < r`, else the right profile at `y < r`, else the common ordinate. This
is the case analysis behind `own_minimum` and `coefficient_bounds` of `verify.py`. -/
theorem le_alloc32ShareNum_radius {l : ℕ} {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    {r : ℕ} (hs : row.shape = .radius r) (h8 : 8 ∣ r)
    (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) {i j : ℕ} (hi : i ≤ l) {own partner : ℕ}
    (hown_le : own ≤ 16384)
    (hown : if i < r then own ≤ (row.profile (alloc32Band ((j : ℤ) - i)) false i).val
      else if l - i < r then own ≤ (row.profile (alloc32Band ((j : ℤ) - i)) true (l - i)).val
      else own ≤ row.ord (alloc32Band ((j : ℤ) - i)) (2 * (r / 8)))
    (hpartner : j ≤ l →
      if l - j < r then (row.profile (alloc32Band ((j : ℤ) - i)) false (l - j)).val ≤ partner
      else if j < r then (row.profile (alloc32Band ((j : ℤ) - i)) true j).val ≤ partner
      else row.ord (alloc32Band ((j : ℤ) - i)) (2 * (r / 8)) ≤ partner) :
    16384 + own - partner ≤ alloc32ShareNum l i j := by
  refine le_alloc32ShareNum hr hlo hhi hi hown_le fun hj => ?_
  rw [Alloc32Row.height_radius hs, Alloc32Row.height_radius hs]
  constructor
  · by_cases h1 : i < r
    · rw [if_pos h1] at hown ⊢
      exact hown
    · rw [if_neg h1] at hown ⊢
      by_cases h2 : l - i < r
      · rw [if_pos h2] at hown
        exact hown
      · rw [if_neg h2] at hown
        rw [Alloc32Row.profile_radius_of_le hs h8 _ _ (by omega)]
        exact hown
  · have hp := hpartner hj
    by_cases h1 : l - j < r
    · rw [if_pos h1] at hp ⊢
      exact hp
    · rw [if_neg h1] at hp ⊢
      by_cases h2 : j < r
      · rw [if_pos h2] at hp
        exact hp
      · rw [if_neg h2] at hp
        rw [Alloc32Row.profile_radius_of_le hs h8 _ _ (by omega)]
        exact hp

/- ## A whole rectangle of placements

A block of the certificate is a rectangle `a ≤ i ≤ b`, `c ≤ l − i ≤ d` inside one table row.
For one offset `t` the next two lemmas give a lower bound for the share numerator at every
placement of the block from bounds for the profiles on intervals: these are the hypotheses
that interval minima and maxima computed by a checker have to meet. -/

/-- A knot row: `own` below the profile on `[a, b]`, `partner` above it on `[c − t, d − t]`;
only positions up to the last knot `row.hi` are read. -/
theorem le_alloc32ShareNum_block_knots {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    {nodes : List ℕ} (hs : row.shape = .knots nodes) {a b c d : ℕ} {t : ℤ} {own partner : ℕ}
    (hown_le : own ≤ 16384)
    (hown : ∀ x : ℕ, a ≤ x → x ≤ b → x ≤ row.hi →
      own ≤ (row.profile (alloc32Band t) false x).val)
    (hpartner : ∀ x : ℕ, (c : ℤ) ≤ x + t → (x : ℤ) + t ≤ d → x ≤ row.hi →
      (row.profile (alloc32Band t) false x).val ≤ partner)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) (ht : 0 ≤ (i : ℤ) + t) :
    16384 + own - partner ≤ alloc32ShareNum l i ((i : ℤ) + t) := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ht
  obtain rfl : t = (j : ℤ) - i := by omega
  rw [hj]
  exact le_alloc32ShareNum_knots hr hs hlo hhi (by omega) hown_le (hown i ha hb (by omega))
    fun hjl => hpartner (l - j) (by omega) (by omega) (by omega)

/-- A radius row, with the three cases of `own_minimum` and of `coefficient_bounds` in
`verify.py`: the left profile before the radius, the right profile before the radius (needed
only if some node of the rectangle is at distance `≥ r` from the left end), and the common
ordinate (needed only if both distances can be `≥ r`). -/
theorem le_alloc32ShareNum_block_radius {row : Alloc32Row} (hr : row ∈ alloc32Rows)
    {r : ℕ} (hs : row.shape = .radius r) {a b c d : ℕ} {t : ℤ} {own partner : ℕ}
    (hown_le : own ≤ 16384)
    (h1 : ∀ x : ℕ, a ≤ x → x ≤ b → x < r → own ≤ (row.profile (alloc32Band t) false x).val)
    (h2 : ∀ y : ℕ, c ≤ y → y ≤ d → y < r → r ≤ b →
      own ≤ (row.profile (alloc32Band t) true y).val)
    (h3 : r ≤ b → r ≤ d → own ≤ row.ord (alloc32Band t) (2 * (r / 8)))
    (p1 : ∀ x : ℕ, (c : ℤ) ≤ x + t → (x : ℤ) + t ≤ d → x < r →
      (row.profile (alloc32Band t) false x).val ≤ partner)
    (p2 : ∀ y : ℕ, (a : ℤ) + t ≤ y → (y : ℤ) ≤ b + t → y < r → (r : ℤ) + t ≤ d →
      (row.profile (alloc32Band t) true y).val ≤ partner)
    (p3 : (r : ℤ) + t ≤ d → (r : ℤ) ≤ b + t → row.ord (alloc32Band t) (2 * (r / 8)) ≤ partner)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) (ht : 0 ≤ (i : ℤ) + t) :
    16384 + own - partner ≤ alloc32ShareNum l i ((i : ℤ) + t) := by
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le ht
  obtain rfl : t = (j : ℤ) - i := by omega
  rw [hj]
  refine le_alloc32ShareNum_radius hr hs (alloc32Rows_radius_dvd hr hs) hlo hhi (by omega)
    hown_le ?_ fun hjl => ?_
  · split_ifs with q1 q2
    · exact h1 i ha hb q1
    · exact h2 (l - i) (by omega) (by omega) q2 (by omega)
    · exact h3 (by omega) (by omega)
  · split_ifs with q1 q2
    · exact p1 (l - j) (by omega) (by omega) q1
    · exact p2 j (by omega) (by omega) q2 (by omega)
    · exact p3 (by omega) (by omega)

/-- `PlacementCert` with the rounded quantities of `verify.py` that belong to the witness
written as the floors it computes: the positive parts `x_j = (L − ⌊16·conv_j/D⌋)₊` and the cost
`⌈1024·Σ b_j conv_j/D⌉`, `D = 282240000`. What is left to a checker is a lower bound `Y` for
`x` at the nodes `i + t`, a lower bound `m` for the numerators of the shares, linear terms `z`
below `2·6997·K_t·m_t/(1000·D)`, and the final comparison. -/
theorem placementCert_of_x {l : ℕ} {i : ℤ} (offsets : Finset ℤ) (b : ℤ → ℕ) (L : ℕ)
    (Y z m : ℤ → ℕ)
    (hmem : ∀ t ∈ offsets, i + t ∈ Icc (0 : ℤ) 512)
    (hY : ∀ t ∈ offsets, Y t ≤ L - 16 * conv b (i + t) / 282240000)
    (hm : ∀ t ∈ offsets, m t ≤ alloc32ShareNum l i (i + t))
    (hz : ∀ t ∈ offsets, z t * (1000 * 282240000) ≤ 2 * 6997 * gridK t * m t)
    (htest : 32002 * (400 * 65536 ^ 2) +
        100000 * ((1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j + 282239999) / 282240000 +
          (∑ j ∈ Icc (0 : ℤ) 512, (L - 16 * conv b j / 282240000) ^ 2) +
          ∑ t ∈ offsets, (Y t - z t) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2) :
    PlacementCert l i := by
  refine ⟨offsets, b, L, _, fun j => L - 16 * conv b j / 282240000, Y, z, m, hmem, ?_,
    fun j _ => ?_, hY, hm, hz, htest⟩
  · have := Nat.div_add_mod (1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j + 282239999) 282240000
    have := Nat.mod_lt (1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j + 282239999)
      (show 0 < 282240000 by norm_num)
    omega
  · have := Nat.div_mul_le_self (16 * conv b j) 282240000
    have h2 : L ≤ 16 * conv b j / 282240000 + (L - 16 * conv b j / 282240000) := by omega
    calc L * 282240000 ≤ (16 * conv b j / 282240000 + (L - 16 * conv b j / 282240000)) * 282240000 :=
          Nat.mul_le_mul_right _ h2
      _ = 16 * conv b j / 282240000 * 282240000 + (L - 16 * conv b j / 282240000) * 282240000 := by
          ring
      _ ≤ 16 * conv b j + (L - 16 * conv b j / 282240000) * 282240000 :=
          Nat.add_le_add_right this _

/-- The same with the linear terms `z_t = ⌊2·6997·K_t·m_t/(1000·D)⌋` of `verify.py`. -/
theorem placementCert_of_floors {l : ℕ} {i : ℤ} (offsets : Finset ℤ) (b : ℤ → ℕ) (L : ℕ)
    (Y m : ℤ → ℕ)
    (hmem : ∀ t ∈ offsets, i + t ∈ Icc (0 : ℤ) 512)
    (hY : ∀ t ∈ offsets, Y t ≤ L - 16 * conv b (i + t) / 282240000)
    (hm : ∀ t ∈ offsets, m t ≤ alloc32ShareNum l i (i + t))
    (htest : 32002 * (400 * 65536 ^ 2) +
        100000 * ((1024 * ∑ j ∈ Icc (0 : ℤ) 512, b j * conv b j + 282239999) / 282240000 +
          (∑ j ∈ Icc (0 : ℤ) 512, (L - 16 * conv b j / 282240000) ^ 2) +
          ∑ t ∈ offsets, (Y t - 2 * 6997 * gridK t * m t / (1000 * 282240000)) ^ 2) <
      8 * 3099999 * 65536 * L + 100000 * ∑ t ∈ offsets, Y t ^ 2) :
    PlacementCert l i :=
  placementCert_of_x offsets b L Y (fun t => 2 * 6997 * gridK t * m t / (1000 * 282240000)) m
    hmem hY hm (fun _ _ => Nat.div_mul_le_self _ _) htest

/-- The final comparison in the form `verify.py` evaluates it, with the saving
`Σ_t (y_t² − (y_t − z_t)₊²)` on the right, gives the form used in `PlacementCert`. -/
theorem test_of_saved' {ι : Type*} (offsets : Finset ι) (Y z : ι → ℕ) {A B : ℕ}
    (h : A < B + 100000 * ∑ t ∈ offsets, (Y t ^ 2 - (Y t - z t) ^ 2)) :
    A + 100000 * ∑ t ∈ offsets, (Y t - z t) ^ 2 < B + 100000 * ∑ t ∈ offsets, Y t ^ 2 := by
  have e : ∑ t ∈ offsets, (Y t ^ 2 - (Y t - z t) ^ 2) + ∑ t ∈ offsets, (Y t - z t) ^ 2 =
      ∑ t ∈ offsets, Y t ^ 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun t _ => Nat.sub_add_cancel (Nat.pow_le_pow_left (Nat.sub_le _ _) 2)
  omega

theorem test_of_saved (offsets : Finset ℤ) (Y z : ℤ → ℕ) {A B : ℕ}
    (h : A < B + 100000 * ∑ t ∈ offsets, (Y t ^ 2 - (Y t - z t) ^ 2)) :
    A + 100000 * ∑ t ∈ offsets, (Y t - z t) ^ 2 < B + 100000 * ∑ t ∈ offsets, Y t ^ 2 :=
  test_of_saved' offsets Y z h

/- ## The same on natural indices

A checker works with masses `bN : ℕ → ℕ` on the nodes `0, …, 512`, sums over `range 513` and
offsets `t = s − lowN` numbered by `s < cnt`. -/

/-- The broad kernel at a distance `d ≥ 0`. -/
def kerN (d : ℕ) : ℕ :=
  705600 * (16 - d) + 88200 * (32 - d) + 137200 * (48 - d) + 110250 * (64 - d) +
    35280 * (80 - d) + 181300 * (96 - d) + 36000 * (112 - d)

/-- The broad potential of masses on natural nodes, by direct summation. -/
def broadN (bN : ℕ → ℕ) (j : ℕ) : ℕ := ∑ k ∈ range 513, bN k * kerN ((j - k) + (k - j))

/-- The positive part `x_j` of `verify.py`. -/
def xN (bN : ℕ → ℕ) (L j : ℕ) : ℕ := L - 16 * broadN bN j / 282240000

/-- The rounded cost of a witness plus the squares of its positive parts. -/
def penN (bN : ℕ → ℕ) (L : ℕ) : ℕ :=
  (1024 * ∑ j ∈ range 513, bN j * broadN bN j + 282239999) / 282240000 +
    ∑ j ∈ range 513, xN bN L j ^ 2

/-- Masses on natural nodes as a function on `ℤ`. -/
def massZ (bN : ℕ → ℕ) (k : ℤ) : ℕ := bN k.toNat

theorem sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ k ∈ Icc (0 : ℤ) 512, f k = ∑ k ∈ range 513, f (k : ℤ) := by
  refine (sum_bij (fun (k : ℕ) _ => (k : ℤ)) (fun k hk => ?_) (fun a _ b _ h => ?_)
    (fun k hk => ?_) fun _ _ => rfl).symm
  · rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · exact_mod_cast h
  · rw [mem_Icc] at hk
    exact ⟨k.toNat, by rw [mem_range]; omega, by omega⟩

theorem broadK_natCast_sub (j k : ℕ) : broadK ((j : ℤ) - k) = kerN ((j - k) + (k - j)) := by
  unfold broadK kerN
  rw [show ((j : ℤ) - k).natAbs = (j - k) + (k - j) by omega]

theorem conv_massZ (bN : ℕ → ℕ) (j : ℕ) : conv (massZ bN) j = broadN bN j := by
  unfold conv broadN
  rw [sum_Icc_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [broadK_natCast_sub, massZ, Int.toNat_natCast, mul_comm]

/-- The kernel `K_t` at the offset `t = s − lowN`, on natural numbers. -/
theorem gridK_natCast_sub (s lowN : ℕ) :
    gridK ((s : ℤ) - lowN) =
      kerN ((s - lowN) + (lowN - s)) + if s = lowN then 1128960000 else 0 := by
  unfold gridK
  rw [broadK_natCast_sub]
  congr 1
  exact if_congr (by omega) rfl rfl

/-- The index of the magnitude band of a distance. -/
def bandMagN (n : ℕ) : ℕ :=
  if n < 12 then 0 else if n < 24 then 1 else if n < 40 then 2
    else if n < 56 then 3 else if n < 80 then 4 else 5

/-- The signed band of the offset `t = s − lowN`, on natural numbers. -/
theorem alloc32Band_natCast_sub (s lowN : ℕ) :
    alloc32Band ((s : ℤ) - lowN) =
      2 * bandMagN ((s - lowN) + (lowN - s)) + if lowN < s then 1 else 0 := by
  have e : ((s : ℤ) - lowN).natAbs = (s - lowN) + (lowN - s) := by omega
  have e' : (0 < (s : ℤ) - lowN) ↔ lowN < s := by omega
  simp only [alloc32Band, bandMagN, e, e']

/-- There are twelve signed bands. -/
theorem alloc32Band_lt (d : ℤ) : alloc32Band d < 12 := by
  unfold alloc32Band
  dsimp only
  split_ifs <;> omega

/-- **A certified placement on natural indices.** The offsets are `t = s − lowN` for
`s < cnt`; `Y s` is below the positive part at the node `i + t`, `m s` below the numerator of
the share, `Z s` below `2·6997·K_t·m_s/(1000·D)`, and the last hypothesis is the final test of
`verify.py` multiplied by `500` (`27489508681318400000 = 16001·4·10⁵·65536²`). -/
theorem placementCert_of_nat {l i : ℕ} (bN : ℕ → ℕ) (L lowN cnt : ℕ) (Y Z m : ℕ → ℕ)
    (hlow : lowN ≤ i) (hhigh : i + cnt ≤ 513 + lowN)
    (hY : ∀ s < cnt, Y s ≤ xN bN L (i + s - lowN))
    (hm : ∀ s < cnt, m s ≤ alloc32ShareNum l i ((i : ℤ) + ((s : ℤ) - lowN)))
    (hZ : ∀ s < cnt, Z s * (1000 * 282240000) ≤ 2 * 6997 * gridK ((s : ℤ) - lowN) * m s)
    (htest : 27489508681318400000 + 50000000 * penN bN L <
      4000 * 3099999 * 65536 * L + 50000000 * ∑ s ∈ range cnt, (Y s ^ 2 - (Y s - Z s) ^ 2)) :
    PlacementCert l i := by
  have hinj : Set.InjOn (fun s : ℕ => (s : ℤ) - lowN) (range cnt : Finset ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  have hsum : ∀ g : ℕ → ℕ, ∑ t ∈ (range cnt).image (fun s : ℕ => (s : ℤ) - lowN),
      g (t + lowN).toNat = ∑ s ∈ range cnt, g s := by
    intro g
    rw [sum_image hinj]
    refine sum_congr rfl fun s _ => ?_
    rw [show ((s : ℤ) - lowN + lowN).toNat = s by omega]
  refine placementCert_of_x ((range cnt).image fun s : ℕ => (s : ℤ) - lowN) (massZ bN) L
    (fun t => Y (t + lowN).toNat) (fun t => Z (t + lowN).toNat) (fun t => m (t + lowN).toNat)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [mem_range] at hs
    rw [mem_Icc]
    omega
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [mem_range] at hs
    have e : (i : ℤ) + ((s : ℤ) - lowN) = ((i + s - lowN : ℕ) : ℤ) := by omega
    rw [show ((s : ℤ) - lowN + lowN).toNat = s by omega, e, conv_massZ]
    exact hY s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [mem_range] at hs
    rw [show ((s : ℤ) - lowN + lowN).toNat = s by omega]
    exact hm s hs
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    rw [mem_range] at hs
    rw [show ((s : ℤ) - lowN + lowN).toNat = s by omega]
    exact hZ s hs
  · have e1 : ∑ j ∈ Icc (0 : ℤ) 512, massZ bN j * conv (massZ bN) j =
        ∑ j ∈ range 513, bN j * broadN bN j := by
      rw [sum_Icc_eq_sum_range]
      exact sum_congr rfl fun j _ => by rw [conv_massZ, massZ, Int.toNat_natCast]
    have e2 : ∑ j ∈ Icc (0 : ℤ) 512, (L - 16 * conv (massZ bN) j / 282240000) ^ 2 =
        ∑ j ∈ range 513, xN bN L j ^ 2 := by
      rw [sum_Icc_eq_sum_range]
      exact sum_congr rfl fun j _ => by rw [conv_massZ, xN]
    rw [e1, e2, hsum fun s => (Y s - Z s) ^ 2, hsum fun s => Y s ^ 2,
      show 32002 * (400 * 65536 ^ 2) = 54979017362636800 by norm_num]
    have key := test_of_saved' (range cnt) Y Z
      (A := 54979017362636800 + 100000 * penN bN L) (B := 8 * 3099999 * 65536 * L) (by omega)
    unfold penN at key
    omega

/- ## One block of the certificate

A block is a rectangle `a ≤ i ≤ b`, `c ≤ l − i ≤ d` of placements inside one table row, with
one witness. `ShareOK` is what a checker has to know about its lower bound for the share
numerators of one offset; `placementCert_of_block` then certifies every placement of the
rectangle. The profiles are given as functions `pl`, `pr` on positions `0, …, last` that agree
with the row's profiles there: `last` is the last knot of a knot row and the radius of a radius
row, whose profiles are constant from the radius on. -/

/-- The bound `m` for the share numerators at the offset `t` on the rectangle `(a, b, c, d)`:
beyond `d` the partner is outside the overlap; otherwise `m ≤ H + own − partner`, where `own`
is below and `partner` above the profile values `pl`, `pr` (of the band of `t`) that can occur.
`r = 0` stands for a knot row. The conditions are those of `own_minimum` and
`coefficient_bounds` of `verify.py`. -/
def ShareOK (r last : ℕ) (pl pr : ℕ → ℕ) (a b c d : ℕ) (t : ℤ) (m : ℕ) : Prop :=
  if (d : ℤ) < t then m ≤ 32768
  else ∃ own partner : ℕ, m ≤ 16384 + own - partner ∧ own ≤ 16384 ∧
    (r = 0 →
      (∀ x : ℕ, a ≤ x → x ≤ b → x ≤ last → own ≤ pl x) ∧
      (∀ x : ℕ, (c : ℤ) ≤ x + t → (x : ℤ) + t ≤ d → x ≤ last → pl x ≤ partner)) ∧
    (0 < r →
      (∀ x : ℕ, a ≤ x → x ≤ b → x < r → own ≤ pl x) ∧
      (∀ y : ℕ, c ≤ y → y ≤ d → y < r → r ≤ b → own ≤ pr y) ∧
      (r ≤ b → r ≤ d → own ≤ pl r) ∧
      (∀ x : ℕ, (c : ℤ) ≤ x + t → (x : ℤ) + t ≤ d → x < r → pl x ≤ partner) ∧
      (∀ y : ℕ, (a : ℤ) + t ≤ y → (y : ℤ) ≤ b + t → y < r → (r : ℤ) + t ≤ d → pr y ≤ partner) ∧
      ((r : ℤ) + t ≤ d → (r : ℤ) ≤ b + t → pl r ≤ partner))

/-- How a checker's `(r, last)` describe a table row: `r = 0` and the last knot for a knot row,
the radius twice for a radius row. -/
def RowShape (row : Alloc32Row) (r last : ℕ) : Prop :=
  (r = 0 ∧ last = row.hi ∧ ∃ nodes, row.shape = .knots nodes) ∨
    (0 < r ∧ last = r ∧ row.shape = .radius r)

theorem le_alloc32ShareNum_of_shareOK {row : Alloc32Row} (hr : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) {t : ℤ} {pl pr : ℕ → ℕ}
    (hL : ∀ x ≤ last, pl x = (row.profile (alloc32Band t) false x).val)
    (hR : 0 < r → ∀ x ≤ last, pr x = (row.profile (alloc32Band t) true x).val)
    {a b c d m : ℕ} (h : ShareOK r last pl pr a b c d t m)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) (ht : 0 ≤ (i : ℤ) + t) :
    m ≤ alloc32ShareNum l i ((i : ℤ) + t) := by
  unfold ShareOK at h
  split_ifs at h with hdt
  · rw [alloc32ShareNum_of_lt _ (by omega)]
    exact h
  · obtain ⟨own, partner, hm, hown, hk, hrad⟩ := h
    refine hm.trans ?_
    rcases hshape with ⟨r0, hlast, nodes, hs⟩ | ⟨rpos, hlast, hs⟩
    · obtain ⟨k1, k2⟩ := hk r0
      exact le_alloc32ShareNum_block_knots hr hs hown
        (fun x q1 q2 q3 => by rw [← hL x (by omega)]; exact k1 x q1 q2 (by omega))
        (fun x q1 q2 q3 => by rw [← hL x (by omega)]; exact k2 x q1 q2 (by omega))
        hlo hhi ha hb hc hd ht
    · obtain ⟨h1, h2, h3, p1, p2, p3⟩ := hrad rpos
      have h8 := alloc32Rows_radius_dvd hr hs
      exact le_alloc32ShareNum_block_radius hr hs hown
        (fun x q1 q2 q3 => by rw [← hL x (by omega)]; exact h1 x q1 q2 q3)
        (fun y q1 q2 q3 q4 => by rw [← hR rpos y (by omega)]; exact h2 y q1 q2 q3 q4)
        (fun q1 q2 => by
          rw [Alloc32Row.ord_common hs h8 _ false, ← hL r (by omega)]; exact h3 q1 q2)
        (fun x q1 q2 q3 => by rw [← hL x (by omega)]; exact p1 x q1 q2 q3)
        (fun y q1 q2 q3 q4 => by rw [← hR rpos y (by omega)]; exact p2 y q1 q2 q3 q4)
        (fun q1 q2 => by
          rw [Alloc32Row.ord_common hs h8 _ false, ← hL r (by omega)]; exact p3 q1 q2)
        hlo hhi ha hb hc hd ht

/-- **One block certifies its rectangle.** `pl band x`, `pr band x` are the checker's copies of
the row's profiles; the offsets are `t = s − lowN`, `s < cnt`, inside the host for every node of
the block; `Y s` is below the positive part of the witness at the nodes `i + t`, `a ≤ i ≤ b`;
`m s` satisfies `ShareOK`; `Z s` is below `2·6997·K_t·m_s/(1000·D)`; and the final test of
`verify.py` (times `500`) holds. Then every placement of the rectangle in the row has its
`PlacementCert`. -/
theorem placementCert_of_block {row : Alloc32Row} (hr : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) (pl pr : ℕ → ℕ → ℕ)
    (hL : ∀ band < 12, ∀ x ≤ last, pl band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last, pr band x = (row.profile band true x).val)
    {a b c d : ℕ} (bN : ℕ → ℕ) (L lowN cnt : ℕ) (Y Z m : ℕ → ℕ)
    (hlow : lowN ≤ a) (hhigh : b + cnt ≤ 513 + lowN)
    (hY : ∀ s < cnt, ∀ i, a ≤ i → i ≤ b → Y s ≤ xN bN L (i + s - lowN))
    (hm : ∀ s < cnt, ShareOK r last (pl (alloc32Band ((s : ℤ) - lowN)))
      (pr (alloc32Band ((s : ℤ) - lowN))) a b c d ((s : ℤ) - lowN) (m s))
    (hZ : ∀ s < cnt, Z s * (1000 * 282240000) ≤ 2 * 6997 * gridK ((s : ℤ) - lowN) * m s)
    (htest : 27489508681318400000 + 50000000 * penN bN L <
      4000 * 3099999 * 65536 * L + 50000000 * ∑ s ∈ range cnt, (Y s ^ 2 - (Y s - Z s) ^ 2))
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : PlacementCert l (i : ℤ) :=
  placementCert_of_nat bN L lowN cnt Y Z m (by omega) (by omega)
    (fun s hs => hY s hs i ha hb)
    (fun s hs => le_alloc32ShareNum_of_shareOK hr hshape
      (fun x hx => hL _ (alloc32Band_lt _) x hx) (fun rpos x hx => hR rpos _ (alloc32Band_lt _) x hx)
      (hm s hs) hlo hhi ha hb hc hd (by omega))
    hZ htest

/-- The same with the grid inequality in the overlap numbering as conclusion. -/
theorem numberedLower_of_block {row : Alloc32Row} (hr : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) (pl pr : ℕ → ℕ → ℕ)
    (hL : ∀ band < 12, ∀ x ≤ last, pl band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last, pr band x = (row.profile band true x).val)
    {a b c d : ℕ} (bN : ℕ → ℕ) (L lowN cnt : ℕ) (Y Z m : ℕ → ℕ)
    (hlow : lowN ≤ a) (hhigh : b + cnt ≤ 513 + lowN)
    (hY : ∀ s < cnt, ∀ i, a ≤ i → i ≤ b → Y s ≤ xN bN L (i + s - lowN))
    (hm : ∀ s < cnt, ShareOK r last (pl (alloc32Band ((s : ℤ) - lowN)))
      (pr (alloc32Band ((s : ℤ) - lowN))) a b c d ((s : ℤ) - lowN) (m s))
    (hZ : ∀ s < cnt, Z s * (1000 * 282240000) ≤ 2 * 6997 * gridK ((s : ℤ) - lowN) * m s)
    (htest : 27489508681318400000 + 50000000 * penN bN L <
      4000 * 3099999 * 65536 * L + 50000000 * ∑ s ∈ range cnt, (Y s ^ 2 - (Y s - Z s) ^ 2))
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : NumberedLower alloc32 l (i : ℤ) :=
  numberedLower_of_placementCert
    (placementCert_of_block hr hshape pl pr hL hR bN L lowN cnt Y Z m hlow hhigh hY hm hZ htest
      hlo hhi ha hb hc hd)

end ErdosSwarm.Erdos530Gap75
