import ErdosSwarm.Erdos530Gap75.GridCheck
import ErdosSwarm.Erdos530Gap75.GridSpec

/-!
# Soundness of `gridCheck75` (brief A3b-3)

`gridCheck75_spec` (`GridCheck.lean`) turns `gridCheck75 … = true` into `BlockOK75` for every
listed block. Here `BlockOK75` is connected with `numberedLower_of_block` (`GridSpec.lean`):
the share numerators `coefS75` of the checker meet `ShareOK` (its range minima `own75` and
maxima `partner75` are bounds for every profile value that can occur), `y75` is below the
positive parts, and `need75 ≤ …` is the final test. The result is
`placementCert_of_gridCheck75`, with `numberedLower_of_gridCheck75`: a successful check gives
`PlacementCert`, hence the grid inequality in the overlap numbering, at every placement of
every listed block, for a table row whose profiles are the packed digits `prof75`.
-/

namespace ErdosSwarm.Erdos530Gap75

open Finset
open ErdosSwarm.Erdos530Gap78 (minR minR_le forceN_eq)

/-- The band index of the checker is the signed band of the offset `t = s − lo`. -/
theorem band75_eq (lo s : ℕ) : band75 lo s = alloc32Band ((s : ℤ) - lo) := by
  rw [alloc32Band_natCast_sub]
  show 2 * ((1 - (12 - ((s - lo) + (lo - s)))) + (1 - (24 - ((s - lo) + (lo - s)))) +
    (1 - (40 - ((s - lo) + (lo - s)))) + (1 - (56 - ((s - lo) + (lo - s)))) +
    (1 - (80 - ((s - lo) + (lo - s))))) + (1 - (1 - (s - lo))) = _
  unfold bandMagN
  split_ifs <;> omega

/-- The kernel of the checker is `gridK` at the offset `t = s − lo`. -/
theorem ker75_eq_gridK (lo s : ℕ) : ker75 ((s - lo) + (lo - s)) = gridK ((s : ℤ) - lo) := by
  rw [gridK_natCast_sub, ker75_eq]
  congr 1
  split_ifs <;> omega

theorem beq_zero_of_pos {r : ℕ} (hr : 0 < r) : Nat.beq r 0 = false := by
  cases r with
  | zero => omega
  | succ n => rfl

/-! ## The range minima and maxima as bounds -/

theorem own75_knots (last stride PL PR a b c d band : ℕ) :
    own75 0 last stride PL PR a b c d band =
      minR (fun q => prof75 PL stride band (clip75 last (a + q))) (b - a + 1) := rfl

theorem partner75_knots (last stride PL PR lo a b c d band s : ℕ) :
    partner75 0 last stride PL PR lo a b c d band s =
      maxR (fun q => prof75 PL stride band (clip75 last (c + lo + q - s))) (d - c + 1) := rfl

/-- The own bound of a radius entry, with its three pieces. -/
theorem own75_radius {r : ℕ} (hr : 0 < r) (last stride PL PR a b c d band : ℕ) :
    ∃ m1 m2 m3 : ℕ,
      own75 r last stride PL PR a b c d band = m1 - (m1 - m2) - (m1 - (m1 - m2) - m3) ∧
      (a < r → m1 = minR (fun q => prof75 PL stride band (clip75 last (a + q))) (b - a + 1)) ∧
      (c < r → m2 = minR (fun q => prof75 PR stride band (clip75 last (c + q))) (d - c + 1)) ∧
      (r ≤ b → r ≤ d → m3 = prof75 PL stride band last) := by
  refine ⟨bif Nat.blt a r then
      minR (fun q => prof75 PL stride band (clip75 last (a + q))) (b - a + 1) else 4294967295,
    bif Nat.blt c r then
      minR (fun q => prof75 PR stride band (clip75 last (c + q))) (d - c + 1) else 4294967295,
    bif Nat.ble r b && Nat.ble r d then prof75 PL stride band last else 4294967295,
    ?_, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · unfold own75
    rw [beq_zero_of_pos hr]
    rfl
  · have e : Nat.blt a r = true := by rw [Nat.blt_eq]; exact h
    rw [e]
    rfl
  · have e : Nat.blt c r = true := by rw [Nat.blt_eq]; exact h
    rw [e]
    rfl
  · have e1 : Nat.ble r b = true := by rw [Nat.ble_eq]; exact h1
    have e2 : Nat.ble r d = true := by rw [Nat.ble_eq]; exact h2
    rw [e1, e2]
    rfl

/-- The partner bound of a radius entry, with its three pieces. -/
theorem partner75_radius {r : ℕ} (hr : 0 < r) (last stride PL PR lo a b c d band s : ℕ) :
    ∃ lm rm : ℕ,
      (¬ r + s ≤ c + lo → lm =
        maxR (fun q => prof75 PL stride band (clip75 last (c + lo + q - s))) (d - c + 1)) ∧
      (a + s < r + lo → rm =
        maxR (fun q => prof75 PR stride band (clip75 last (a + s + q - lo))) (b - a + 1)) ∧
      lm + (rm - lm) ≤ partner75 r last stride PL PR lo a b c d band s ∧
      (r + s ≤ d + lo → r + lo ≤ b + s →
        prof75 PL stride band last ≤ partner75 r last stride PL PR lo a b c d band s) := by
  refine ⟨bif Nat.ble (r + s) (c + lo) then 0 else
      maxR (fun q => prof75 PL stride band (clip75 last (c + lo + q - s))) (d - c + 1),
    bif Nat.ble (r + s) (c + lo) || Nat.blt (a + s) (r + lo) then
      maxR (fun q => prof75 PR stride band (clip75 last (a + s + q - lo))) (b - a + 1) else 0,
    fun h => ?_, fun h => ?_, ?_, fun h1 h2 => ?_⟩
  · have e : Nat.ble (r + s) (c + lo) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [e]
    rfl
  · have e : Nat.blt (a + s) (r + lo) = true := by rw [Nat.blt_eq]; exact h
    rw [e, Bool.or_true]
    rfl
  · unfold partner75
    rw [beq_zero_of_pos hr]
    simp only [cond_false, forceN_eq]
    cases (Nat.ble (Nat.add r s) (Nat.add d lo) && Nat.ble (Nat.add r lo) (Nat.add b s))
    · exact le_rfl
    · exact Nat.le_add_right _ _
  · unfold partner75
    rw [beq_zero_of_pos hr]
    simp only [cond_false, forceN_eq]
    have e1 : Nat.ble (Nat.add r s) (Nat.add d lo) = true := by rw [Nat.ble_eq]; exact h1
    have e2 : Nat.ble (Nat.add r lo) (Nat.add b s) = true := by rw [Nat.ble_eq]; exact h2
    rw [e1, e2]
    simp only [Bool.and_self, cond_true, Nat.add_eq, Nat.sub_eq]
    omega

/-! ## The share numerators of the checker -/

/-- **The checker's share numerators meet `ShareOK`.** The profiles are the packed digits
`prof75` in the band of the offset; their values on `0, …, last` are at most `H = 16384`. -/
theorem shareOK_coefS75 {r last : ℕ} (hlast : 0 < r → last = r) (PL PR : ℕ) {a b c d : ℕ}
    (hab : a ≤ b) (hcd : c ≤ d) (s : ℕ)
    (hLle : ∀ x ≤ last, prof75 PL (last + 1) (band75 (lo75 a) s) x ≤ 16384)
    (hRle : 0 < r → ∀ x ≤ last, prof75 PR (last + 1) (band75 (lo75 a) s) x ≤ 16384) :
    ShareOK r last (prof75 PL (last + 1) (band75 (lo75 a) s))
      (prof75 PR (last + 1) (band75 (lo75 a) s)) a b c d ((s : ℤ) - (lo75 a : ℕ))
      (coefS75 r last PL PR a b c d s) := by
  unfold ShareOK coefS75
  by_cases hds : d + lo75 a < s
  · rw [if_pos (by omega), if_pos hds]
  rw [if_neg (by omega), if_neg hds]
  refine ⟨own75 r last (last + 1) PL PR a b c d (band75 (lo75 a) s),
    partner75 r last (last + 1) PL PR (lo75 a) a b c d (band75 (lo75 a) s) s, le_rfl, ?_, ?_, ?_⟩
  · -- the own bound is at most `H`: it is below some value that is read
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [own75_knots]
      refine (minR_le _ (k := 0) (by omega)).trans ?_
      exact hLle _ (by rw [clip75_eq]; omega)
    · obtain ⟨m1, m2, m3, e, h1, h2, h3⟩ :=
        own75_radius hr last (last + 1) PL PR a b c d (band75 (lo75 a) s)
      rw [e]
      by_cases ha : a < r
      · have := (minR_le (fun q => prof75 PL (last + 1) (band75 (lo75 a) s)
          (clip75 last (a + q))) (n := b - a + 1) (k := 0) (by omega)).trans
          (hLle _ (by rw [clip75_eq]; omega))
        rw [← h1 ha] at this
        omega
      · by_cases hc : c < r
        · have := (minR_le (fun q => prof75 PR (last + 1) (band75 (lo75 a) s)
            (clip75 last (c + q))) (n := d - c + 1) (k := 0) (by omega)).trans
            (hRle hr _ (by rw [clip75_eq]; omega))
          rw [← h2 hc] at this
          omega
        · have := hLle last le_rfl
          rw [← h3 (by omega) (by omega)] at this
          omega
  · -- a knot entry
    rintro rfl
    rw [own75_knots, partner75_knots]
    refine ⟨fun x hax hxb hxl => ?_, fun x hcx hxd hxl => ?_⟩
    · have := minR_le (fun q => prof75 PL (last + 1) (band75 (lo75 a) s)
        (clip75 last (a + q))) (n := b - a + 1) (k := x - a) (by omega)
      rw [show a + (x - a) = x by omega, clip75_eq, min_eq_left hxl] at this
      exact this
    · have := le_maxR (fun q => prof75 PL (last + 1) (band75 (lo75 a) s)
        (clip75 last (c + lo75 a + q - s))) (n := d - c + 1) (k := x + s - lo75 a - c)
        (by omega)
      rw [show c + lo75 a + (x + s - lo75 a - c) - s = x by omega, clip75_eq,
        min_eq_left hxl] at this
      exact this
  · -- a radius entry
    intro hr
    obtain rfl := hlast hr
    obtain ⟨m1, m2, m3, e, h1, h2, h3⟩ :=
      own75_radius hr last (last + 1) PL PR a b c d (band75 (lo75 a) s)
    obtain ⟨lm, rm, hlm, hrm, hp, hcommon⟩ :=
      partner75_radius hr last (last + 1) PL PR (lo75 a) a b c d (band75 (lo75 a) s) s
    rw [e]
    refine ⟨fun x hax hxb hxr => ?_, fun y hcy hyd hyr _ => ?_, fun hrb hrd => ?_,
      fun x hcx hxd hxr => ?_, fun y hay hyb hyr _ => ?_, fun h1' h2' => ?_⟩
    · have := minR_le (fun q => prof75 PL (last + 1) (band75 (lo75 a) s)
        (clip75 last (a + q))) (n := b - a + 1) (k := x - a) (by omega)
      rw [show a + (x - a) = x by omega, clip75_eq, min_eq_left (by omega),
        ← h1 (by omega)] at this
      omega
    · have := minR_le (fun q => prof75 PR (last + 1) (band75 (lo75 a) s)
        (clip75 last (c + q))) (n := d - c + 1) (k := y - c) (by omega)
      rw [show c + (y - c) = y by omega, clip75_eq, min_eq_left (by omega),
        ← h2 (by omega)] at this
      omega
    · have := h3 hrb hrd
      omega
    · have := le_maxR (fun q => prof75 PL (last + 1) (band75 (lo75 a) s)
        (clip75 last (c + lo75 a + q - s))) (n := d - c + 1) (k := x + s - lo75 a - c)
        (by omega)
      rw [show c + lo75 a + (x + s - lo75 a - c) - s = x by omega, clip75_eq,
        min_eq_left (by omega), ← hlm (by omega)] at this
      omega
    · have := le_maxR (fun q => prof75 PR (last + 1) (band75 (lo75 a) s)
        (clip75 last (a + s + q - lo75 a))) (n := b - a + 1) (k := y + lo75 a - a - s)
        (by omega)
      rw [show a + s + (y + lo75 a - a - s) - lo75 a = y by omega, clip75_eq,
        min_eq_left (by omega), ← hrm (by omega)] at this
      omega
    · exact hcommon (by omega) (by omega)

/-! ## From the checker to the grid inequality -/

/-- **A block that passes the test certifies its rectangle.** `row` is the table row of the
entry, `(r, last)` its shape, and the packed profiles `PL`, `PR` agree with the row's profiles
on `0, …, last` in the twelve bands. -/
theorem placementCert_of_blockOK75 {row : Alloc32Row} (hrow : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) {PL PR : ℕ}
    (hL : ∀ band < 12, ∀ x ≤ last,
      prof75 PL (last + 1) band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last,
      prof75 PR (last + 1) band x = (row.profile band true x).val)
    {Bn L a b c d : ℕ} (h : BlockOK75 r last PL PR Bn L a b c d)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : PlacementCert l (i : ℤ) := by
  obtain ⟨hab, hb512, hcd, -, -, -, htest⟩ := h
  have hlo75 := lo75_eq a
  have hcnt := cnt75_eq a b
  have hlast : 0 < r → last = r := by
    intro hr
    rcases hshape with ⟨r0, -, -⟩ | ⟨-, hl, -⟩
    · omega
    · exact hl
  refine placementCert_of_block hrow hshape (prof75 PL (last + 1)) (prof75 PR (last + 1)) hL hR
    (mass75 Bn) L (lo75 a) (cnt75 a b) (y75 Bn L a b) (zS75 r last PL PR a b c d)
    (coefS75 r last PL PR a b c d) (by omega) (by omega) (fun s _ j haj hjb => ?_)
    (fun s _ => ?_) (fun s _ => ?_) ?_ hlo hhi ha hb hc hd
  · have := y75_le Bn L s haj hjb
    rw [show j - lo75 a + s = j + s - lo75 a by omega] at this
    exact this
  · rw [← band75_eq]
    refine shareOK_coefS75 hlast PL PR hab hcd s (fun x hx => ?_) (fun hr x hx => ?_)
    · rw [hL _ (band75_lt _ _) x hx]
      exact Nat.le_of_lt_succ (row.profile _ false x).isLt
    · rw [hR hr _ (band75_lt _ _) x hx]
      exact Nat.le_of_lt_succ (row.profile _ true x).isLt
  · rw [← ker75_eq_gridK]
    unfold zS75
    calc 13994 * ker75 (s - lo75 a + (lo75 a - s)) * coefS75 r last PL PR a b c d s /
          282240000000 * (1000 * 282240000) ≤
          13994 * ker75 (s - lo75 a + (lo75 a - s)) * coefS75 r last PL PR a b c d s :=
        Nat.div_mul_le_self _ _
      _ = _ := by ring
  · unfold need75 at htest
    have e : penN (mass75 Bn) L = pen75 Bn L := rfl
    rw [e]
    omega

/-- The same with the grid inequality in the overlap numbering as conclusion. -/
theorem numberedLower_of_blockOK75 {row : Alloc32Row} (hrow : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) {PL PR : ℕ}
    (hL : ∀ band < 12, ∀ x ≤ last,
      prof75 PL (last + 1) band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last,
      prof75 PR (last + 1) band x = (row.profile band true x).val)
    {Bn L a b c d : ℕ} (h : BlockOK75 r last PL PR Bn L a b c d)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : NumberedLower alloc32 l (i : ℤ) :=
  numberedLower_of_placementCert
    (placementCert_of_blockOK75 hrow hshape hL hR h hlo hhi ha hb hc hd)

/-- **Soundness of `gridCheck75`.** If the check of an entry succeeds, every placement `(l, i)`
of every listed block `(a, b, c, d, w)` — `a ≤ i ≤ b`, `c ≤ l − i ≤ d`, `l` in the overlap
interval of the table row — has its `PlacementCert`. -/
theorem placementCert_of_gridCheck75 {row : Alloc32Row} (hrow : row ∈ alloc32Rows)
    {r last : ℕ} (hshape : RowShape row r last) {PL PR : ℕ}
    (hL : ∀ band < 12, ∀ x ≤ last,
      prof75 PL (last + 1) band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last,
      prof75 PR (last + 1) band x = (row.profile band true x).val)
    {ws : List (ℕ × ℕ)} {blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcheck : gridCheck75 r last PL PR ws blocks = true)
    {a b c d w : ℕ} (hmem : (a, b, c, d, w) ∈ blocks)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : PlacementCert l (i : ℤ) := by
  obtain ⟨Bn, L, -, hok⟩ := gridCheck75_spec hcheck hmem
  exact placementCert_of_blockOK75 hrow hshape hL hR hok hlo hhi ha hb hc hd

/-- Hence the grid inequality in the overlap numbering holds at these placements. -/
theorem numberedLower_of_gridCheck75 {row : Alloc32Row} (hrow : row ∈ alloc32Rows) {r last : ℕ}
    (hshape : RowShape row r last) {PL PR : ℕ}
    (hL : ∀ band < 12, ∀ x ≤ last,
      prof75 PL (last + 1) band x = (row.profile band false x).val)
    (hR : 0 < r → ∀ band < 12, ∀ x ≤ last,
      prof75 PR (last + 1) band x = (row.profile band true x).val)
    {ws : List (ℕ × ℕ)} {blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcheck : gridCheck75 r last PL PR ws blocks = true)
    {a b c d w : ℕ} (hmem : (a, b, c, d, w) ∈ blocks)
    {l i : ℕ} (hlo : row.lo ≤ l) (hhi : l ≤ row.hi) (ha : a ≤ i) (hb : i ≤ b)
    (hc : c + i ≤ l) (hd : l ≤ i + d) : NumberedLower alloc32 l (i : ℤ) :=
  numberedLower_of_placementCert
    (placementCert_of_gridCheck75 hrow hshape hL hR hcheck hmem hlo hhi ha hb hc hd)

/-- `gridLower_of_numbered` on natural indices, the form in which the checked placements
arrive: the grid inequality in the overlap numbering at every `i ≤ l ≤ 512`. -/
theorem gridLower_of_numbered_nat {P : Allocation}
    (h : ∀ l i : ℕ, i ≤ l → l ≤ 512 → NumberedLower P (l : ℤ) (i : ℤ)) : GridLower P := by
  refine gridLower_of_numbered fun l hl i hi => ?_
  rw [mem_Icc] at hl hi
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hl.1
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi.1
  exact h n m (by exact_mod_cast hi.2) (by exact_mod_cast hl.2)

end ErdosSwarm.Erdos530Gap75
