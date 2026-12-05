import ErdosSwarm.Erdos530Gap75.Alloc32Profile
import ErdosSwarm.Erdos530Gap78.GridCheck

/-! # Exact packed profiles for the 74/75 numerical checker -/

namespace ErdosSwarm.Erdos530Gap75.GridData75

open ErdosSwarm.Erdos530Gap78 (dig16)

def profileRadius (row : Alloc32Row) : ℕ :=
  match row.shape with
  | .knots _ => 0
  | .radius r => r

def profileLast (row : Alloc32Row) : ℕ :=
  match row.shape with
  | .knots _ => row.hi
  | .radius r => r

/-- The signed band selects a run of `last + 1` consecutive 16-bit ordinates. -/
def profileMatches (row : Alloc32Row) (right : Bool) (packed : ℕ) : Bool :=
  let stride := profileLast row + 1
  (List.range 12).all fun band =>
    (List.range stride).all fun x =>
      dig16 packed (band * stride + x) == (row.profile band right x).val

theorem profileMatches_spec {row : Alloc32Row} {right : Bool} {packed band x : ℕ}
    (h : profileMatches row right packed = true) (hb : band < 12) (hx : x ≤ profileLast row) :
    dig16 packed (band * (profileLast row + 1) + x) = (row.profile band right x).val := by
  simp only [profileMatches, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h band hb x (by omega)

/-- A knot row uses its left profile. A radius row carries both endpoint profiles. -/
structure Profiles (row : Alloc32Row) where
  left : ℕ
  right : ℕ
  checkLeft : profileMatches row false left = true
  checkRight : match row.shape with
    | .knots _ => right = 0
    | .radius _ => profileMatches row true right = true

theorem Profiles.left_eq {row : Alloc32Row} (p : Profiles row) {band x : ℕ}
    (hb : band < 12) (hx : x ≤ profileLast row) :
    dig16 p.left (band * (profileLast row + 1) + x) = (row.profile band false x).val :=
  profileMatches_spec p.checkLeft hb hx

theorem Profiles.right_eq {row : Alloc32Row} (p : Profiles row) {r band x : ℕ}
    (hr : row.shape = .radius r) (hb : band < 12) (hx : x ≤ profileLast row) :
    dig16 p.right (band * (profileLast row + 1) + x) = (row.profile band true x).val := by
  have h := p.checkRight
  rw [hr] at h
  exact profileMatches_spec h hb hx

theorem Profiles.right_zero {row : Alloc32Row} (p : Profiles row) {knots : List ℕ}
    (hk : row.shape = .knots knots) : p.right = 0 := by
  have h := p.checkRight
  rwa [hk] at h

end ErdosSwarm.Erdos530Gap75.GridData75
