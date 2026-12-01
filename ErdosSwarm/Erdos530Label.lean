import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Grid labels for Erdős Problem 530

On the retained half of each grid cell, rounding preserves equal pair sums modulo the
number of cells.
-/

namespace ErdosSwarm.Erdos530

/-- A residue is retained when it lies in the first half of its grid cell. -/
def gridRetained {P : ℕ} (m : ℕ) (x : ZMod P) : Prop :=
  Even (2 * m * x.val / P)

/-- The label of a residue is the index of its grid cell, reduced modulo the number of cells. -/
def gridLabel {P : ℕ} (m : ℕ) (x : ZMod P) : ZMod m :=
  (m * x.val / P : ℕ)

private theorem twice_mod_lt_of_even_div {P s : ℕ} (hP : 0 < P)
    (h : Even (2 * s / P)) : 2 * (s % P) < P := by
  have split : 2 * s = 2 * (s % P) + P * (2 * (s / P)) := by
    calc
      2 * s = 2 * (s % P + P * (s / P)) := congrArg (2 * ·) (Nat.mod_add_div s P).symm
      _ = _ := by ring
  rw [split, Nat.add_mul_div_left _ _ hP] at h
  have hr := Nat.mod_lt s hP
  by_contra! hlarge
  have hquot : 2 * (s % P) / P = 1 := by
    apply (Nat.div_eq_iff hP).2
    omega
  rw [hquot] at h
  obtain ⟨k, hk⟩ := h
  omega

private theorem add_div_of_twice_mod_lt {P s t : ℕ} (hP : 0 < P)
    (hs : 2 * (s % P) < P) (ht : 2 * (t % P) < P) :
    (s + t) / P = s / P + t / P := by
  have split : s + t = (s % P + t % P) + P * (s / P + t / P) := by
    calc
      s + t = (s % P + P * (s / P)) + (t % P + P * (t / P)) :=
        congrArg₂ (· + ·) (Nat.mod_add_div s P).symm (Nat.mod_add_div t P).symm
      _ = _ := by ring
  rw [split, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega : s % P + t % P < P),
    zero_add]

/-- On two retained residues, labeling their sum gives the sum of their labels. -/
theorem gridLabel_add {P m : ℕ} [NeZero P] {x y : ZMod P}
    (hx : gridRetained m x) (hy : gridRetained m y) :
    gridLabel m (x + y) = gridLabel m x + gridLabel m y := by
  have hP : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  have hx' : Even (2 * (m * x.val) / P) := by
    simpa only [gridRetained, Nat.mul_assoc] using hx
  have hy' : Even (2 * (m * y.val) / P) := by
    simpa only [gridRetained, Nat.mul_assoc] using hy
  have hdiv := add_div_of_twice_mod_lt hP
    (twice_mod_lt_of_even_div hP hx') (twice_mod_lt_of_even_div hP hy')
  have split : m * x.val + m * y.val =
      m * ((x.val + y.val) % P) + P * (m * ((x.val + y.val) / P)) := by
    calc
      m * x.val + m * y.val = m * (x.val + y.val) := (Nat.mul_add _ _ _).symm
      _ = m * ((x.val + y.val) % P + P * ((x.val + y.val) / P)) :=
        congrArg (m * ·) (Nat.mod_add_div (x.val + y.val) P).symm
      _ = _ := by ring
  rw [split, Nat.add_mul_div_left _ _ hP] at hdiv
  have hcast := congrArg (fun n : ℕ => (n : ZMod m)) hdiv
  simpa [gridLabel, ZMod.val_add] using hcast

/-- The affine grid label preserves equal pair sums of retained integers. -/
theorem gridLabel_freiman {P m : ℕ} [NeZero P] (j e : ZMod P) {a b c d : ℤ}
    (ha : gridRetained m (j * (a : ZMod P) + e))
    (hb : gridRetained m (j * (b : ZMod P) + e))
    (hc : gridRetained m (j * (c : ZMod P) + e))
    (hd : gridRetained m (j * (d : ZMod P) + e))
    (hsum : a + b = c + d) :
    gridLabel m (j * (a : ZMod P) + e) + gridLabel m (j * (b : ZMod P) + e) =
      gridLabel m (j * (c : ZMod P) + e) + gridLabel m (j * (d : ZMod P) + e) := by
  have hcast := congrArg (fun z : ℤ => (z : ZMod P)) hsum
  simp only [Int.cast_add] at hcast
  rw [← gridLabel_add ha hb, ← gridLabel_add hc hd]
  congr 1
  calc
    j * (a : ZMod P) + e + (j * (b : ZMod P) + e) =
        j * ((a : ZMod P) + (b : ZMod P)) + 2 * e := by ring
    _ = j * ((c : ZMod P) + (d : ZMod P)) + 2 * e := by rw [hcast]
    _ = _ := by ring

end ErdosSwarm.Erdos530
