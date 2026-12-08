import ErdosSwarm

/-! # Checking the Erdős–Selfridge bound `f(m²) ≤ 2m` of Erdős Problem 650 -/

/-- The definition of `f` used in the module is the FC one. -/
example (m : ℕ) : _root_.Erdos650.f m = sSup {r | ErdosSwarm.Erdos650.Good m r} := rfl

/-- Every admissible `r` for `m²` is at most `2m`. -/
example {m r : ℕ} (h : ErdosSwarm.Erdos650.Good (m ^ 2) r) : r ≤ 2 * m :=
  ErdosSwarm.Erdos650.Selfridge.le_of_good_sq h

/-- The module theorem. -/
example (m : ℕ) : _root_.Erdos650.f (m ^ 2) ≤ 2 * m := ErdosSwarm.Erdos650.Selfridge.f_sq_le m

/-- The exported theorem, by `type_of%`. -/
example : type_of% @_root_.Erdos650.erdos_650.variants.erdos_selfridge :=
  ErdosSwarm.Results.erdos_650_variants_erdos_selfridge

/-- The same statement written out. -/
example (m : ℕ) : _root_.Erdos650.f (m ^ 2) ≤ 2 * m :=
  ErdosSwarm.Results.erdos_650_variants_erdos_selfridge m

/-- `m = 0`, specialized literally. -/
example : _root_.Erdos650.f (0 ^ 2) ≤ 2 * 0 := ErdosSwarm.Erdos650.Selfridge.f_sq_le 0

/-- `m = 0`: `f 0 = 0`. -/
example : _root_.Erdos650.f 0 = 0 :=
  Nat.le_zero.1 (by simpa using ErdosSwarm.Erdos650.Selfridge.f_sq_le 0)

/-- `m = 3`: `f 9 ≤ 6`, sharper than `f m ≤ m` from `Erdos650Two`. -/
example : _root_.Erdos650.f 9 ≤ 6 := ErdosSwarm.Erdos650.Selfridge.f_sq_le 3

/-- The two moduli facts behind the construction, for `m = 2` (`Q = 4! = 24`, `D = 10`): the four
moduli `24 (10 + 2 j + i) - 1` are `239, 263, 287, 311`, pairwise coprime. -/
example : Nat.Coprime 239 263 ∧ Nat.Coprime 239 287 ∧ Nat.Coprime 239 311 ∧
    Nat.Coprime 263 287 ∧ Nat.Coprime 263 311 ∧ Nat.Coprime 287 311 := by decide

#print axioms ErdosSwarm.Erdos650.Selfridge.f_sq_le
#print axioms ErdosSwarm.Results.erdos_650_variants_erdos_selfridge
