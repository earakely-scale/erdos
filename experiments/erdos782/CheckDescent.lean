import ErdosSwarm

/-!
# Check: Erdős #782, the descent (`ErdosSwarm.Erdos782Descent`)

Run from the repository root:
`lake env lean -DwarningAsError=true experiments/erdos782/CheckDescent.lean`
-/

namespace ErdosSwarm.Erdos782

-- The two quartics.
example (x y : ℤ) : F x y = x ^ 4 - x ^ 2 * y ^ 2 + y ^ 4 := rfl
example (p q : ℤ) : G p q = p ^ 4 + 14 * p ^ 2 * q ^ 2 + q ^ 4 := rfl

-- Part 1: no nontrivial `G = □` or `F = □`.
example : ∀ p q e : ℤ, 0 < p → 0 < q → IsCoprime p q → Odd (p + q) → 0 ≤ e →
    G p q = e ^ 2 → False :=
  fun _ _ _ hp hq hpq hodd he h => no_G hp hq hpq hodd he h

example : ∀ x y e : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≠ y → 0 ≤ e →
    F x y = e ^ 2 → False :=
  fun _ _ _ hx hy hxy hne he h => no_F hx hy hxy hne he h

-- Lemma K.
example : ∀ β γ x : ℤ, 0 < β → 0 < γ → IsCoprime β γ →
    (γ ^ 2 - β ^ 2) * (γ ^ 2 + 3 * β ^ 2) = x ^ 2 → β = γ :=
  fun _ _ _ hβ hγ hβγ h => lemmaK hβ hγ hβγ h

-- Part 2: the `(u, v)` descent, and the `DescentStep` form of `Erdos782FourSquaresAP`.
example : ∀ N : ℕ, ∀ u v M : ℤ, 0 < u → v ≠ 0 → IsCoprime u v →
    u ^ 2 + v ^ 2 = (N : ℤ) ^ 2 → u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False := pap

example : ∀ u v N M : ℤ, 0 < u → 0 < v → IsCoprime u v →
    u ^ 2 + v ^ 2 = N ^ 2 → u ^ 2 + 4 * u * v + v ^ 2 = M ^ 2 → False := descentStep

-- It is cc-amber-ibis's `DescentStep`, which gives FC's `variants.no_four_term_ap`.
example : Erdos782FourSquaresAP.DescentStep := descentStep

example : type_of% @_root_.Erdos782.erdos_782.variants.no_four_term_ap :=
  Erdos782FourSquaresAP.erdos_782_no_four_term_ap_of_descentStep descentStep

-- The hypotheses are needed. `v ≠ 0`: `(u, v) = (1, 0)` makes both forms squares.
example : IsCoprime (1 : ℤ) 0 ∧ (1 : ℤ) ^ 2 + 0 ^ 2 = 1 ^ 2 ∧
    (1 : ℤ) ^ 2 + 4 * 1 * 0 + 0 ^ 2 = 1 ^ 2 :=
  ⟨isCoprime_one_left, by norm_num, by norm_num⟩

-- `x ≠ y` in `no_F`: `F 1 1 = 1²`. `p + q` odd in `no_G`: `G 1 1 = 16 = 4²`.
example : F 1 1 = 1 ^ 2 := by norm_num [F]
example : G 1 1 = 4 ^ 2 := by norm_num [G]

-- Lemma K's equality case `β = γ = 1`: `(1 − 1)(1 + 3) = 0²`.
example : ((1 : ℤ) ^ 2 - 1 ^ 2) * (1 ^ 2 + 3 * 1 ^ 2) = 0 ^ 2 := by norm_num

/-- info: 'ErdosSwarm.Erdos782.no_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_G

/-- info: 'ErdosSwarm.Erdos782.no_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms no_F

/-- info: 'ErdosSwarm.Erdos782.lemmaK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lemmaK

/-- info: 'ErdosSwarm.Erdos782.pap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pap

/--
info: 'ErdosSwarm.Erdos782.descentStep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms descentStep

end ErdosSwarm.Erdos782
