import FormalConjectures.ErdosProblems.«674»

/-!
# Erdős Problem 674: solutions of `x^x y^y = z^z`

FC's `Erdos674.solutionSet` is the set of `(x, y, z)` with `x, y, z > 1` and `x^x y^y = z^z`.
Both `research solved` statements of FC 674.lean follow from Ko's family [Ko40]. For `n ≥ 2` put
`t = 2^n`, `a = t - 1`, `c = t - n - 1`, `A = 2 t c` and
`x = 2^(A + 2n) a^(2a)`, `y = 2^A a^(2a + 2)`, `z = 2^(A + n + 1) a^(2a + 1)`.

With `K = 2^A a^(2a)` these are `x = K t²`, `y = K a²`, `z = 2 K t a`, and the exponents of `2`
and of `a` on both sides agree:
`(A + 2n) x + A y = (A + n + 1) z` and `2a x + (2a + 2) y = (2a + 1) z`
(polynomial identities once `t = c + n + 1`, `a = c + n`). For `n = 2` this is
`x = 2^12 3^6`, `y = 2^8 3^8`, `z = 2^11 3^7`. Since `z ≥ 2^(n + 1)`, the family is unbounded,
so the solution set is infinite.
-/

namespace ErdosSwarm.Erdos674

open _root_.Erdos674

/-- If `x = P^e₁ Q^f₁`, `y = P^e₂ Q^f₂`, `z = P^e₃ Q^f₃` and the exponents of `P` and of `Q`
balance, then `x^x y^y = z^z`. -/
theorem pow_self_mul_pow_self {P Q x y z e₁ e₂ e₃ f₁ f₂ f₃ : ℕ}
    (hx : x = P ^ e₁ * Q ^ f₁) (hy : y = P ^ e₂ * Q ^ f₂) (hz : z = P ^ e₃ * Q ^ f₃)
    (he : e₁ * x + e₂ * y = e₃ * z) (hf : f₁ * x + f₂ * y = f₃ * z) :
    x ^ x * y ^ y = z ^ z := by
  have key : ∀ {w e f : ℕ}, w = P ^ e * Q ^ f → w ^ w = P ^ (e * w) * Q ^ (f * w) := by
    intro w e f hw
    calc w ^ w = (P ^ e * Q ^ f) ^ w := by rw [← hw]
      _ = P ^ (e * w) * Q ^ (f * w) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [key hx, key hy, key hz, ← he, ← hf, pow_add, pow_add]
  ring

/-- The first coordinate of Ko's family with parameters `c, n` (`2^n = c + n + 1`). -/
def kx (c n : ℕ) : ℕ := 2 ^ (2 * (c + n + 1) * c + 2 * n) * (c + n) ^ (2 * (c + n))

/-- The second coordinate of Ko's family. -/
def ky (c n : ℕ) : ℕ := 2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n) + 2)

/-- The third coordinate of Ko's family. -/
def kz (c n : ℕ) : ℕ := 2 ^ (2 * (c + n + 1) * c + n + 1) * (c + n) ^ (2 * (c + n) + 1)

/-- Ko's identity: if `2^n = c + n + 1`, then `kx^kx · ky^ky = kz^kz`. -/
theorem ko_identity {c n : ℕ} (h : 2 ^ n = c + n + 1) :
    kx c n ^ kx c n * ky c n ^ ky c n = kz c n ^ kz c n := by
  have hx : kx c n = 2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n)) * (c + n + 1) ^ 2 := by
    unfold kx
    rw [pow_add (2 : ℕ) _ (2 * n), pow_mul' (2 : ℕ) 2 n, h]
    ring
  have hy : ky c n = 2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n)) * (c + n) ^ 2 := by
    unfold ky
    rw [pow_add (c + n) (2 * (c + n)) 2]
    ring
  have hz : kz c n =
      2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n)) * (2 * (c + n + 1) * (c + n)) := by
    unfold kz
    rw [pow_add (2 : ℕ) _ 1, pow_add (2 : ℕ) _ n, h, pow_add (c + n) (2 * (c + n)) 1]
    ring
  refine pow_self_mul_pow_self (P := 2) (Q := c + n)
    (e₁ := 2 * (c + n + 1) * c + 2 * n) (f₁ := 2 * (c + n))
    (e₂ := 2 * (c + n + 1) * c) (f₂ := 2 * (c + n) + 2)
    (e₃ := 2 * (c + n + 1) * c + n + 1) (f₃ := 2 * (c + n) + 1) rfl rfl rfl ?_ ?_
  · rw [hx, hy, hz]
    generalize 2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n)) = K
    ring
  · rw [hx, hy, hz]
    generalize 2 ^ (2 * (c + n + 1) * c) * (c + n) ^ (2 * (c + n)) = K
    ring

/-- Ko's triple for `n` (with `c = 2^n - n - 1`). -/
def ko (n : ℕ) : ℕ × ℕ × ℕ := (kx (2 ^ n - n - 1) n, ky (2 ^ n - n - 1) n, kz (2 ^ n - n - 1) n)

theorem two_pow_eq (n : ℕ) : 2 ^ n = (2 ^ n - n - 1) + n + 1 := by
  have := Nat.lt_two_pow_self (n := n)
  omega

/-- For `n ≥ 2`, Ko's triple is a solution with `x, y, z > 1`. -/
theorem ko_mem {n : ℕ} (hn : 2 ≤ n) : ko n ∈ solutionSet := by
  set c := 2 ^ n - n - 1
  have ha : 2 ≤ c + n := by omega
  have hapos : 0 < c + n := by omega
  refine ⟨?_, ?_, ?_, ko_identity (two_pow_eq n)⟩
  · show 1 < kx c n
    unfold kx
    have h1 : 1 < 2 ^ (2 * (c + n + 1) * c + 2 * n) := Nat.one_lt_two_pow (by omega)
    have h2 : 0 < (c + n) ^ (2 * (c + n)) := pow_pos hapos _
    nlinarith
  · show 1 < ky c n
    unfold ky
    have h1 : 0 < 2 ^ (2 * (c + n + 1) * c) := Nat.two_pow_pos _
    have h2 : 1 < (c + n) ^ (2 * (c + n) + 2) := Nat.one_lt_pow (by omega) (by omega)
    nlinarith
  · show 1 < kz c n
    unfold kz
    have h1 : 1 < 2 ^ (2 * (c + n + 1) * c + n + 1) := Nat.one_lt_two_pow (by omega)
    have h2 : 0 < (c + n) ^ (2 * (c + n) + 1) := pow_pos hapos _
    nlinarith

/-- For `n ≥ 1`, the third coordinate of Ko's triple exceeds `n`. -/
theorem lt_ko_z {n : ℕ} (hn : 1 ≤ n) : n < (ko n).2.2 := by
  show n < kz (2 ^ n - n - 1) n
  unfold kz
  set c := 2 ^ n - n - 1
  have h1 : n < 2 ^ (2 * (c + n + 1) * c + n + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 0 < (c + n) ^ (2 * (c + n) + 1) := pow_pos (by omega) _
  nlinarith

/-- The example from FC's docstring: `(2^12 3^6, 2^8 3^8, 2^11 3^7)` is a solution. -/
theorem example_mem : (2 ^ 12 * 3 ^ 6, 2 ^ 8 * 3 ^ 8, 2 ^ 11 * 3 ^ 7) ∈ solutionSet := by
  have e : ko 2 = (2 ^ 12 * 3 ^ 6, 2 ^ 8 * 3 ^ 8, 2 ^ 11 * 3 ^ 7) := by decide
  exact e ▸ ko_mem le_rfl

/-- Erdős #674, `variants.infinite`: there are infinitely many solutions. -/
theorem solutionSet_infinite : solutionSet.Infinite := by
  intro hfin
  obtain ⟨⟨X, Y, Z⟩, hb⟩ := hfin.bddAbove
  have hmem := ko_mem (n := Z + 2) (by omega)
  have hle : (ko (Z + 2)).2.2 ≤ Z := (hb hmem).2.2
  have := lt_ko_z (n := Z + 2) (by omega)
  omega

/-- Erdős #674: there is a solution with `x, y, z > 1`. -/
theorem solutionSet_nonempty : solutionSet.Nonempty := ⟨_, example_mem⟩

end ErdosSwarm.Erdos674
