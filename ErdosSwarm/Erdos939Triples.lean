import FormalConjectures.ErdosProblems.«939»

/-!
# Erdős Problem 939: infinitely many coprime triples of `3`-full numbers

We prove `Erdos939.erdos_939.variants.triples`: there are infinitely many triples `(a, b, c)` of
jointly coprime `3`-full numbers with `0 < a`, `0 < b` and `a + b = c` (Nitaj 1995).

The proof uses the polynomial identity
`a (3a + 2d)³ + (2a + d) d³ = (a + d) (3a + d)³`.
A `3`-full number times a cube is `3`-full. So a triple `a + (a + d) = 2a + d` of `3`-full numbers
gives a new one, `a (3a + 2d)³ + (2a + d) d³ = (a + d) (3a + d)³`, with a larger sum. The new
summands are coprime when `a` and `a + d` are coprime and `3 ∤ d`, and `3 ∤ d` is inherited
(computation in `ZMod 3`). The iteration starts at Nitaj's example
`2³ · 3⁵ · 73³ + 271³ = 919³`.
-/

namespace ErdosSwarm.Erdos939

open Nat

/-- A cube is `3`-full. -/
theorem three_full_cube (x : ℕ) : (3 : ℕ).Full (x ^ 3) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hdvd) 3

/-- A product of `k`-full numbers is `k`-full. -/
theorem full_mul_full {k a b : ℕ} (ha : k.Full a) (hb : k.Full b) : k.Full (a * b) := by
  intro p hp
  obtain ⟨hp, hdiv, hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hp.dvd_mul.mp hdiv with h | h
  · have hn : a ≠ 0 := fun he => hne (by simp [he])
    exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)) b
  · have hn : b ≠ 0 := fun he => hne (by simp [he])
    exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩)) a

/-- The invariant of the iteration: `a`, `b` positive and coprime, `a`, `b`, `a + b` all
`3`-full, and `a ≢ b (mod 3)`. -/
def NitajPair (a b : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ (3 : ℕ).Full a ∧ (3 : ℕ).Full b ∧ (3 : ℕ).Full (a + b) ∧
    (a : ZMod 3) ≠ b

theorem NitajPair.symm {a b : ℕ} (h : NitajPair a b) : NitajPair b a := by
  obtain ⟨ha, hb, hab, fa, fb, fs, h3⟩ := h
  exact ⟨hb, ha, hab.symm, fb, fa, by rwa [Nat.add_comm], Ne.symm h3⟩

/-- The identity behind the iteration. -/
theorem step_identity (a d : ℕ) :
    a * (3 * a + 2 * d) ^ 3 + (2 * a + d) * d ^ 3 = (a + d) * (3 * a + d) ^ 3 := by
  ring

private theorem not_prime_dvd_both {p a d : ℕ} (hp : p.Prime) (hcop : Nat.Coprime a (a + d))
    (ha : p ∣ a) (hd : p ∣ d) : False :=
  hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
    (Nat.Coprime.coprime_dvd_left ha hcop) (dvd_add ha hd))

/-- One step of the iteration, for `b = a + d`. -/
theorem nitajPair_step {a d : ℕ} (h : NitajPair a (a + d)) :
    NitajPair (a * (3 * a + 2 * d) ^ 3) ((2 * a + d) * d ^ 3) := by
  obtain ⟨ha, -, hcop, fa, fb, fs, h3⟩ := h
  have h3d : ¬ 3 ∣ d := by
    intro hd
    apply h3
    obtain ⟨k, rfl⟩ := hd
    push_cast
    rw [show (3 : ZMod 3) = 0 from rfl]
    ring
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact h3d (dvd_zero 3))
  refine ⟨by positivity, by positivity, ?_, full_mul_full fa (three_full_cube _),
    full_mul_full ?_ (three_full_cube _), ?_, ?_⟩
  · apply Nat.coprime_of_dvd
    intro p hp h1 h2
    have hboth := not_prime_dvd_both hp hcop
    rcases (Nat.Prime.dvd_mul hp).mp h1 with hpa | hpx
    · -- `p ∣ a`
      rcases (Nat.Prime.dvd_mul hp).mp h2 with hpy | hpd
      · exact hboth hpa ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpa 2)).mp hpy)
      · exact hboth hpa (hp.dvd_of_dvd_pow hpd)
    · have hpx := hp.dvd_of_dvd_pow hpx
      rcases (Nat.Prime.dvd_mul hp).mp h2 with hpy | hpd
      · -- `p ∣ 3a + 2d` and `p ∣ 2a + d`, so `p ∣ a` and `p ∣ d`
        have hpa : p ∣ a := by
          have h2y : p ∣ 2 * (2 * a + d) := dvd_mul_of_dvd_right hpy 2
          rw [show 2 * (2 * a + d) = (3 * a + 2 * d) + a by ring] at h2y
          exact (Nat.dvd_add_right hpx).mp h2y
        exact hboth hpa ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpa 2)).mp hpy)
      · -- `p ∣ 3a + 2d` and `p ∣ d`, so `p ∣ 3a`
        have hpd := hp.dvd_of_dvd_pow hpd
        have h3a : p ∣ 3 * a :=
          (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd 2)).mp hpx
        rcases (Nat.Prime.dvd_mul hp).mp h3a with hp3 | hpa
        · have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
          exact h3d (this ▸ hpd)
        · exact hboth hpa hpd
  · rwa [show 2 * a + d = a + (a + d) by ring]
  · rw [step_identity]
    exact full_mul_full fb (three_full_cube _)
  · have hd3 : (d : ZMod 3) ≠ 0 := by
      intro h0
      exact h3d ((ZMod.natCast_eq_zero_iff d 3).mp h0)
    push_cast
    clear h3 hcop fa fb fs ha hd h3d
    generalize (a : ZMod 3) = x at *
    generalize (d : ZMod 3) = y at *
    revert x y
    decide

/-- From any Nitaj pair we get a Nitaj pair with a larger sum. -/
theorem exists_nitajPair_gt {a b : ℕ} (h : NitajPair a b) :
    ∃ a' b', NitajPair a' b' ∧ a + b < a' + b' := by
  have hne : a ≠ b := fun he => h.2.2.2.2.2.2 (by rw [he])
  have key : ∀ a b, NitajPair a b → a < b → ∃ a' b', NitajPair a' b' ∧ a + b < a' + b' := by
    intro a b h hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨_, _, nitajPair_step (d := d + 1) h, ?_⟩
    rw [step_identity]
    have h1 : 1 ≤ (3 * a + (d + 1)) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ≤ (3 * a + (d + 1)) ^ 3 := by
      calc 2 ≤ (3 * a + (d + 1)) ^ 1 := by
            rcases Nat.eq_zero_or_pos a with rfl | ha
            · exact absurd h.1 (lt_irrefl 0)
            · rw [pow_one]; omega
        _ ≤ (3 * a + (d + 1)) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have := Nat.mul_le_mul_left (a + (d + 1)) h2
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key a b h hlt
  · obtain ⟨a', b', h', hs⟩ := key b a h.symm hgt
    exact ⟨a', b', h', by omega⟩

/-- Nitaj's example `2³ · 3⁵ · 73³ + 271³ = 919³` is a Nitaj pair. -/
theorem nitajPair_example : NitajPair (2 ^ 3 * 3 ^ 5 * 73 ^ 3) (271 ^ 3) := by
  have h35 : (3 : ℕ).Full (3 ^ 5) := by
    rw [show (3 : ℕ) ^ 5 = 3 ^ 3 * 3 ^ 2 by norm_num]
    intro p hp
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp3 : p ∣ 3 := by
      rcases hprime.dvd_mul.mp hdvd with h | h <;> exact hprime.dvd_of_dvd_pow h
    rw [(Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hp3]
    exact dvd_mul_right _ _
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, three_full_cube _, ?_, ?_⟩
  · exact full_mul_full (full_mul_full (three_full_cube 2) h35) (three_full_cube 73)
  · rw [show 2 ^ 3 * 3 ^ 5 * 73 ^ 3 + 271 ^ 3 = 919 ^ 3 by norm_num]
    exact three_full_cube _
  · rw [Ne, ZMod.natCast_eq_natCast_iff']
    norm_num

/-- NitajPair pairs with arbitrarily large sums. -/
theorem exists_nitajPair_ge (n : ℕ) : ∃ a b, NitajPair a b ∧ n ≤ a + b := by
  induction n with
  | zero => exact ⟨_, _, nitajPair_example, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨a, b, h, hn⟩ := ih
    obtain ⟨a', b', h', hs⟩ := exists_nitajPair_gt h
    exact ⟨a', b', h', by omega⟩

/-- A Nitaj pair gives a triple of `erdos_939.variants.triples`. -/
theorem mem_triples_of_nitajPair {a b : ℕ} (h : NitajPair a b) :
    (a, b, a + b) ∈ {(a, b, c) | ({a, b, c} : Finset ℕ).Coprime ∧
      0 < a ∧ 0 < b ∧
      (3).Full a ∧ (3).Full b ∧ (3).Full c ∧
      a + b = c} := by
  obtain ⟨ha, hb, hcop, fa, fb, fs, -⟩ := h
  refine ⟨?_, ha, hb, fa, fb, fs, rfl⟩
  have hga : ({a, b, a + b} : Finset ℕ).gcd id ∣ a := Finset.gcd_dvd (by simp)
  have hgb : ({a, b, a + b} : Finset ℕ).gcd id ∣ b := Finset.gcd_dvd (by simp)
  exact Nat.dvd_one.mp ((Nat.dvd_gcd hga hgb).trans (dvd_of_eq hcop))

/-- **Erdős #939, triples** (Nitaj 1995): infinitely many triples of coprime `3`-full numbers
`a + b = c`. -/
theorem triples : type_of% @_root_.Erdos939.erdos_939.variants.triples := by
  intro hf
  obtain ⟨K, hK⟩ := (hf.image (fun t : ℕ × ℕ × ℕ => t.2.2)).bddAbove
  obtain ⟨a, b, h, hn⟩ := exists_nitajPair_ge (K + 1)
  have hmem := hK ⟨(a, b, a + b), mem_triples_of_nitajPair h, rfl⟩
  simp only at hmem
  omega

end ErdosSwarm.Erdos939
