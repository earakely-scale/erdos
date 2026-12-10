import Mathlib
import FormalConjectures.ErdosProblems.«443»

/-!
# Erdős #443, part (i): the intersections `A n ∩ A m` can be arbitrarily large

FC `Erdos443.erdos_443.parts.i`: for every `s` there are `n < m` with `s ≤ #(A n ∩ A m)`, where
`A m = {k (m − k) : 1 ≤ k ≤ m / 2}`.

Construction. If `a ≤ b` and `q = 2ab + a + b` (that is, `(2a + 1)(2b + 1) = 2q + 1`), then
`V = 4ab(a + 1)(b + 1)` lies in both sets, for `n = 2q` and `m = 2q + 2`:

* `V = l (2q − l)` with `l = 2a(b + 1) ≤ q`, so `V ∈ A (2q)`;
* `V = k (2q + 2 − k)` with `k = 2ab ≤ q + 1`, so `V ∈ A (2q + 2)`.

Take `2q + 1 = 3 ^ (2s + 1)` and, for `1 ≤ j ≤ s`, `2a + 1 = 3 ^ j`, `2b + 1 = 3 ^ (2s + 1 − j)`.
Then `l = q + a − b` strictly increases with `j`, and `l ↦ l (2q − l)` strictly increases on
`l ≤ q`, so the `s` values are distinct.
-/

open Erdos443 Finset

namespace ErdosSwarm.Erdos443

/-- `h3 j = (3 ^ j − 1) / 2`, so that `2 · h3 j + 1 = 3 ^ j`. -/
def h3 (j : ℕ) : ℕ := (3 ^ j - 1) / 2

theorem two_mul_h3_add_one (j : ℕ) : 2 * h3 j + 1 = 3 ^ j := by
  have h1 : 3 ^ j % 2 = 1 := by rw [Nat.pow_mod]; norm_num
  have h2 : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
  unfold h3
  omega

theorem h3_strictMono : StrictMono h3 := by
  intro i j hij
  have hi := two_mul_h3_add_one i
  have hj := two_mul_h3_add_one j
  have : 3 ^ i < 3 ^ j := Nat.pow_lt_pow_right (by norm_num) hij
  omega

/-- With `q = 2ab + a + b` and `1 ≤ a ≤ b`, the value `l (2q − l)`, `l = 2a(b + 1)`, lies in
`A (2q)` and in `A (2q + 2)`. -/
theorem mem_inter {a b q : ℕ} (hq : 2 * a * b + a + b = q) (ha : 1 ≤ a) (hab : a ≤ b) :
    2 * a * (b + 1) * (2 * q - 2 * a * (b + 1)) ∈ A (2 * q) ∩ A (2 * q + 2) := by
  have hb : 1 ≤ b := ha.trans hab
  have hl : 2 * q - 2 * a * (b + 1) = 2 * b * (a + 1) :=
    Nat.sub_eq_of_eq_add (by rw [← hq]; ring)
  have hk : 2 * q + 2 - 2 * a * b = 2 * (a + 1) * (b + 1) :=
    Nat.sub_eq_of_eq_add (by rw [← hq]; ring)
  rw [Finset.mem_inter]
  constructor
  · unfold A
    rw [Finset.mem_image]
    refine ⟨2 * a * (b + 1), ?_, rfl⟩
    rw [Finset.mem_Icc, show 2 * q / 2 = q by omega]
    constructor
    · have : 1 ≤ a * (b + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      nlinarith
    · rw [← hq]; nlinarith
  · unfold A
    rw [Finset.mem_image]
    refine ⟨2 * a * b, ?_, ?_⟩
    · rw [Finset.mem_Icc, show (2 * q + 2) / 2 = q + 1 by omega]
      constructor
      · have : 1 ≤ a * b := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      · rw [← hq]; nlinarith
    · rw [hk, hl]; ring

/-- `l ↦ l (2q − l)` is strictly increasing on `l ≤ q`. -/
theorem mul_sub_lt {q l l' : ℕ} (hll' : l < l') (hl' : l' ≤ q) :
    l * (2 * q - l) < l' * (2 * q - l') := by
  obtain ⟨d, rfl⟩ : ∃ d, l' = l + d + 1 := ⟨l' - l - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, 2 * q - (l + d + 1) = c := ⟨_, rfl⟩
  have hc' : 2 * q - l = c + d + 1 := by omega
  have hlc : l < c := by omega
  rw [hc, hc']
  nlinarith

/-- **Erdős #443 (i).** For every `s` there are `n < m` with `s ≤ #(A n ∩ A m)`: take
`n = 3 ^ (2s + 1) − 1` and `m = 3 ^ (2s + 1) + 1`. -/
theorem parts_i : ∀ s : ℕ, ∃ m n : ℕ, n < m ∧ s ≤ (A n ∩ A m).card := by
  intro s
  set t := 2 * s + 1 with ht
  set q := h3 t with hq
  refine ⟨2 * q + 2, 2 * q, by omega, ?_⟩
  -- the pair `(a j, b j)` and the witness `l j` for `1 ≤ j ≤ s`
  let a : ℕ → ℕ := fun j => h3 j
  let b : ℕ → ℕ := fun j => h3 (t - j)
  have hqab : ∀ j ∈ Icc 1 s, 2 * a j * b j + a j + b j = q := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := two_mul_h3_add_one j
    have h2 := two_mul_h3_add_one (t - j)
    have h3' := two_mul_h3_add_one t
    have hpow : 3 ^ j * 3 ^ (t - j) = 3 ^ t := by rw [← pow_add]; congr 1; omega
    have : (2 * a j + 1) * (2 * b j + 1) = 2 * q + 1 := by
      simp only [a, b, hq]; rw [h1, h2, h3', hpow]
    nlinarith
  have ha1 : ∀ j ∈ Icc 1 s, 1 ≤ a j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have : h3 0 < h3 j := h3_strictMono (by omega)
    show 1 ≤ h3 j
    omega
  have hab : ∀ j ∈ Icc 1 s, a j ≤ b j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    exact h3_strictMono.monotone (by omega)
  let F : ℕ → ℕ := fun j => 2 * a j * (b j + 1) * (2 * q - 2 * a j * (b j + 1))
  have hmaps : Set.MapsTo F (Icc 1 s : Set ℕ) (A (2 * q) ∩ A (2 * q + 2) : Finset ℕ) := by
    intro j hj
    exact mem_inter (hqab j hj) (ha1 j hj) (hab j hj)
  -- `l j = 2 a (b + 1) = q + a − b` strictly increases with `j`
  have hl : ∀ j ∈ Icc 1 s, 2 * a j * (b j + 1) + b j = q + a j := by
    intro j hj
    have := hqab j hj
    rw [← this]; ring
  have hinj : Set.InjOn F (Icc 1 s : Set ℕ) := by
    intro i hi j hj hF
    by_contra hne
    have key : ∀ i ∈ Icc 1 s, ∀ j ∈ Icc 1 s, i < j → F i < F j := by
      intro i hi j hj hij
      have hai : a i < a j := h3_strictMono hij
      have hbi : b j < b i := h3_strictMono (by rw [Finset.mem_Icc] at hi hj; omega)
      have hli := hl i hi
      have hlj := hl j hj
      have hlt : 2 * a i * (b i + 1) < 2 * a j * (b j + 1) := by omega
      have habj := hab j hj
      have hle : 2 * a j * (b j + 1) ≤ q := by omega
      exact mul_sub_lt hlt hle
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (key i hi j hj h).ne hF
    · exact (key j hj i hi h).ne hF.symm
  have := Finset.card_le_card_of_injOn F hmaps hinj
  simpa using this

end ErdosSwarm.Erdos443
