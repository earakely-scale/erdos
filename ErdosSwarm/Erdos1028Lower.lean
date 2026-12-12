import Mathlib
import FormalConjectures.ErdosProblems.«1028»

/-!
# Erdős #1028: Erdős's lower bound `n/4 ≤ H n`

FC `Erdos1028.erdos_1028.variants.lower_bound` states `∀ᶠ n, (n : ℝ) / 4 ≤ H n`, where `H n` is
the least `m` such that some `±1` colouring `f` of the pairs `x < y` keeps every imbalance
`|∑_{x<y ∈ X} f x y|` of a set `X ⊆ {1, …, n}` at most `m`.

Fix a colouring all of whose imbalances are at most `K`, and write `s X` for the signed pair
sum (`pairSum`).

* Vertex `1` is the least element, so for `Z ⊆ {2, …, n}` on which `f 1 · ≡ ε`, the sets `Z` and
  `insert 1 Z` have sums `s Z` and `s Z + ε |Z|`. Both lie in `[-K, K]`, so `|Z| ≤ 2K`. The two
  colour classes of vertex `1` cover `{2, …, n}`, so `n ≤ 4K + 1`.
* If `n = 4K + 1` then the class `Y` of `+1` has exactly `2K` points and `s Y = -K`. Deleting one
  point `x` gives `deg x ≥ -1` (`deg x = ∑_{y ∈ Y, y ≠ x} f{x,y}`), and the handshake identity
  `∑ deg = 2 s Y = -2K` forces `deg ≡ -1`. Deleting two points `x ≠ y` then forces
  `f{x,y} = -1`, so `deg x = -(2K - 1)`, which contradicts `deg x = -1` once `K ≥ 2`.

Hence `n ≤ 4 · H n` for every `n ≥ 6` (`n_le_four_mul_H`). The cutoff is needed: the pentagon
colouring gives `H 5 ≤ 1`.
-/

namespace ErdosSwarm.Erdos1028

open Finset Filter _root_.Erdos1028

variable (f : ℕ → ℕ → ℤ)

/-- The signed pair sum `∑_{x<y ∈ X} f x y`, so that `imbalance f X = |pairSum f X|`. -/
def pairSum (X : Finset ℕ) : ℤ :=
  ∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), f x y

/-- The colour of the unordered pair `{x, y}`. -/
def sym (x y : ℕ) : ℤ := if x < y then f x y else f y x

/-- The signed degree of `x` inside `Y`. -/
def deg (Y : Finset ℕ) (x : ℕ) : ℤ := ∑ y ∈ Y.erase x, sym f x y

theorem sym_comm (x y : ℕ) : sym f x y = sym f y x := by
  unfold sym
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · have : x = y := by omega
    subst this
    rfl

theorem sym_pm (hf : ∀ x y, f x y = 1 ∨ f x y = -1) (x y : ℕ) :
    sym f x y = 1 ∨ sym f x y = -1 := by
  unfold sym
  split_ifs <;> exact hf _ _

theorem sum_erase_sym (Y : Finset ℕ) (x : ℕ) :
    ∑ y ∈ Y.erase x, sym f x y =
      ∑ y ∈ Y.filter (fun y => x < y), f x y + ∑ y ∈ Y.filter (fun y => y < x), f y x := by
  have hsplit : Y.erase x = Y.filter (fun y => x < y) ∪ Y.filter (fun y => y < x) := by
    ext y
    simp only [mem_erase, mem_union, mem_filter]
    constructor
    · rintro ⟨hne, hy⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨hy, h⟩
    · rintro (⟨hy, h⟩ | ⟨hy, h⟩)
      · exact ⟨by omega, hy⟩
      · exact ⟨by omega, hy⟩
  rw [hsplit, sum_union]
  · congr 1
    · refine sum_congr rfl fun y hy => ?_
      simp [sym, (mem_filter.1 hy).2]
    · refine sum_congr rfl fun y hy => ?_
      have h := (mem_filter.1 hy).2
      simp [sym, not_lt.2 h.le]
  · rw [disjoint_filter]
    intro y _ h1 h2
    omega

/-- The handshake identity: the degrees add up to twice the pair sum. -/
theorem two_mul_pairSum (Y : Finset ℕ) :
    2 * pairSum f Y = ∑ x ∈ Y, deg f Y x := by
  unfold deg
  simp_rw [sum_erase_sym, sum_add_distrib]
  have hswap : ∑ x ∈ Y, ∑ y ∈ Y.filter (fun y => y < x), f y x =
      ∑ y ∈ Y, ∑ x ∈ Y.filter (fun x => y < x), f y x := by
    apply sum_comm'
    intro x y
    simp only [mem_filter]
    tauto
  rw [hswap, pairSum, two_mul]

/-- Adding a point `v` adds its degree to the pair sum. -/
theorem pairSum_insert (X : Finset ℕ) (v : ℕ) (hv : v ∉ X) :
    pairSum f (insert v X) = pairSum f X + ∑ z ∈ X, sym f v z := by
  have h1 := two_mul_pairSum f (insert v X)
  have h2 := two_mul_pairSum f X
  unfold deg at h1 h2
  rw [sum_insert hv, erase_insert hv] at h1
  have h3 : ∑ x ∈ X, ∑ y ∈ (insert v X).erase x, sym f x y =
      ∑ x ∈ X, sym f v x + ∑ x ∈ X, ∑ y ∈ X.erase x, sym f x y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hxv : x ≠ v := fun h => hv (h ▸ hx)
    rw [erase_insert_of_ne hxv.symm, sum_insert (fun h => hv (mem_of_mem_erase h)),
      sym_comm f x v]
  rw [h3] at h1
  linarith

/-- Deleting a point `x ∈ Y` removes its degree from the pair sum. -/
theorem pairSum_erase (Y : Finset ℕ) {x : ℕ} (hx : x ∈ Y) :
    pairSum f Y = pairSum f (Y.erase x) + deg f Y x := by
  have := pairSum_insert f (Y.erase x) x (notMem_erase x Y)
  rw [insert_erase hx] at this
  exact this

/-- If every imbalance of a `±1` colouring on `{1, …, n}` is at most `K` and `n ≥ 6`, then
`n ≤ 4K`. -/
theorem le_four_mul (n K : ℕ) (hn : 6 ≤ n) (hf : ∀ x y, f x y = 1 ∨ f x y = -1)
    (hK : ∀ X ⊆ Icc 1 n, imbalance f X ≤ (K : ℤ)) : n ≤ 4 * K := by
  have hb : ∀ X ⊆ Icc 1 n, -(K : ℤ) ≤ pairSum f X ∧ pairSum f X ≤ K :=
    fun X hX => abs_le.1 (hK X hX)
  -- a colour class of vertex `1`
  have hcls : ∀ Z ⊆ Icc 2 n, ∀ ε : ℤ, (∀ z ∈ Z, f 1 z = ε) →
      -(K : ℤ) ≤ pairSum f Z ∧ pairSum f Z ≤ K ∧ -(K : ℤ) ≤ pairSum f Z + ε * Z.card ∧
        pairSum f Z + ε * Z.card ≤ K := by
    intro Z hZ ε hε
    have hZ1 : Z ⊆ Icc 1 n := hZ.trans (Icc_subset_Icc_left (by norm_num))
    have h1Z : (1 : ℕ) ∉ Z := fun h => by
      have := hZ h
      simp at this
    have hins : insert 1 Z ⊆ Icc 1 n := insert_subset (by simp; omega) hZ1
    have hsum : pairSum f (insert 1 Z) = pairSum f Z + ε * Z.card := by
      rw [pairSum_insert f Z 1 h1Z]
      have hc : ∑ z ∈ Z, sym f 1 z = ∑ _z ∈ Z, ε := sum_congr rfl fun z hz => by
        have h1z : 1 < z := by
          have := hZ hz
          simp at this
          omega
        simp [sym, h1z, hε z hz]
      rw [hc, sum_const, nsmul_eq_mul, mul_comm]
    obtain ⟨a, b⟩ := hb Z hZ1
    obtain ⟨c, d⟩ := hb _ hins
    rw [hsum] at c d
    exact ⟨a, b, c, d⟩
  set Yp := (Icc 2 n).filter (fun y => f 1 y = 1) with hYp
  set Ym := (Icc 2 n).filter (fun y => ¬ f 1 y = 1) with hYm
  have hcard : Yp.card + Ym.card = n - 1 := by
    rw [hYp, hYm, card_filter_add_card_filter_not]
    simp
  obtain ⟨-, -, -, p4⟩ := hcls Yp (filter_subset _ _) 1 (fun z hz => (mem_filter.1 hz).2)
  obtain ⟨p1, -, -, -⟩ := hcls Yp (filter_subset _ _) 1 (fun z hz => (mem_filter.1 hz).2)
  obtain ⟨-, m2, m3, -⟩ := hcls Ym (filter_subset _ _) (-1)
    (fun z hz => (hf 1 z).resolve_left (mem_filter.1 hz).2)
  have hYp_le : Yp.card ≤ 2 * K := by omega
  have hYm_le : Ym.card ≤ 2 * K := by omega
  by_contra hlt
  push Not at hlt
  have hYc : Yp.card = 2 * K := by omega
  have hK2 : 2 ≤ K := by omega
  -- the boundary case `n = 4K + 1`
  have hZ : ∀ Z ⊆ Yp, -(K : ℤ) ≤ pairSum f Z ∧ pairSum f Z + Z.card ≤ K := by
    intro Z hZ
    obtain ⟨a, -, -, d⟩ :=
      hcls Z (hZ.trans (filter_subset _ _)) 1 (fun z hz => (mem_filter.1 (hZ hz)).2)
    exact ⟨a, by simpa using d⟩
  have hsY : pairSum f Yp = -K := by
    obtain ⟨a, b⟩ := hZ Yp subset_rfl
    rw [hYc] at b
    push_cast at b
    omega
  have hdeg_ge : ∀ x ∈ Yp, -1 ≤ deg f Yp x := by
    intro x hx
    have h1 := pairSum_erase f Yp hx
    obtain ⟨-, b⟩ := hZ (Yp.erase x) (erase_subset _ _)
    rw [card_erase_of_mem hx, hYc] at b
    omega
  have hsum_deg : ∑ x ∈ Yp, deg f Yp x = -(2 * K : ℤ) := by
    rw [← two_mul_pairSum, hsY]
    ring
  have hdeg : ∀ x ∈ Yp, deg f Yp x = -1 := by
    have h0 : ∑ x ∈ Yp, (deg f Yp x + 1) = 0 := by
      rw [sum_add_distrib, hsum_deg, sum_const, hYc, nsmul_eq_mul]
      push_cast
      ring
    intro x hx
    have := (sum_eq_zero_iff_of_nonneg (fun y hy => by linarith [hdeg_ge y hy])).1 h0 x hx
    linarith
  have hedge : ∀ x ∈ Yp, ∀ y ∈ Yp, x ≠ y → sym f x y = -1 := by
    intro x hx y hy hxy
    have hyx : y ∈ Yp.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
    have h1 := pairSum_erase f Yp hx
    have h2 := pairSum_insert f ((Yp.erase x).erase y) y (notMem_erase y _)
    rw [insert_erase hyx] at h2
    have h3 : deg f Yp y = sym f y x + ∑ w ∈ (Yp.erase x).erase y, sym f y w := by
      unfold deg
      rw [← insert_erase (mem_erase.2 ⟨hxy, hx⟩ : x ∈ Yp.erase y),
        sum_insert (notMem_erase _ _), erase_right_comm]
    obtain ⟨-, b⟩ := hZ ((Yp.erase x).erase y) ((erase_subset _ _).trans (erase_subset _ _))
    rw [card_erase_of_mem hyx, card_erase_of_mem hx, hYc] at b
    have hdx := hdeg x hx
    have hdy := hdeg y hy
    rw [sym_comm]
    rcases sym_pm f hf y x with h | h <;> omega
  obtain ⟨x, hx⟩ : Yp.Nonempty := card_pos.1 (by omega)
  have h1 : deg f Yp x = -((2 * K - 1 : ℕ) : ℤ) := by
    unfold deg
    rw [sum_congr rfl
      (fun y hy => hedge x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm),
      sum_const, card_erase_of_mem hx, hYc, nsmul_eq_mul]
    ring
  have := hdeg x hx
  omega

/-- The set defining `H n` is nonempty: the constant colouring has imbalances at most `n²`. -/
theorem nonempty_H_set (n : ℕ) :
    {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)}.Nonempty := by
  refine ⟨n * n, fun _ _ => 1, fun _ _ => Or.inl rfl, fun X hX => ?_⟩
  have hc : X.card ≤ n := by simpa using card_le_card hX
  unfold imbalance
  calc |∑ x ∈ X, ∑ y ∈ X.filter (fun y => x < y), (1 : ℤ)|
      ≤ ∑ x ∈ X, |∑ y ∈ X.filter (fun y => x < y), (1 : ℤ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ X, (X.card : ℤ) := by
        apply sum_le_sum
        intro x _
        rw [sum_const, nsmul_eq_mul, mul_one, abs_of_nonneg (by positivity)]
        exact_mod_cast card_filter_le _ _
    _ = (X.card : ℤ) * X.card := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((n * n : ℕ) : ℤ) := by
        push_cast
        have : (X.card : ℤ) ≤ n := by exact_mod_cast hc
        exact mul_le_mul this this (by positivity) (by positivity)

/-- `n ≤ 4 · H n` for every `n ≥ 6`. -/
theorem n_le_four_mul_H {n : ℕ} (hn : 6 ≤ n) : n ≤ 4 * H n := by
  obtain ⟨f, hf, hX⟩ : H n ∈ {m : ℕ | ∃ f : ℕ → ℕ → ℤ, (∀ x y, f x y = 1 ∨ f x y = -1) ∧
      ∀ X ⊆ Finset.Icc 1 n, imbalance f X ≤ (m : ℤ)} := Nat.sInf_mem (nonempty_H_set n)
  exact le_four_mul f n (H n) hn hf hX

/-- FC `Erdos1028.erdos_1028.variants.lower_bound`: `n / 4 ≤ H n` for all large `n`. -/
theorem lower_bound : type_of% @_root_.Erdos1028.erdos_1028.variants.lower_bound := by
  filter_upwards [eventually_ge_atTop 6] with n hn
  have h : (n : ℝ) ≤ 4 * (H n : ℝ) := by exact_mod_cast n_le_four_mul_H hn
  linarith

end ErdosSwarm.Erdos1028
