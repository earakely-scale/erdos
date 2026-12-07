import FormalConjectures.ErdosProblems.«650»

/-!
# Erdős Problem 650: `f(2) = 2`, so `f(m) ≤ √m` fails

`f m` is the largest `r` such that for every `A ⊆ {1, …, N}` with `|A| = m`, every open interval
`(x, x + 2N)` with `x ≥ 1` contains distinct `b_0, …, b_{r-1}` with distinct `a_i ∈ A`, `a_i ∣ b_i`.

* `le_of_good`: `r ≤ m` (take `N = m`, `A = {1, …, m}`; the `a_i` are distinct elements of `A`),
  hence `f_le : f m ≤ m`.
* `good_two_two`: for `A = {p, q}` with `p < q ≤ N`, take `b_1` the first multiple of `q` above `x`
  (it is `≤ x + q < x + 2N`) and `b_0` one of the first two multiples of `p` above `x`
  (both are `≤ x + 2p < x + 2N`), chosen different from `b_1`.
* `f_two : f 2 = 2`, and `parts_ii`, the FC statement `¬ ∀ m, f m ≤ √m`, follows from `2 > √2`.
-/

namespace ErdosSwarm.Erdos650

open _root_.Erdos650

/-- The defining property of `r` in `Erdos650.f m`. -/
def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)

theorem f_eq (m : ℕ) : f m = sSup {r | Good m r} := rfl

/-- Any admissible `r` is at most `m`. -/
theorem le_of_good {m r : ℕ} (h : Good m r) : r ≤ m := by
  obtain ⟨a, -, ha, -, haA, -, -⟩ :=
    h m (Finset.Icc 1 m) le_rfl (by simp) 1 le_rfl
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := Finset.Icc 1 m) a
    (fun i _ => haA i) (fun i _ j _ hij => ha hij)
  simpa using this

/-- `f m ≤ m` for every `m` (an empty set of admissible `r` has supremum `0`). -/
theorem f_le (m : ℕ) : f m ≤ m := by
  rw [f_eq]
  exact csSup_le' fun r hr => le_of_good hr

/-- The first multiple of `a ≥ 1` above `x > 0` lies in `(x, x + a]`. -/
theorem first_multiple {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    x < ((a * (⌊x / a⌋₊ + 1) : ℕ) : ℝ) ∧ ((a * (⌊x / a⌋₊ + 1) : ℕ) : ℝ) ≤ x + a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : x / a < (⌊x / a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : (⌊x / a⌋₊ : ℝ) ≤ x / a := Nat.floor_le (div_nonneg hx ha'.le)
  push_cast
  constructor
  · have := (div_lt_iff₀ ha').1 h1
    linarith
  · have := (le_div_iff₀ ha').1 h2
    nlinarith

theorem good_two_two : Good 2 2 := by
  intro N A hA hcard x hx
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hcard
  -- `p < q`, both in `{1, …, N}`
  obtain ⟨p, q, hpq, hset⟩ : ∃ p q, p < q ∧ ({u, v} : Finset ℕ) = {p, q} := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨u, v, h, rfl⟩
    · exact ⟨v, u, h, Finset.pair_comm u v⟩
  rw [hset] at hA ⊢
  have hp := Finset.mem_Icc.1 (hA (Finset.mem_insert_self p {q}))
  have hq := Finset.mem_Icc.1 (hA (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hN : (q : ℝ) ≤ N := by exact_mod_cast hq.2
  have hpN : (p : ℝ) + 1 ≤ N := by exact_mod_cast (show p + 1 ≤ N by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.1
  set b₁ := q * (⌊x / q⌋₊ + 1) with hb₁
  set c := p * (⌊x / p⌋₊ + 1) with hc
  obtain ⟨hb₁l, hb₁u⟩ := first_multiple hq.1 hx0
  obtain ⟨hcl, hcu⟩ := first_multiple hp.1 hx0
  rw [← hb₁] at hb₁l hb₁u
  rw [← hc] at hcl hcu
  set b₀ := if c = b₁ then c + p else c with hb₀
  have hb₀ne : b₀ ≠ b₁ := by
    rw [hb₀]; split_ifs with h
    · omega
    · exact h
  have hb₀mem : (b₀ : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) := by
    rw [hb₀]; split_ifs
    · push_cast; constructor <;> linarith
    · constructor <;> linarith
  have hb₀dvd : p ∣ b₀ := by
    rw [hb₀]; split_ifs
    · exact Dvd.dvd.add (Dvd.intro _ rfl) dvd_rfl
    · exact Dvd.intro _ rfl
  refine ⟨![p, q], ![b₀, b₁], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> omega
  · intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hb₀ne
    · exact absurd h.symm hb₀ne
    · rfl
  · intro i
    fin_cases i <;> simp
  · intro i
    fin_cases i
    · exact hb₀mem
    · exact (show (b₁ : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) from ⟨hb₁l, by linarith⟩)
  · intro i
    fin_cases i
    · exact hb₀dvd
    · exact Dvd.intro _ rfl

/-- `f 2 = 2`. -/
theorem f_two : f 2 = 2 := by
  rw [f_eq]
  exact IsGreatest.csSup_eq ⟨good_two_two, fun r hr => le_of_good hr⟩

/-- **Erdős #650, parts (ii).** `f(m) ≤ √m` fails, already at `m = 2`. -/
theorem parts_ii : type_of% @_root_.Erdos650.erdos_650.parts.ii := by
  intro h
  have h2 := h 2
  rw [f_two] at h2
  push_cast at h2
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end ErdosSwarm.Erdos650
