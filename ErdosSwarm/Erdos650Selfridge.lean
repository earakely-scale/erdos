import ErdosSwarm.Erdos650Two

/-!
# Erdős Problem 650: `f(m²) ≤ 2m` (Erdős–Selfridge)

`f m` is the largest `r` such that for every `A ⊆ {1, …, N}` with `|A| = m`, every open interval
`(x, x + 2N)` with `x ≥ 1` contains distinct `b_0, …, b_{r-1}` with distinct `a_i ∈ A`, `a_i ∣ b_i`.
We exhibit, for each `m`, one `N`, one `A` with `|A| = m²` and one `x` where every multiple of an
element of `A` in `(x, x + 2N)` lies in a fixed set of at most `2m` integers.

* Moduli: `Q = (m²)!`, `D = 2m² + 2` and `a(i, j) = Q (D + m j + i) - 1` for `i, j < m`. They are
  pairwise coprime (`coprime_of_close`): both are `≡ -1 (mod Q)` and they differ by `Q δ` with
  `0 < δ < m²`, so a common factor divides `δ`, hence `Q`, hence `1`.
* Chinese remaindering (`Nat.chineseRemainderOfFinset`) gives `P ≡ Q (D + i) - 1 (mod a(i, j))`, so
  `a(i, j) ∣ c_j := P + Q m j`, and `c_j - a(i, j) = P + 1 - Q (D + i)` depends on `i` only.
* With `N = Q (D + m²) - 1` and `x = P + 2 - 2 Q D` one has `c_j - 2 a(i, j) ≤ x` and
  `x + 2N ≤ c_j + a(i, j)`, so the only multiples of `a(i, j)` in `(x, x + 2N)` are `c_j - a(i, j)`
  and `c_j`. All `b_t` lie in `{c_j} ∪ {P + 1 - Q (D + i)}`, so `r ≤ 2m` (`le_of_good_sq`).
* `f_sq_le : f (m ^ 2) ≤ 2 * m`, and `erdos_selfridge` in the FC form.
-/

namespace ErdosSwarm.Erdos650.Selfridge

open _root_.Erdos650 ErdosSwarm.Erdos650

/-- Two numbers that are `≡ -1` modulo `Q = (M)!` and differ by `Q·δ` with `0 < δ < M`
are coprime. -/
theorem coprime_of_close {Q M e e' a a' : ℕ} (hQ : Q = M.factorial) (ha0 : 0 < a)
    (ha : a + 1 = Q * e)
    (ha' : a' + 1 = Q * e') (hlt : e < e') (hM : e' - e < M) : Nat.Coprime a a' := by
  have hQpos : 0 < Q := hQ ▸ Nat.factorial_pos M
  have haQ : Nat.Coprime a Q := by
    have h1 : Nat.gcd a Q ∣ a + 1 := ha ▸ Dvd.dvd.mul_right (Nat.gcd_dvd_right a Q) e
    exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (Nat.gcd_dvd_left a Q)).1 h1)
  set g := Nat.gcd a a' with hg
  have hga : g ∣ a := Nat.gcd_dvd_left a a'
  have hga' : g ∣ a' := Nat.gcd_dvd_right a a'
  have hdiff : a' - a = Q * (e' - e) := by
    rw [Nat.mul_sub]
    have : Q * e ≤ Q * e' := Nat.mul_le_mul_left Q hlt.le
    omega
  have hgd : g ∣ Q * (e' - e) := hdiff ▸ Nat.dvd_sub hga' hga
  have hgQ : Nat.Coprime g Q := Nat.Coprime.coprime_dvd_left hga haQ
  have hge : g ∣ e' - e := hgQ.dvd_of_dvd_mul_left hgd
  have hgpos : 0 < g := by
    rw [hg]; exact Nat.gcd_pos_of_pos_left _ ha0
  have hgle : g ≤ e' - e := Nat.le_of_dvd (by omega) hge
  have hgQ' : g ∣ Q := hQ ▸ Nat.dvd_factorial hgpos (by omega)
  exact Nat.Coprime.eq_one_of_dvd hgQ hgQ'

/-- The row-column index `D + m·j + i` is injective on `Fin m × Fin m`. -/
theorem idx_inj {m D : ℕ} {p q : Fin m × Fin m}
    (h : D + m * (p.2 : ℕ) + p.1 = D + m * q.2 + q.1) : p = q := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := p
  obtain ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩ := q
  simp only at h
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hl | hl | hl
    · exfalso
      have : m * j + m ≤ m * j' := by nlinarith
      omega
    · exact hl
    · exfalso
      have : m * j' + m ≤ m * j := by nlinarith
      omega
  subst hjj
  have hii : i = i' := by omega
  subst hii
  rfl

theorem idx_lt {m : ℕ} (p : Fin m × Fin m) : m * (p.2 : ℕ) + p.1 < m ^ 2 := by
  have h1 := p.1.2
  have h2 := p.2.2
  have : m * (p.2 : ℕ) + m ≤ m * m := by nlinarith
  nlinarith

/-- Any admissible `r` for `m²` is at most `2m` (Erdős–Selfridge). -/
theorem le_of_good_sq {m r : ℕ} (h : Good (m ^ 2) r) : r ≤ 2 * m := by
  set Q := (m ^ 2).factorial with hQ
  have hQpos : 0 < Q := Nat.factorial_pos _
  set D := 2 * m ^ 2 + 2 with hD
  -- the moduli `a (i, j) = Q (D + m j + i) - 1`
  let e : Fin m × Fin m → ℕ := fun p => D + m * (p.2 : ℕ) + p.1
  let a : Fin m × Fin m → ℕ := fun p => Q * e p - 1
  have he2 : ∀ p, 2 ≤ e p := fun p => by simp only [e]; omega
  have hQe : ∀ p, 2 ≤ Q * e p := fun p => by
    have := Nat.mul_le_mul hQpos (he2 p); omega
  have ha1 : ∀ p, a p + 1 = Q * e p := fun p => by have := hQe p; simp only [a]; omega
  have hane : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)), a p ≠ 0 := fun p _ => by
    have := hQe p; simp only [a]; omega
  have hcop : Set.Pairwise (Finset.univ : Finset (Fin m × Fin m)) (Function.onFun Nat.Coprime a) := by
    intro p _ q _ hpq
    have hne : e p ≠ e q := fun h => hpq (idx_inj h)
    have hp := idx_lt p
    have hq := idx_lt q
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact coprime_of_close hQ (by have := hQe p; simp only [a]; omega) (ha1 p) (ha1 q) hl (by simp only [e] at hl ⊢; omega)
    · exact (coprime_of_close hQ (by have := hQe q; simp only [a]; omega) (ha1 q) (ha1 p) hl (by simp only [e] at hl ⊢; omega)).symm
  -- the residues `Q (D + i) - 1`
  let res : Fin m × Fin m → ℕ := fun p => Q * (D + p.1) - 1
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset res a Finset.univ hane hcop
  set P := k + 2 * Q * D * ∏ p, a p with hP
  have hprod : 1 ≤ ∏ p, a p :=
    Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 hane)
  have hPge : 2 * Q * D ≤ P := by
    have := Nat.mul_le_mul_left (2 * Q * D) hprod; rw [hP]; omega
  have hPmod : ∀ p, P ≡ res p [MOD a p] := fun p => by
    have h1 : P ≡ k [MOD a p] := by
      rw [hP]
      have : a p ∣ 2 * Q * D * ∏ p, a p :=
        Dvd.dvd.mul_left (Finset.dvd_prod_of_mem a (Finset.mem_univ p)) _
      exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using this) |>.symm
    exact h1.trans (hk p (Finset.mem_univ p))
  -- the right endpoints `c j = P + Q m j` are divisible by every `a (i, j)`
  let c : Fin m → ℕ := fun j => P + Q * (m * (j : ℕ))
  have hres : ∀ p : Fin m × Fin m, res p + Q * (m * (p.2 : ℕ)) = a p := fun p => by
    have h1 : 1 ≤ Q * (D + p.1) := by have := Nat.mul_le_mul hQpos (show 1 ≤ D + p.1 by omega); omega
    have h2 : Q * e p = Q * (D + p.1) + Q * (m * (p.2 : ℕ)) := by simp only [e]; ring
    simp only [res, a]; omega
  have hdvd : ∀ p : Fin m × Fin m, a p ∣ c p.2 := fun p => by
    have := (hPmod p).add_right (Q * (m * (p.2 : ℕ)))
    rw [hres p] at this
    exact (Nat.modEq_zero_iff_dvd).1 (this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  -- the set `A`, the length `N` and the start `x`
  set A := Finset.univ.image a with hA
  set N := Q * (D + m ^ 2) - 1 with hN
  have hQN : 1 ≤ Q * (D + m ^ 2) := by
    have := Nat.mul_le_mul hQpos (show 1 ≤ D + m ^ 2 by omega); omega
  have heN : ∀ p, Q * e p ≤ Q * (D + m ^ 2) := fun p =>
    Nat.mul_le_mul_left Q (by have := idx_lt p; simp only [e]; omega)
  have hAsub : A ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    have := hQe p; have := heN p
    simp only [Finset.mem_Icc, a]; omega
  have hinj : Function.Injective a := fun p q hpq => by
    have h1 := ha1 p; have h2 := ha1 q
    have : Q * e p = Q * e q := by rw [← h1, ← h2, hpq]
    exact idx_inj (Nat.eq_of_mul_eq_mul_left hQpos this)
  have hcard : A.card = m ^ 2 := by
    rw [hA, Finset.card_image_of_injective _ hinj]; simp [sq]
  set x : ℝ := (P : ℝ) + 2 - 2 * Q * D with hx
  have hx1 : 1 ≤ x := by
    have : ((2 * Q * D : ℕ) : ℝ) ≤ P := by exact_mod_cast hPge
    push_cast at this; rw [hx]; linarith
  obtain ⟨a', b, -, hb, haA, hbI, hab⟩ := h N A hAsub hcard x hx1
  -- every `b t` lies in a set of at most `2m` integers
  set S : Finset ℕ := (Finset.univ.image c) ∪ (Finset.univ.image fun i : Fin m => P + 1 - Q * (D + i))
    with hS
  have hSc : S.card ≤ 2 * m := by
    calc S.card ≤ (Finset.univ.image c).card
          + (Finset.univ.image fun i : Fin m => P + 1 - Q * (D + i)).card := Finset.card_union_le _ _
      _ ≤ m + m := by
          gcongr
          · exact (Finset.card_image_le).trans (by simp)
          · exact (Finset.card_image_le).trans (by simp)
      _ = 2 * m := by ring
  have hbS : ∀ t, b t ∈ S := by
    intro t
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 (haA t)
    have hdt : a p ∣ b t := hp ▸ hab t
    obtain ⟨u, hu⟩ := hdt
    obtain ⟨s, hs⟩ := hdvd p
    obtain ⟨hl, hr⟩ := hbI t
    have hNr : ((N : ℕ) : ℝ) = (Q : ℝ) * (D + m ^ 2) - 1 := by
      rw [hN, Nat.cast_sub hQN]; push_cast; ring
    have ha1r : ((a p : ℕ) : ℝ) + 1 = (Q : ℝ) * (D + m * (p.2 : ℕ) + p.1) := by
      have := ha1 p; simp only [e] at this; exact_mod_cast this
    have hcr : ((c p.2 : ℕ) : ℝ) = P + Q * (m * (p.2 : ℕ)) := by simp only [c]; push_cast; ring
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
    have hDr : (D : ℝ) = 2 * m ^ 2 + 2 := by rw [hD]; push_cast; ring
    have hmj : (0 : ℝ) ≤ Q * (m * (p.2 : ℕ)) := by positivity
    have hmi : (0 : ℝ) ≤ Q * (p.1 : ℕ) := by positivity
    -- `c - 2a ≤ x < b t < x + 2N ≤ c + a`
    have hlow : ((c p.2 : ℕ) : ℝ) < b t + 2 * a p := by
      rw [hcr]; rw [hx] at hl; nlinarith
    have hhigh : ((b t : ℕ) : ℝ) < c p.2 + a p := by
      rw [hcr]; rw [hx, hNr] at hr; nlinarith
    have hlow' : c p.2 < b t + 2 * a p := by exact_mod_cast hlow
    have hhigh' : b t < c p.2 + a p := by exact_mod_cast hhigh
    rw [hu, hs] at hlow' hhigh'
    have hapos : 0 < a p := Nat.pos_of_ne_zero (hane p (Finset.mem_univ p))
    have h1 : s < u + 2 := by
      have : a p * s < a p * (u + 2) := by rw [mul_add]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    have h2 : u < s + 1 := by
      have : a p * u < a p * (s + 1) := by rw [mul_add]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    rcases (show u = s ∨ u + 1 = s by omega) with h | h
    · rw [hS]; apply Finset.mem_union_left
      exact Finset.mem_image.2 ⟨p.2, Finset.mem_univ _, by rw [hs, hu, h]⟩
    · rw [hS]; apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨p.1, Finset.mem_univ _, ?_⟩
      -- `b t = c - a = P + 1 - Q (D + i)`
      have hbt : b t + a p = c p.2 := by rw [hu, hs, ← h]; ring
      have h3 := hres p
      have h4 : 1 ≤ Q * (D + p.1) := by
        have := Nat.mul_le_mul hQpos (show 1 ≤ D + p.1 by omega); omega
      simp only [c, res] at hbt h3
      omega
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := S) b
    (fun t _ => hbS t) (fun t _ t' _ htt => hb htt)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Erdős–Selfridge: `f(m²) ≤ 2m`. -/
theorem f_sq_le (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  rw [f_eq]
  exact csSup_le' fun r hr => le_of_good_sq hr

theorem erdos_selfridge : type_of% @_root_.Erdos650.erdos_650.variants.erdos_selfridge :=
  f_sq_le

end ErdosSwarm.Erdos650.Selfridge
