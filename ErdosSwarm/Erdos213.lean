import FormalConjectures.ErdosProblems.«213»

/-!
# Erdős Problem 213: an integral heptagon in general position

Formal Conjectures states `erdos_213.variants.KK08`: there are `7` points of the plane, no three
on a line and no four on a circle, with all pairwise distances integers (Kreisel–Kurz 2008).

We give an explicit witness, found by an exact search over integer triangles on a base of
length `22270` grouped by the squarefree part `2002` of Heron's product. With `s = √2002` the
points are `P i = (X i / 44540, Y i · s / 44540)` for integer tables `X`, `Y`.

* Distances (`dist_P`): `(X i - X j)² + 2002 (Y i - Y j)² = (44540 · dtab i j)²`, checked by
  `decide +kernel`, so `dist (P i) (P j) = dtab i j`.
* No three collinear (`collinear_cross`): three collinear points of `ℝ²` have zero cross product;
  for `P` the cross product is `s / 44540²` times an integer that is nonzero for every triple
  of distinct indices.
* No four concyclic (`cospherical_det`): four concyclic points `(aᵢ, bᵢ s)` satisfy
  `det [[aᵢ - a₁, bᵢ - b₁, (aᵢ² + 2002 bᵢ²) - (a₁² + 2002 b₁²)]]ᵢ₌₂,₃,₄ = 0`; for `P` this is an
  integer determinant, nonzero for every four distinct indices.
-/

namespace ErdosSwarm.Erdos213

open _root_.Erdos213 EuclideanGeometry
open scoped EuclideanGeometry

noncomputable section

/-- Scaled first coordinates: `P i 0 = X i / 44540`. -/
def X : Fin 7 → ℤ := ![0, 991905800, 381580880, 146898160, 352319360, 642851060, 522540360]

/-- Scaled second coordinates: `P i 1 = Y i · √2002 / 44540`. -/
def Y : Fin 7 → ℤ := ![0, 0, 1083360, -8237280, -4769280, -8237280, -18641280]

/-- The pairwise distances. -/
def dtab : Fin 7 → Fin 7 → ℤ :=
  ![![0, 22270, 8636, 8908, 9248, 16637, 22098],
    ![22270, 0, 13746, 20698, 15138, 11397, 21488],
    ![8636, 13746, 0, 10744, 5916, 11049, 20066],
    ![8908, 20698, 10744, 0, 5780, 11135, 13430],
    ![9248, 15138, 5916, 5780, 0, 7395, 14450],
    ![16637, 11397, 11049, 11135, 7395, 0, 10795],
    ![22098, 21488, 20066, 13430, 14450, 10795, 0]]

/-- The seven points. -/
def P (i : Fin 7) : ℝ² := !₂[(X i : ℝ) / 44540, (Y i : ℝ) * √2002 / 44540]

/-- Integer cross product of `P j - P i` and `P k - P i`, up to the factor `√2002 / 44540²`. -/
def crossZ (i j k : Fin 7) : ℤ := (X j - X i) * (Y k - Y i) - (X k - X i) * (Y j - Y i)

/-- `X² + 2002 Y²`. -/
def NZ (i : Fin 7) : ℤ := X i ^ 2 + 2002 * Y i ^ 2

/-- Integer concyclicity determinant of `P i, P j, P k, P l`. -/
def detZ (i j k l : Fin 7) : ℤ :=
  (X j - X i) * ((Y k - Y i) * (NZ l - NZ i) - (Y l - Y i) * (NZ k - NZ i))
  - (Y j - Y i) * ((X k - X i) * (NZ l - NZ i) - (X l - X i) * (NZ k - NZ i))
  + (NZ j - NZ i) * ((X k - X i) * (Y l - Y i) - (X l - X i) * (Y k - Y i))

lemma dist_sq_table : ∀ i j : Fin 7,
    (X i - X j) ^ 2 + 2002 * (Y i - Y j) ^ 2 = (44540 * dtab i j) ^ 2 := by
  decide +kernel

lemma dtab_nonneg : ∀ i j : Fin 7, 0 ≤ dtab i j := by decide +kernel

lemma dtab_eq_zero : ∀ i j : Fin 7, dtab i j = 0 → i = j := by decide +kernel

lemma crossZ_ne : ∀ i j k : Fin 7, i ≠ j → j ≠ k → i ≠ k → crossZ i j k ≠ 0 := by
  decide +kernel

lemma detZ_ne : ∀ i j k l : Fin 7, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    detZ i j k l ≠ 0 := by
  decide +kernel

lemma sqrt2002_sq : √2002 ^ 2 = (2002 : ℝ) := Real.sq_sqrt (by norm_num)

lemma sqrt2002_ne : √2002 ≠ (0 : ℝ) := by positivity

lemma P0 (i : Fin 7) : P i 0 = (X i : ℝ) / 44540 := by simp [P]

lemma P1 (i : Fin 7) : P i 1 = (Y i : ℝ) * √2002 / 44540 := by simp [P]

lemma dist_P (i j : Fin 7) : dist (P i) (P j) = dtab i j := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    P0, P0, P1, P1]
  have h := dist_sq_table i j
  have h' : ((X i : ℝ) - X j) ^ 2 + 2002 * ((Y i : ℝ) - Y j) ^ 2 = (44540 * (dtab i j : ℝ)) ^ 2 := by
    exact_mod_cast h
  have e : ((X i : ℝ) / 44540 - X j / 44540) ^ 2 +
      ((Y i : ℝ) * √2002 / 44540 - Y j * √2002 / 44540) ^ 2 = (dtab i j : ℝ) ^ 2 := by
    linear_combination (1 / 44540 ^ 2 : ℝ) * h' + (((Y i : ℝ) - Y j) ^ 2 / 44540 ^ 2) * sqrt2002_sq
  rw [e, Real.sqrt_sq (by exact_mod_cast dtab_nonneg i j)]

lemma P_injective : Function.Injective P := by
  intro i j h
  apply dtab_eq_zero
  have := dist_P i j
  rw [h, dist_self] at this
  exact_mod_cast this.symm

/-- Three collinear points of the plane have zero cross product. -/
lemma collinear_cross {p q r : ℝ²} (h : Collinear ℝ {p, q, r}) :
    (q 0 - p 0) * (r 1 - p 1) - (r 0 - p 0) * (q 1 - p 1) = 0 := by
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨a, ha⟩ := hv q (by simp)
  obtain ⟨b, hb⟩ := hv r (by simp)
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma not_collinear_P {i j k : Fin 7} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ Collinear ℝ {P i, P j, P k} := by
  intro h
  have e := collinear_cross h
  rw [P0, P0, P0, P1, P1, P1] at e
  have hc : ((crossZ i j k : ℤ) : ℝ) = 0 := by
    have e2 : √2002 / 44540 ^ 2 * ((crossZ i j k : ℤ) : ℝ) = 0 := by
      rw [← e]; simp only [crossZ]; push_cast; ring
    rcases mul_eq_zero.1 e2 with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0
  exact crossZ_ne i j k hij hjk hik (by exact_mod_cast hc)

/-- Four concyclic points `(aᵢ, bᵢ s)` with `s² = D` have zero concyclicity determinant. -/
lemma cospherical_det {a1 a2 a3 a4 b1 b2 b3 b4 s D : ℝ} (hs : s ^ 2 = D)
    (h : Cospherical ({!₂[a1, b1 * s], !₂[a2, b2 * s], !₂[a3, b3 * s], !₂[a4, b4 * s]} :
      Set ℝ²)) :
    (a2 - a1) * ((b3 - b1) * ((a4 ^ 2 + D * b4 ^ 2) - (a1 ^ 2 + D * b1 ^ 2))
      - (b4 - b1) * ((a3 ^ 2 + D * b3 ^ 2) - (a1 ^ 2 + D * b1 ^ 2)))
    - (b2 - b1) * ((a3 - a1) * ((a4 ^ 2 + D * b4 ^ 2) - (a1 ^ 2 + D * b1 ^ 2))
      - (a4 - a1) * ((a3 ^ 2 + D * b3 ^ 2) - (a1 ^ 2 + D * b1 ^ 2)))
    + ((a2 ^ 2 + D * b2 ^ 2) - (a1 ^ 2 + D * b1 ^ 2)) * ((a3 - a1) * (b4 - b1)
      - (a4 - a1) * (b3 - b1)) = 0 := by
  obtain ⟨c, R, hc⟩ := h
  have key : ∀ a b : ℝ, dist (!₂[a, b * s] : ℝ²) c = R →
      (a - c 0) ^ 2 + (b * s - c 1) ^ 2 = R ^ 2 := by
    intro a b hd
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    rw [← hd, Real.sq_sqrt (by positivity)]
  have e1 := key a1 b1 (hc _ (by simp))
  have e2 := key a2 b2 (hc _ (by simp))
  have e3 := key a3 b3 (hc _ (by simp))
  have e4 := key a4 b4 (hc _ (by simp))
  set u := c 0
  set w := c 1
  linear_combination
    ((a3 - a1) * (b4 - b1) - (a4 - a1) * (b3 - b1)) * (e2 - e1)
    - ((a2 - a1) * (b4 - b1) - (a4 - a1) * (b2 - b1)) * (e3 - e1)
    + ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) * (e4 - e1)
    - (((a3 - a1) * (b4 - b1) - (a4 - a1) * (b3 - b1)) * (b2 ^ 2 - b1 ^ 2)
      - ((a2 - a1) * (b4 - b1) - (a4 - a1) * (b2 - b1)) * (b3 ^ 2 - b1 ^ 2)
      + ((a2 - a1) * (b3 - b1) - (a3 - a1) * (b2 - b1)) * (b4 ^ 2 - b1 ^ 2)) * hs

lemma P_eq (i : Fin 7) : P i = !₂[(X i : ℝ) / 44540, ((Y i : ℝ) / 44540) * √2002] := by
  simp only [P]; congr 2; ring_nf

lemma not_cospherical_P {i j k l : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬ Cospherical ({P i, P j, P k, P l} : Set ℝ²) := by
  intro h
  rw [P_eq, P_eq, P_eq, P_eq] at h
  have e := cospherical_det sqrt2002_sq h
  have hd : ((detZ i j k l : ℤ) : ℝ) = 0 := by
    have e2 : ((detZ i j k l : ℤ) : ℝ) / 44540 ^ 4 = 0 := by
      rw [← e]; simp only [detZ, NZ]; push_cast; ring
    simpa using e2
  exact detZ_ne i j k l hij hik hil hjk hjl hkl (by exact_mod_cast hd)

/-- The witness set. -/
def S : Set ℝ² := Set.range P

lemma S_ncard : S.ncard = 7 := by
  rw [S, Set.ncard_range_of_injective P_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

lemma S_nonTrilinear : NonTrilinear S := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk hik
  exact not_collinear_P (fun h => hij (h ▸ rfl)) (fun h => hjk (h ▸ rfl))
    (fun h => hik (h ▸ rfl))

lemma S_not_cospherical (Q : Set ℝ²) (hQ : Q ⊆ S ∧ Q.ncard = 4) : ¬ Cospherical Q := by
  obtain ⟨hsub, hcard⟩ := hQ
  have hfin : Q.Finite := (Set.finite_range P).subset hsub
  obtain ⟨T, rfl⟩ := hfin.exists_finset_coe
  rw [Set.ncard_coe_finset] at hcard
  obtain ⟨a, t, hat, rfl, ht⟩ := Finset.card_eq_succ.1 hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 ht
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hat
  obtain ⟨hax, hay, haz⟩ := hat
  have mem : ∀ p ∈ (insert a {x, y, z} : Finset ℝ²), ∃ i, P i = p := fun p hp => hsub hp
  obtain ⟨i, rfl⟩ := mem a (by simp)
  obtain ⟨j, rfl⟩ := mem x (by simp)
  obtain ⟨k, rfl⟩ := mem y (by simp)
  obtain ⟨l, rfl⟩ := mem z (by simp)
  have ne : ∀ {m n : Fin 7}, P m ≠ P n → m ≠ n := fun h e => h (e ▸ rfl)
  have := not_cospherical_P (ne hax) (ne hay) (ne haz) (ne hxy) (ne hxz) (ne hyz)
  simpa using this

lemma S_pairwise : S.Pairwise fun p₁ p₂ => dist p₁ p₂ ∈ Set.range Int.cast := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact ⟨dtab i j, (dist_P i j).symm⟩

/-- **Erdős #213, Kreisel–Kurz**: seven points of the plane, no three on a line, no four on a
circle, with integer pairwise distances. -/
theorem KK08 : Erdos213For 7 :=
  ⟨S, Set.finite_range P, S_ncard, S_nonTrilinear, S_not_cospherical, S_pairwise⟩

end

end ErdosSwarm.Erdos213
