import ErdosSwarm.Erdos530Gap103.InitialCertificate
import ErdosSwarm.Erdos530Gap.Assembly

/-!
# The initial exceptional set for the 102/103 cover

For the `R = 32`, `s = 62` target of §5 of
`experiments/erdos530/upper-large-deficit/NOTES.md`, we use the same signed
collision inequality with a different certificate. The three tents in
`InitialWeights` give a bound on the missing weight plus the quadratic seed
energy. `InitialCertificate` pays for this energy and the local score together.
Write `m = √M`, `b = (31/16)m`, `E` for the seed energy, `Q` for the missing
weight and `F x` for the signed score. The two estimates are

* `E + 2Q ≤ 65.51 m² + |S| W(0)`,
* `73.03 m² < E + 2b F x` for every exceptional point in the left half.

Subtracting leaves `(73.03 − 65.51 − 2(31/16)²)m² = (39/3200)m²` to cover
the diagonal and the original seed-triple allowance `τ m / 10000`. This gives
`b + Q/b < F x − 100 τ m / 10000`, the hypothesis of `card_lt_of_collision`.
The window and exceptional-set counts originate in
[Phal and Gemini, §§3–4](https://github.com/shubhamphal/erdos-530/blob/42a01f6/paper/erdos_530.tex).
-/

namespace ErdosSwarm.Erdos530Gap103

open Finset ErdosSwarm.Erdos530Gap

noncomputable section

namespace Initial

private def shiftWeight (M : ℕ) (d : ℤ) : ℝ :=
  weight (decide (0 < d)) (80 * (d : ℝ) / M)

private def score (M : ℕ) (S : Finset ℕ) (x : ℕ) : ℝ :=
  ∑ a ∈ S, Row.envelope (shiftWeight M ((a : ℤ) - x))

private theorem collision {M : ℕ} {S B : Finset ℕ} (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hB : B ⊆ exceptional M tau S) :
    ∑ x ∈ B, (score M S x - 100 * (tau * Real.sqrt M / 10000)) ≤
      (B.card : ℝ) * (B.card - 1) + missing M S := by
  have h := weighted_signed_collision_le (shiftWeight M) (fun _ => weight_nonneg _ _)
    (fun _ => envelope_peak _ _) (by norm_num) hS hsid hB
  refine h.trans_eq (congrArg (_ + ·) (sum_congr rfl ?_))
  intro d hd
  have hp : (0 : ℤ) < d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hd).1).1
  simp only [shiftWeight, decide_eq_true hp, decide_eq_false (not_lt.mpr (neg_nonpos.mpr hp.le)),
    Int.cast_neg, Int.cast_natCast, mul_neg, neg_div, weight_neg, weight_add]

private theorem point_bounds {M a : ℕ} (ha : a ∈ host M) : 0 < point M a ∧ point M a < 80 := by
  obtain ⟨ha₀, haM⟩ := mem_Icc.mp ha
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have ha' : (a : ℝ) ≤ M := by exact_mod_cast haM
  have hM : 0 < (M : ℝ) := by linarith
  unfold point Row.position
  have h₀ : 0 < ((a : ℝ) - 1/2) / M := div_pos (by linarith) hM
  have h₁ : ((a : ℝ) - 1/2) / M < 1 := (div_lt_one hM).mpr (by linarith)
  constructor <;> linarith

/-- Translate the seed by less than one grid spacing, putting the centre at its
ceiling. The quadratic energy and every signed displacement are preserved. -/
private theorem local_quadratic {M x : ℕ} {S : Finset ℕ} (hM : 0 < M) (hS : S ⊆ host M)
    (hk : S.card = seedSize M tau) (hx : x ∈ exceptional M tau S) (hleft : 2*x ≤ M+1) :
    (7303/100 : ℝ) * (Real.sqrt M)^2 <
      (∑ a ∈ S, ∑ z ∈ S, W (point M a - point M z)) +
        2 * (31/16 : ℝ) * Real.sqrt M * score M S x := by
  let m := Real.sqrt M
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hm : 0 < m := Real.sqrt_pos.mpr hMR
  obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (mem_filter.mp hx).1
  let i := ⌈point M x⌉₊
  let y (a : ℕ) := point M a + (i - point M x)
  have hx₀ := (point_bounds hxH).1
  have hh : 2 * (x : ℝ) ≤ M + 1 := by exact_mod_cast hleft
  have hx₁ : point M x ≤ 40 := by
    have h : ((x : ℝ) - 1/2) / M ≤ 1/2 := (div_le_iff₀ hMR).mpr (by linarith only [hh])
    unfold point Row.position
    linarith only [h]
  have hi : i ≤ 40 := Nat.ceil_le.mpr (by exact_mod_cast hx₁)
  have hi₀ : point M x ≤ i := Nat.le_ceil _
  have hi₁ : (i : ℝ) < point M x + 1 := Nat.ceil_lt_add_one hx₀.le
  have dist (a : ℕ) : y a - i = 80 * (((a : ℤ) - x : ℤ) : ℝ) / M := by
    push_cast
    dsimp only [y]
    rw [show point M a + ((i : ℝ) - point M x) - i = point M a - point M x by ring, point_sub]
  have hy (a : ℕ) (ha : a ∈ S) : y a ∈ Set.Ico (0 : ℝ) 81 ∧ y a ≠ i := by
    obtain ⟨ha₀, ha₁⟩ := point_bounds (hS ha)
    refine ⟨⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩, ?_⟩
    intro he
    have hz := dist a
    rw [he, sub_self, eq_comm, div_eq_zero_iff, mul_eq_zero] at hz
    have hax : (a : ℤ) - x = 0 := by
      rcases hz with (h | h) | h
      · norm_num at h
      · exact_mod_cast h
      · exact (hMR.ne' h).elim
    have hax' : a = x := by omega
    exact hxS (hax' ▸ ha)
  have hmass : 31/32 ≤ (S.card : ℝ) * (1/m) := by
    have h : (1-tau) * m ≤ S.card := hk ▸ Nat.le_ceil _
    rw [mul_one_div]
    apply (le_div_iff₀ hm).mpr
    norm_num [tau] at h ⊢
    linarith only [h]
  have hl := seed_estimate S y (one_div_nonneg.mpr hm.le) hmass hi hy
  have hyz (a z : ℕ) : y a - y z = point M a - point M z := by dsimp only [y]; ring
  have hs (a : ℕ) : weight (decide ((i : ℝ) < y a)) (y a - i) = shiftWeight M ((a : ℤ) - x) := by
    have iff : (i : ℝ) < y a ↔ (0 : ℤ) < (a : ℤ) - x := by
      rw [← sub_pos, dist, div_pos_iff_of_pos_right hMR, mul_pos_iff_of_pos_left (by norm_num)]
      exact_mod_cast Iff.rfl
    simp only [shiftWeight, iff, dist]
  simp_rw [hyz, hs] at hl
  change (7303/100 : ℝ) < (1/m)^2 * _ + 2 * (31/16) * (1/m) * score M S x at hl
  have h := mul_lt_mul_of_pos_right hl (sq_pos_of_pos hm)
  field_simp [hm.ne'] at h
  change (7303/100 : ℝ) * m^2 < _ + 2 * (31/16 : ℝ) * m * score M S x
  linarith only [h]

theorem left_bound {M : ℕ} {S : Finset ℕ} (hm : 10^14 / tau^2 ≤ Real.sqrt M)
    (hS : S ⊆ host M) (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M tau) :
    (((exceptional M tau S).filter (fun x => 2*x ≤ M+1)).card : ℝ) <
      (31/16) * Real.sqrt M := by
  let m := Real.sqrt M
  have hlarge : (3000000 : ℝ) ≤ m := (by norm_num [tau] : (3000000 : ℝ) ≤ 10^14/tau^2).trans hm
  have hm₀ : 0 < m := lt_of_lt_of_le (by norm_num) hlarge
  have hM : 0 < M := by exact_mod_cast Real.sqrt_pos.mp hm₀
  have hm_sq : m^2 = M := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (S.card : ℝ) ≤ m := by
    have h : (S.card : ℝ) < (1-tau) * m + 1 :=
      hk ▸ Nat.ceil_lt_add_one (mul_nonneg (by norm_num [tau]) hm₀.le)
    norm_num [tau] at h
    linarith only [h, hlarge]
  have diag : (S.card : ℝ) * W 0 ≤ m^2 / 1000 := by
    norm_num [W, hat]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hm₀.le, hc, hm₀.le]
  have cap := energy_budget hM hS hsid
  rw [← hm_sq] at cap
  let b := (31/16 : ℝ) * m
  have hb : 0 < b := mul_pos (by norm_num) hm₀
  refine card_lt_of_collision (F := fun x => score M S x - 100 * (tau * m / 10000))
    (Q := missing M S) hb (missing_nonneg M S) ?_ ?_
  · intro x hx
    obtain ⟨hx, hleft⟩ := mem_filter.mp hx
    have hl := local_quadratic hM hS hk hx hleft
    change (7303/100 : ℝ) * m^2 < _ + 2 * (31/16 : ℝ) * m * score M S x at hl
    have h : missing M S < (score M S x - 100 * (tau * m / 10000) - b) * b := by
      dsimp only [b, tau]
      linarith only [hl, cap, diag, sq_nonneg m]
    change b + missing M S / b < _
    linarith only [(div_lt_iff₀ hb).mpr h]
  · intro B hB
    exact collision hS hsid (hB.trans (filter_subset _ _))

end Initial

/-- At deficit `1/32`, each half of the host has fewer than `62 τ √M` exceptional points. -/
theorem exceptional_card_32 {M : ℕ} {S : Finset ℕ}
    (hm : 10 ^ 14 / tau ^ 2 ≤ Real.sqrt M) (hS : S ⊆ host M)
    (hsid : IsSidon (S : Set ℕ)) (hk : S.card = seedSize M tau) :
    ((exceptional M tau S).card : ℝ) < 124 * tau * Real.sqrt M := by
  calc
    _ < 2 * ((31/16 : ℝ) * Real.sqrt M) :=
      exceptional_card_lt_of_left (Initial.left_bound hm) hS hsid hk
    _ = _ := by unfold tau; ring

end

end ErdosSwarm.Erdos530Gap103
