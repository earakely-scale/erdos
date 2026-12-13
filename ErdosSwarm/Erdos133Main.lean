import FormalConjectures.ErdosProblems.«133»

/-!
# Erdős Problem 133: `f(n)/√n` does not tend to infinity

`Erdos133.f n` is the least `d` such that some triangle-free graph on `Fin n` with diameter `2`
has all degrees `≤ d`. We prove the main statement `Erdos133.erdos_133`:
`¬ Tendsto (fun n ↦ f n / √n) atTop atTop`.

Construction. Let `p` be a prime with `p ≡ 11 (mod 12)`, and let
`S = {(a, b) ∈ 𝔽_p² : a ≠ 0, b = a² or b = -a²}` (so `S = P ∪ -P` for the punctured parabola
`P = {(x, x²) : x ≠ 0}`, and `S = -S`). The Cayley graph of `𝔽_p × 𝔽_p` with connection set `S`
(`u ~ v` iff `v - u ∈ S`), carried to `Fin (p * p)` by an equivalence (`cay`), has all degrees
`≤ 2p`, and:

* it is triangle-free, since `S + S` misses `S` (`not_inS_add`). For `x = (a, ±a²)`,
  `y = (b, ±b²)` and `x + y = (a + b, ±(a + b)²)`, equal signs give `2ab = 0`; the signs `+, +`
  against `-` (or `-, -` against `+`) give `a² + ab + b² = 0`, so `a³ = b³`, and as `3 ∤ p - 1`
  cubing is injective, so `a = b` and `3a² = 0`; mixed signs give `2a(a + b) = 0` or
  `2b(a + b) = 0`.
* it has diameter `2`: every `z ≠ 0` lies in `S` or in `S + S` (`inS_or_add`). For `z = (d, e)`
  with `d ≠ 0` and `e ≠ ±d²`, put `s = e/d`; then `((s + d)/2, ((s + d)/2)²)` and
  `(-(s - d)/2, -((s - d)/2)²)` lie in `S` and add up to `(d, e)`. For `z = (0, e)`, as `-1` is
  not a square (`p ≡ 3 mod 4`), `e/2` or `-(e/2)` is a square `c²`, and `(c, ±c²) + (-c, ±c²) = z`.
  The vertices `(0, 0)` and `(0, 1)` are not adjacent.

So `f(p²) ≤ 2p` (`f_mul_self_le`), i.e. `f(p²)/√(p²) ≤ 2`, for infinitely many primes `p`
(Dirichlet's theorem, Mathlib's `Nat.forall_exists_prime_gt_and_eq_mod`).
-/

namespace ErdosSwarm.Erdos133

open SimpleGraph Finset Filter

/-- The connection set `S = {(a, b) : a ≠ 0, b = a² or b = -a²}`. -/
def InS {p : ℕ} (w : ZMod p × ZMod p) : Prop := w.1 ≠ 0 ∧ (w.2 = w.1 ^ 2 ∨ w.2 = -w.1 ^ 2)

/-- `S = -S`. -/
theorem inS_neg {p : ℕ} (w : ZMod p × ZMod p) : InS (-w) ↔ InS w := by
  simp only [InS, Prod.fst_neg, Prod.snd_neg, neg_sq, ne_eq, neg_eq_zero]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inr (by rw [← h2, neg_neg])⟩
    · exact ⟨h1, Or.inl (neg_inj.1 h2)⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, Or.inr (by rw [h2])⟩
    · exact ⟨h1, Or.inl (by rw [h2, neg_neg])⟩

section field

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_ne_zero_of_mod (h : p % 12 = 11) : (2 : ZMod p) ≠ 0 := by
  intro h2
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this
  omega

theorem three_ne_zero_of_mod (h : p % 12 = 11) : (3 : ZMod p) ≠ 0 := by
  intro h3
  have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h3
  rw [ZMod.natCast_eq_zero_iff] at this
  have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 this
  omega

/-- As `3 ∤ p - 1`, `a³ = b³` forces `a = b` for nonzero `a`, `b`. -/
theorem eq_of_cube_eq (h : p % 12 = 11) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ^ 3 = b ^ 3) : a = b := by
  obtain ⟨k, hk⟩ : ∃ k, p - 1 = 3 * k + 1 := ⟨p / 3, by omega⟩
  have hpa := ZMod.pow_card_sub_one_eq_one ha
  have hpb := ZMod.pow_card_sub_one_eq_one hb
  rw [hk, pow_succ, pow_mul, hab] at hpa
  rw [hk, pow_succ, pow_mul] at hpb
  have hne : (b ^ 3) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hb)
  exact mul_left_cancel₀ hne (hpa.trans hpb.symm)

/-- `S + S` is disjoint from `S`, so the Cayley graph is triangle-free. -/
theorem not_inS_add (h : p % 12 = 11) {x y : ZMod p × ZMod p} (hx : InS x) (hy : InS y) :
    ¬ InS (x + y) := by
  rintro ⟨hs, hz⟩
  obtain ⟨ha, hx⟩ := hx
  obtain ⟨hb, hy⟩ := hy
  simp only [Prod.fst_add, Prod.snd_add] at hs hz
  have h2 := two_ne_zero_of_mod h
  have h3 := three_ne_zero_of_mod h
  have key : 2 * (x.1 * y.1) = 0 ∨ 2 * (x.1 ^ 2 + x.1 * y.1 + y.1 ^ 2) = 0 ∨
      2 * (x.1 * (x.1 + y.1)) = 0 ∨ 2 * (y.1 * (x.1 + y.1)) = 0 := by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      rw [hx, hy] at hz
    · exact Or.inl (by linear_combination -hz)
    · exact Or.inr (Or.inl (by linear_combination hz))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination -hz)))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination hz)))
    · exact Or.inr (Or.inr (Or.inl (by linear_combination -hz)))
    · exact Or.inr (Or.inr (Or.inr (by linear_combination hz)))
    · exact Or.inr (Or.inl (by linear_combination -hz))
    · exact Or.inl (by linear_combination hz)
  rcases key with h' | h' | h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact h2 h''
    · rcases mul_eq_zero.1 h'' with h''' | h'''
      · exact ha h'''
      · exact hb h'''
  · have heq := (mul_eq_zero.1 h').resolve_left h2
    have h3eq : x.1 ^ 3 = y.1 ^ 3 := by linear_combination (x.1 - y.1) * heq
    have hxy := eq_of_cube_eq h ha hb h3eq
    have h0 : 3 * y.1 ^ 2 = 0 := by rw [hxy] at heq; linear_combination heq
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact h3 h0
    · exact hb (pow_eq_zero_iff (by norm_num) |>.1 h0)
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact h2 h''
    · rcases mul_eq_zero.1 h'' with h''' | h'''
      · exact ha h'''
      · exact hs h'''
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact h2 h''
    · rcases mul_eq_zero.1 h'' with h''' | h'''
      · exact hb h'''
      · exact hs h'''

/-- For `p ≡ 3 (mod 4)`, `t` or `-t` is a square. -/
theorem isSquare_or_isSquare_neg (h : p % 12 = 11) (t : ZMod p) : IsSquare t ∨ IsSquare (-t) := by
  by_cases ht : t = 0
  · exact Or.inl ⟨0, by simp [ht]⟩
  by_contra! hc
  obtain ⟨h1, h2⟩ := hc
  have hχ1 := quadraticChar_neg_one_iff_not_isSquare.2 h1
  have hχ2 := quadraticChar_neg_one_iff_not_isSquare.2 h2
  have hχ : quadraticChar (ZMod p) (-1) = 1 := by
    have := map_mul (quadraticChar (ZMod p)) (-1) t
    rw [neg_one_mul, hχ1, hχ2] at this
    linarith
  have hsq := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 one_ne_zero)).1 hχ
  exact ZMod.exists_sq_eq_neg_one_iff.1 hsq (by omega)

/-- Every nonzero element lies in `S` or in `S + S`, so the Cayley graph has diameter `≤ 2`. -/
theorem inS_or_add (h : p % 12 = 11) {z : ZMod p × ZMod p} (hz : z ≠ 0) :
    InS z ∨ ∃ x y, InS x ∧ InS y ∧ x + y = z := by
  obtain ⟨d, e⟩ := z
  have h2 := two_ne_zero_of_mod h
  have hinv : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
  by_cases hd : d = 0
  · subst hd
    have he : e ≠ 0 := by rintro rfl; exact hz rfl
    right
    rcases isSquare_or_isSquare_neg h (e / 2) with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact he (by linear_combination 2 * hc - e * hinv)
      refine ⟨(c, c ^ 2), (-c, c ^ 2), ⟨hc0, Or.inl rfl⟩, ⟨neg_ne_zero.2 hc0, Or.inl (by ring)⟩, ?_⟩
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add]
      linear_combination -2 * hc + e * hinv
    · have hc0 : c ≠ 0 := by
        rintro rfl
        exact he (by linear_combination -2 * hc - e * hinv)
      refine ⟨(c, -c ^ 2), (-c, -c ^ 2), ⟨hc0, Or.inr rfl⟩, ⟨neg_ne_zero.2 hc0, Or.inr (by ring)⟩,
        ?_⟩
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_add]
      linear_combination 2 * hc + e * hinv
  · by_cases he : e = d ^ 2 ∨ e = -d ^ 2
    · exact Or.inl ⟨hd, he⟩
    right
    push Not at he
    obtain ⟨he1, he2⟩ := he
    set s := e / d with hs_def
    have hs : s * d = e := div_mul_cancel₀ e hd
    have hsd1 : s + d ≠ 0 := by
      intro h0
      exact he2 (by linear_combination -hs + d * h0)
    have hsd2 : s - d ≠ 0 := by
      intro h0
      exact he1 (by linear_combination -hs + d * h0)
    refine ⟨((s + d) / 2, ((s + d) / 2) ^ 2), (-((s - d) / 2), -((s - d) / 2) ^ 2),
      ⟨div_ne_zero hsd1 h2, Or.inl rfl⟩,
      ⟨neg_ne_zero.2 (div_ne_zero hsd2 h2), Or.inr (by ring)⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      linear_combination d * hinv
    · simp only [Prod.snd_add]
      linear_combination hs + s * d * (2 * 2⁻¹ + 1) * hinv

variable (p) in
/-- An equivalence `𝔽_p × 𝔽_p ≃ Fin (p * p)`. -/
noncomputable def eqv : ZMod p × ZMod p ≃ Fin (p * p) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, ZMod.card])

variable (p) in
/-- The Cayley graph of `𝔽_p × 𝔽_p` with connection set `S`, on `Fin (p * p)`. -/
noncomputable def cay : SimpleGraph (Fin (p * p)) :=
  SimpleGraph.fromRel fun i j => InS ((eqv p).symm j - (eqv p).symm i)

theorem cay_adj {i j : Fin (p * p)} :
    (cay p).Adj i j ↔ InS ((eqv p).symm j - (eqv p).symm i) := by
  rw [cay, fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rw [← inS_neg, neg_sub]; exact h
  · intro h
    refine ⟨fun hij => ?_, Or.inl h⟩
    subst hij
    exact h.1 (by simp)

/-- The Cayley graph is triangle-free. -/
theorem cay_cliqueFree (h : p % 12 = 11) : (cay p).CliqueFree 3 := by
  intro s hs
  rw [is3Clique_iff] at hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hs
  rw [cay_adj] at hab hac hbc
  have := not_inS_add h hab hbc
  rw [show (eqv p).symm b - (eqv p).symm a + ((eqv p).symm c - (eqv p).symm b) =
    (eqv p).symm c - (eqv p).symm a by abel] at this
  exact this hac

/-- The Cayley graph has diameter `2`. -/
theorem cay_diam (h : p % 12 = 11) : (cay p).diam = 2 := by
  have hle : (cay p).ediam ≤ 2 := by
    rw [ediam_le_iff]
    intro u w
    by_cases huw : u = w
    · simp [huw]
    have hz : (eqv p).symm w - (eqv p).symm u ≠ 0 :=
      sub_ne_zero.2 fun h' => huw ((eqv p).symm.injective h'.symm)
    rcases inS_or_add h hz with hS | ⟨x, y, hx, hy, hxy⟩
    · rw [edist_eq_one_iff_adj.2 (cay_adj.2 hS)]; norm_num
    · have h1 : (cay p).Adj u (eqv p ((eqv p).symm u + x)) :=
        cay_adj.2 (by rw [Equiv.symm_apply_apply, add_sub_cancel_left]; exact hx)
      have h2 : (cay p).Adj (eqv p ((eqv p).symm u + x)) w := by
        rw [cay_adj, Equiv.symm_apply_apply]
        have : (eqv p).symm w - ((eqv p).symm u + x) = y := by
          calc (eqv p).symm w - ((eqv p).symm u + x)
              = ((eqv p).symm w - (eqv p).symm u) - x := by abel
            _ = y := by rw [← hxy]; abel
        rw [this]; exact hy
      calc (cay p).edist u w ≤ (Walk.cons h1 (Walk.cons h2 Walk.nil)).length := edist_le _
        _ = 2 := by simp
  have hne : (0 : ZMod p × ZMod p) ≠ (0, 1) := by simp [Prod.ext_iff]
  have hge : 2 ≤ (cay p).edist (eqv p 0) (eqv p (0, 1)) := by
    have hne0 : (cay p).edist (eqv p 0) (eqv p (0, 1)) ≠ 0 := by
      rw [Ne, edist_eq_zero_iff]
      exact fun h' => hne ((eqv p).injective h')
    have hne1 : (cay p).edist (eqv p 0) (eqv p (0, 1)) ≠ 1 := by
      rw [Ne, edist_eq_one_iff_adj, cay_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rintro ⟨h0, -⟩
      exact h0 (by simp)
    generalize (cay p).edist (eqv p 0) (eqv p (0, 1)) = x at hne0 hne1
    induction x using ENat.recTopCoe with
    | top => simp
    | coe x =>
      have : x ≠ 0 := by rintro rfl; exact hne0 rfl
      have : x ≠ 1 := by rintro rfl; exact hne1 rfl
      exact_mod_cast (show 2 ≤ x by omega)
  have : (cay p).ediam = 2 := le_antisymm hle (hge.trans edist_le_ediam)
  rw [diam, this]; rfl

open scoped Classical in
/-- Every vertex of the Cayley graph has degree at most `2p`. -/
theorem cay_degree_le (v : Fin (p * p)) : (cay p).degree v ≤ 2 * p := by
  rw [← card_neighborFinset_eq_degree]
  let g : ZMod p × Bool → Fin (p * p) := fun ab =>
    eqv p ((eqv p).symm v + (ab.1, if ab.2 then ab.1 ^ 2 else -ab.1 ^ 2))
  have hsub : (cay p).neighborFinset v ⊆ Finset.univ.image g := by
    intro w hw
    rw [mem_neighborFinset, cay_adj] at hw
    obtain ⟨-, h1 | h1⟩ := hw
    · refine mem_image.2 ⟨(((eqv p).symm w - (eqv p).symm v).1, true), mem_univ _, ?_⟩
      have : (((eqv p).symm w - (eqv p).symm v).1, ((eqv p).symm w - (eqv p).symm v).1 ^ 2) =
          (eqv p).symm w - (eqv p).symm v := Prod.ext rfl h1.symm
      simp only [g, if_true, this, add_sub_cancel, Equiv.apply_symm_apply]
    · refine mem_image.2 ⟨(((eqv p).symm w - (eqv p).symm v).1, false), mem_univ _, ?_⟩
      have : (((eqv p).symm w - (eqv p).symm v).1, -((eqv p).symm w - (eqv p).symm v).1 ^ 2) =
          (eqv p).symm w - (eqv p).symm v := Prod.ext rfl h1.symm
      simp only [g, Bool.false_eq_true, if_false, this, add_sub_cancel, Equiv.apply_symm_apply]
  calc ((cay p).neighborFinset v).card ≤ (Finset.univ.image g).card := card_le_card hsub
    _ ≤ (Finset.univ : Finset (ZMod p × Bool)).card := card_image_le
    _ = 2 * p := by simp [ZMod.card, mul_comm]

/-- `f(p²) ≤ 2p` for primes `p ≡ 11 (mod 12)`. -/
theorem f_mul_self_le (h : p % 12 = 11) : Erdos133.f (p * p) ≤ 2 * p := by
  classical
  exact Nat.sInf_le ⟨cay p, cay_cliqueFree h, cay_diam h, fun v => by convert cay_degree_le v⟩

end field

/-- **Erdős #133**: `f(n)/√n` does not tend to infinity. -/
theorem erdos_133 : type_of% @_root_.Erdos133.erdos_133 := by
  intro hT
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually_ge_atTop 3)
  have hu : IsUnit (11 : ZMod 12) := ⟨⟨11, 11, by decide, by decide⟩, rfl⟩
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu N
  have h12 : p % 12 = 11 := by
    have := congrArg ZMod.val hmod
    rw [ZMod.val_natCast] at this
    exact this
  have := Fact.mk hp
  have hf := f_mul_self_le h12
  have h3 : (3 : ℝ) ≤ (Erdos133.f (p * p) : ℝ) / √((p * p : ℕ) : ℝ) :=
    hN (p * p) (by nlinarith [hp.two_le])
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [show ((p * p : ℕ) : ℝ) = (p : ℝ) * p by push_cast; ring, Real.sqrt_mul_self hp0.le,
    le_div_iff₀ hp0] at h3
  have : (Erdos133.f (p * p) : ℝ) ≤ 2 * p := by exact_mod_cast hf
  linarith

end ErdosSwarm.Erdos133
