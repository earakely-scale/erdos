import ErdosSwarm.Erdos5TwoPrimeStarts
import ErdosSwarm.Erdos5PrimePairSelberg

/-!
# Erdős #5: a quadratic upper bound for short windows with two primes

Write `P(x, H)` for the number of primes in `(x, x + H]`. This file proves that the second factorial
moment of `P(x, ⌊c log X⌋)` over `x < X` is `O(c² X)`, with an absolute constant, and that the
integers `x` with two distinct primes in `(x, x + c log x]` (the set `twoPrimeStarts c`) have upper
natural density `O(c²)`. Both bounds are unconditional and use the same constant
`C = 2 · 9 · 80001`.

* `sum_choose_two_card_primes_Ioc_le` (finite): each pair `p < q` of primes in `(x, x + H]` has
  shift `0 < q - p ≤ H`, and a prime pair `(p, p + h)` lies in at most `H` windows `(x, x + H]` with
  `x < X`. So `∑_{x < X} C(P(x, H), 2) ≤ H · ∑_{0 < h ≤ H} primePairCount (X + H) h`.
* The accepted Selberg bound `primePairBound_primePairWeight` gives
  `primePairCount Y h ≤ 80001 · W(h) · Y / (log Y)²` for large `Y` and `0 < h ≤ (log Y)²`, and
  `sum_primePairWeight_Ioc_le` gives `∑_{0 < h ≤ H} W(h) ≤ 6H + 3(1 + log H) ≤ 9H`. With
  `H ≤ c log X ≤ c log (X + H)` and `X + H ≤ 2X` this is `exists_sum_choose_two_le`.
* A start `x < X` of `twoPrimeStarts c` has `P(x, ⌊c log X⌋) ≥ 2` since `log x ≤ log X`, so it
  contributes at least one to the moment (`card_twoPrimeStarts_le_sum_choose_two`). This gives
  `twoPrimeWindows_quadratic_bound`.
* A window with at least three primes contributes `C(3, 2) = 3`
  (`eventually_three_mul_card_threePrimeWindows_le`).
-/

open Filter Finset Real
open scoped Classical

namespace ErdosSwarm.Erdos5

/-- Each point `p` lies in at most `H` windows `(x, x + H]`, and only windows with `x < X`
are counted, so `p < X + H`. -/
private theorem sum_card_filter_Ioc_le (Q : ℕ → Prop) [DecidablePred Q] (X H : ℕ) :
    ∑ x ∈ range X, ((Ioc x (x + H)).filter Q).card ≤
      H * ((range (X + H + 1)).filter Q).card := by
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := range X)
    (t := (range (X + H + 1)).filter Q) (r := fun x p => x < p ∧ p ≤ x + H)
  have hleft : ∀ x ∈ range X, ((Ioc x (x + H)).filter Q) =
      ((range (X + H + 1)).filter Q).bipartiteAbove (fun x p => x < p ∧ p ≤ x + H) x := by
    intro x hx
    have hxX := mem_range.mp hx
    ext p
    simp only [bipartiteAbove, mem_filter, mem_Ioc, mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, hq⟩
      exact ⟨⟨by omega, hq⟩, h1, h2⟩
    · rintro ⟨⟨-, hq⟩, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hq⟩
  rw [sum_congr rfl fun x hx => congrArg card (hleft x hx), hdc, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  calc ((range X).bipartiteBelow (fun x p => x < p ∧ p ≤ x + H) p).card
      ≤ (Ico (p - H) p).card := by
        refine card_le_card fun x hx => ?_
        simp only [bipartiteBelow, mem_filter, mem_range] at hx
        simp only [mem_Ico]
        omega
    _ ≤ H := by rw [Nat.card_Ico]; omega

/-- A pair of primes in `(x, x + H]` is a prime pair `(p, p + h)` with `0 < h ≤ H`. -/
private theorem choose_two_card_primes_Ioc_le (x H : ℕ) :
    ((Ioc x (x + H)).filter Nat.Prime).card.choose 2 ≤
      ∑ h ∈ Ioc 0 H, ((Ioc x (x + H)).filter fun p => p.Prime ∧ (p + h).Prime).card := by
  set S := (Ioc x (x + H)).filter Nat.Prime with hS
  rw [← Sym2.card_image_offDiag]
  let T := (Ioc 0 H).sigma fun h => S.filter fun p => p + h ∈ S
  have hT : T.card ≤
      ∑ h ∈ Ioc 0 H, ((Ioc x (x + H)).filter fun p => p.Prime ∧ (p + h).Prime).card := by
    rw [card_sigma]
    refine sum_le_sum fun h _ => card_le_card fun p hp => ?_
    simp only [hS, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨hp.1.1, hp.1.2, hp.2.2⟩
  refine le_trans (card_le_card_of_surjOn (fun hp : (_ : ℕ) × ℕ => s(hp.2, hp.2 + hp.1)) ?_) hT
  intro z hz
  simp only [coe_image, Set.mem_image, mem_coe, mem_offDiag] at hz
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, rfl⟩ := hz
  have ha' := ha
  have hb' := hb
  simp only [hS, mem_filter, mem_Ioc] at ha' hb'
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · refine ⟨⟨b - a, a⟩, ?_, ?_⟩
    · simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Ioc, mem_filter]
      refine ⟨⟨by omega, by omega⟩, ha, ?_⟩
      rwa [show a + (b - a) = b by omega]
    · simp only [Function.uncurry_apply_pair]
      rw [show a + (b - a) = b by omega]
  · refine ⟨⟨a - b, b⟩, ?_, ?_⟩
    · simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_Ioc, mem_filter]
      refine ⟨⟨by omega, by omega⟩, hb, ?_⟩
      rwa [show b + (a - b) = a by omega]
    · simp only [Function.uncurry_apply_pair]
      rw [show b + (a - b) = a by omega, Sym2.eq_swap]

/-- **Finite pair count.** The second factorial moment of the number of primes in the windows
`(x, x + H]`, `x < X`, is at most `H` times the number of prime pairs `(p, p + h)` with
`p ≤ X + H` and `0 < h ≤ H`. -/
theorem sum_choose_two_card_primes_Ioc_le (X H : ℕ) :
    ∑ x ∈ range X, ((Ioc x (x + H)).filter Nat.Prime).card.choose 2 ≤
      H * ∑ h ∈ Ioc 0 H, primePairCount (X + H) h := by
  calc ∑ x ∈ range X, ((Ioc x (x + H)).filter Nat.Prime).card.choose 2
      ≤ ∑ x ∈ range X, ∑ h ∈ Ioc 0 H,
          ((Ioc x (x + H)).filter fun p => p.Prime ∧ (p + h).Prime).card :=
        sum_le_sum fun x _ => choose_two_card_primes_Ioc_le x H
    _ = ∑ h ∈ Ioc 0 H, ∑ x ∈ range X,
          ((Ioc x (x + H)).filter fun p => p.Prime ∧ (p + h).Prime).card := sum_comm
    _ ≤ ∑ h ∈ Ioc 0 H, H * primePairCount (X + H) h :=
        sum_le_sum fun h _ => sum_card_filter_Ioc_le (fun p => p.Prime ∧ (p + h).Prime) X H
    _ = H * ∑ h ∈ Ioc 0 H, primePairCount (X + H) h := (mul_sum ..).symm

/-- The weight sum over the first `H` shifts, multiplied by `H`, is at most `9 H²`. -/
private theorem mul_sum_primePairWeight_le (H : ℕ) :
    (H : ℝ) * ∑ h ∈ Ioc 0 H, primePairWeight h ≤ 9 * (H : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp
  have hsum := sum_primePairWeight_Ioc_le 0 H
  simp only [zero_add, Nat.cast_zero] at hsum
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hlog : Real.log H ≤ H - 1 := Real.log_le_sub_one_of_pos hHr
  have h9 : ∑ h ∈ Ioc 0 H, primePairWeight h ≤ 9 * H := by linarith
  nlinarith

/-- **Quadratic factorial moment.** One absolute constant bounds, for every `c > 0` and all large
`X`, the sum over `x < X` of `C(P(x, ⌊c log X⌋), 2)` by `C c² X`. -/
theorem exists_sum_choose_two_le :
    ∃ C > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
      ∑ x ∈ range X,
        ((((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ) ≤
          C * c ^ 2 * X := by
  refine ⟨2 * 9 * 80001, by norm_num, fun c hc => ?_⟩
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp primePairBound_primePairWeight
  have hlogX : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ X : ℕ in atTop, c * Real.log X ≤ X := by
    have h := Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h2 := (h.def (show (0 : ℝ) < c⁻¹ by positivity))
    filter_upwards [h2, eventually_gt_atTop 0] with X hX hX0
    simp only [Function.comp_apply, id, Real.norm_eq_abs] at hX
    have hX0' : (0 : ℝ) < X := by exact_mod_cast hX0
    rw [abs_of_pos hX0'] at hX
    have := le_abs_self (Real.log X)
    calc c * Real.log X ≤ c * (c⁻¹ * X) := by gcongr; exact this.trans hX
      _ = X := by field_simp
  filter_upwards [eventually_ge_atTop Y₀, hlogX.eventually_ge_atTop c, hsmall] with X hXY0 hcX hXbig
  set H := ⌊c * Real.log X⌋₊ with hHdef
  have hlogpos : 0 < Real.log X := hc.trans_le hcX
  have hX1 : (1 : ℝ) < X := by
    by_contra h
    have : Real.log X ≤ 0 := Real.log_nonpos (Nat.cast_nonneg _) (not_lt.mp h)
    linarith
  have hXpos : (0 : ℝ) < X := by linarith
  have hHle : (H : ℝ) ≤ c * Real.log X := Nat.floor_le (by positivity)
  have hXY : Real.log X ≤ Real.log ((X + H : ℕ) : ℝ) :=
    Real.log_le_log hXpos (by exact_mod_cast Nat.le_add_right X H)
  set L := Real.log ((X + H : ℕ) : ℝ) with hLdef
  have hLpos : 0 < L := hlogpos.trans_le hXY
  have hHL : (H : ℝ) ≤ c * L := hHle.trans (by gcongr)
  have hHsq : (H : ℝ) ≤ L ^ 2 := by
    calc (H : ℝ) ≤ c * Real.log X := hHle
      _ ≤ Real.log X * Real.log X := by gcongr
      _ ≤ L * L := by gcongr
      _ = L ^ 2 := by ring
  have hYle : ((X + H : ℕ) : ℝ) ≤ 2 * X := by push_cast; linarith
  have hpair := hY₀ (X + H) (le_trans hXY0 (Nat.le_add_right X H))
  have hsumpair : (∑ h ∈ Ioc 0 H, (primePairCount (X + H) h : ℝ)) ≤
      80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * ∑ h ∈ Ioc 0 H, primePairWeight h := by
    rw [mul_sum]
    refine sum_le_sum fun h hh => ?_
    obtain ⟨hh0, hhH⟩ := mem_Ioc.mp hh
    have := hpair h hh0 ((Nat.cast_le.mpr hhH).trans hHsq)
    calc (primePairCount (X + H) h : ℝ) ≤ 80001 * primePairWeight h * ((X + H : ℕ) : ℝ) / L ^ 2 :=
          this
      _ = 80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * primePairWeight h := by ring
  have hfin := sum_choose_two_card_primes_Ioc_le X H
  have hfin' : (∑ x ∈ range X,
      ((((Ioc x (x + H)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ)) ≤
        (H : ℝ) * ∑ h ∈ Ioc 0 H, (primePairCount (X + H) h : ℝ) := by
    exact_mod_cast hfin
  have hK : 0 ≤ 80001 * ((X + H : ℕ) : ℝ) / L ^ 2 := by positivity
  have hW := mul_sum_primePairWeight_le H
  calc (∑ x ∈ range X, ((((Ioc x (x + H)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ))
      ≤ (H : ℝ) * ∑ h ∈ Ioc 0 H, (primePairCount (X + H) h : ℝ) := hfin'
    _ ≤ (H : ℝ) * (80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * ∑ h ∈ Ioc 0 H, primePairWeight h) :=
        mul_le_mul_of_nonneg_left hsumpair (Nat.cast_nonneg _)
    _ = 80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * ((H : ℝ) * ∑ h ∈ Ioc 0 H, primePairWeight h) := by
        ring
    _ ≤ 80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * (9 * (H : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hW hK
    _ ≤ 80001 * ((X + H : ℕ) : ℝ) / L ^ 2 * (9 * (c * L) ^ 2) := by
        gcongr
    _ = 80001 * 9 * c ^ 2 * ((X + H : ℕ) : ℝ) := by
        field_simp
    _ ≤ 80001 * 9 * c ^ 2 * (2 * X) := by gcongr
    _ = 2 * 9 * 80001 * c ^ 2 * X := by ring

/-- A start `x < X` of `twoPrimeStarts c` has two primes in `(x, x + ⌊c log X⌋]`, so the count of
such starts is at most the second factorial moment. -/
theorem card_twoPrimeStarts_le_sum_choose_two (c : ℝ) (hc : 0 ≤ c) (X : ℕ) :
    ((range X).filter (· ∈ twoPrimeStarts c)).card ≤
      ∑ x ∈ range X, ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 := by
  rw [card_filter]
  refine sum_le_sum fun x hx => ?_
  split_ifs with hT
  · obtain ⟨p, q, hp, hq, hxp, hpq, hend⟩ := hT
    have hxX : x < X := mem_range.mp hx
    have hlog : Real.log x ≤ Real.log X := by
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg X
      · exact Real.log_le_log (by exact_mod_cast hx0) (by exact_mod_cast hxX.le)
    have hqx : ((q - x : ℕ) : ℝ) ≤ c * Real.log X := by
      rw [Nat.cast_sub (hxp.trans hpq).le]
      nlinarith
    have hqH : q ≤ x + ⌊c * Real.log X⌋₊ := by
      have := Nat.le_floor hqx
      omega
    have h2 : 1 < ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card := by
      rw [one_lt_card]
      refine ⟨p, ?_, q, ?_, hpq.ne⟩
      · simp only [mem_filter, mem_Ioc]
        exact ⟨⟨hxp, by omega⟩, hp⟩
      · simp only [mem_filter, mem_Ioc]
        exact ⟨⟨by omega, hqH⟩, hq⟩
    calc 1 = (2 : ℕ).choose 2 := by decide
      _ ≤ _ := Nat.choose_le_choose 2 h2
  · exact Nat.zero_le _

/-- **Erdős #5, upper bound.** One absolute constant `C > 0` gives, for every `c > 0`, both the
quadratic factorial-moment bound for windows `(x, x + ⌊c log X⌋]` at all large `X` and the upper
density bound `C c²` for the starts of intervals `(x, x + c log x]` containing two primes. -/
theorem twoPrimeWindows_quadratic_bound :
    ∃ C > (0 : ℝ), ∀ c > (0 : ℝ),
      (∀ᶠ X : ℕ in atTop,
        ∑ x ∈ range X,
          ((((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 : ℕ) : ℝ) ≤
            C * c ^ 2 * X) ∧
      (twoPrimeStarts c).upperDensity Set.univ ≤ C * c ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_choose_two_le
  refine ⟨C, hC, fun c hc => ⟨hsum c hc, ?_⟩⟩
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun _ => by positivity)
  filter_upwards [hsum c hc, eventually_gt_atTop 0] with X hX hX0
  rw [partialDensity_univ_eq, div_le_iff₀ (by exact_mod_cast hX0)]
  refine le_trans ?_ hX
  have := card_twoPrimeStarts_le_sum_choose_two c hc.le X
  exact_mod_cast this

/-- **Three primes.** A window with at least three primes contributes `C(3, 2) = 3` to the
factorial moment, so with the same constant `3 · #{x < X : P(x, ⌊c log X⌋) ≥ 3} ≤ C c² X`
eventually. -/
theorem eventually_three_mul_card_threePrimeWindows_le :
    ∃ C > (0 : ℝ), ∀ c > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
      3 * (((range X).filter fun x =>
          3 ≤ ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card).card : ℝ) ≤
        C * c ^ 2 * X := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_choose_two_le
  refine ⟨C, hC, fun c hc => ?_⟩
  filter_upwards [hsum c hc] with X hX
  refine le_trans ?_ hX
  have hnat : 3 * ((range X).filter fun x =>
      3 ≤ ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card).card ≤
        ∑ x ∈ range X, ((Ioc x (x + ⌊c * Real.log X⌋₊)).filter Nat.Prime).card.choose 2 := by
    rw [card_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    split_ifs with h3
    · calc 3 * 1 = (3 : ℕ).choose 2 := by decide
        _ ≤ _ := Nat.choose_le_choose 2 h3
    · simp
  exact_mod_cast hnat

end ErdosSwarm.Erdos5
