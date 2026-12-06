import ErdosSwarm.Erdos955ProgressionPrimeSieve
import ErdosSwarm.Erdos955ResidueIntervals
import ErdosSwarm.Erdos955SubpolynomialIntervalCovers

/-!
# Subpolynomial residue-masked interval covers for Erdős problem 955

Each interval may restrict the output to an arbitrary set of residues. The
fraction of allowed residues weights both the number of intervals and their
total radius. The modulus is fixed throughout a tail of multiplicative windows.

On a prime-cofactor row `n = m * p`, a reflected input residue `r` requires
`gcd(q,m) = gcd(q,r) = d` and fixes one prime class modulo `q/d`. The
progression sieve saves a factor of `φ(q/d)` in the length estimate. Exactly
that many cofactor classes occur modulo `q`, leaving a factor of `1/q` per
allowed residue. This gives a special case of #955.
-/

namespace ErdosSwarm.Erdos955

open Filter Finset
open _root_.Erdos955 (s)
open scoped Classical Topology ArithmeticFunction.sigma

/-- For every window and pair of budgets, a single modulus works at all
sufficiently large scales. The centers, radii and masks may vary with the scale. -/
def HasSubpolynomialResidueIntervalCover (A : Set ℕ) : Prop :=
  ∀ D : ℕ, 0 < D → ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∃ q : ℕ, 0 < q ∧ ∀ᶠ X : ℕ in atTop,
    ∃ C : Finset (ResidueInterval q), (∑ I ∈ C, I.weight) ≤ (X : ℝ) ^ κ ∧
      (∀ I ∈ C, 0 ≤ I.radius) ∧ (∑ I ∈ C, I.weight * I.radius) ≤ δ * X ∧
      ∀ m ∈ A, X < D * m → m ≤ D * X → ∃ I ∈ C, I.Matches m

-- In one class the first positive integer costs at most one. Quotients
-- k ≥ 1 contribute at most 1/(qk), with no repeated quotient in the class.
private theorem sum_inv_residue_le {q X r : ℕ} (hq : 0 < q) (S : Finset ℕ)
    (hS : S ⊆ Ioc 0 X) (hr : ∀ m ∈ S, m % q = r) :
    ∑ m ∈ S, (m : ℝ)⁻¹ ≤ 1 + (1 + Real.log X) / q := by
  let f (k : ℕ) : ℝ := if k = 0 then 1 else (k : ℝ)⁻¹ / q
  have hinj : Set.InjOn (· / q) (S : Set ℕ) := by
    intro m hm n hn heq
    change m / q = n / q at heq
    calc
      m = m % q + q * (m / q) := (Nat.mod_add_div ..).symm
      _ = n % q + q * (n / q) := by rw [hr m hm, hr n hn, heq]
      _ = n := Nat.mod_add_div ..
  have hweight (m : ℕ) (hm : m ∈ S) : (m : ℝ)⁻¹ ≤ f (m / q) := by
    have hm₀ := (mem_Ioc.mp (hS hm)).1
    by_cases h : m / q = 0
    · simp only [f, h, if_pos rfl]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast hm₀)
    have hk : 0 < (↑(m / q) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
    have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    simp only [f, if_neg h]
    rw [div_eq_mul_inv, ← mul_inv_rev]
    apply (inv_le_inv₀ (Nat.cast_pos.mpr hm₀) (mul_pos hqr hk)).mpr
    exact_mod_cast Nat.mul_div_le m q
  have hsub : S.image (· / q) ⊆ insert 0 (Icc 1 X) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    rcases Nat.eq_zero_or_pos (m / q) with h | h
    · exact h ▸ mem_insert_self ..
    · exact mem_insert_of_mem <| mem_Icc.mpr ⟨h, (Nat.div_le_self ..).trans (mem_Ioc.mp (hS hm)).2⟩
  calc
    _ ≤ ∑ m ∈ S, f (m / q) := sum_le_sum hweight
    _ = ∑ k ∈ S.image (· / q), f k := (sum_image hinj).symm
    _ ≤ ∑ k ∈ insert 0 (Icc 1 X), f k := sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => by dsimp [f]; split <;> positivity)
    _ = 1 + (∑ k ∈ Icc 1 X, (k : ℝ)⁻¹) / q := by
      rw [sum_insert (by simp), sum_div, show f 0 = 1 by simp [f]]
      congr 1
      apply sum_congr rfl
      exact fun k hk => if_neg (Nat.ne_of_gt (mem_Icc.mp hk).1)
    _ ≤ _ := by
      have h : ∑ k ∈ Icc 1 X, (k : ℝ)⁻¹ = (harmonic X : ℝ) := by simp [harmonic_eq_sum_Icc]
      rw [h]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (harmonic_le_one_add_log X) (Nat.cast_nonneg q))

/-- Positive integers with prescribed gcd occupy exactly `φ(q/d)` classes
modulo `q`. Summing reciprocals over any subset costs at most this many
copies of the single-class harmonic bound. -/
theorem sum_inv_gcd_class_le {q X d : ℕ} (hq : 0 < q) (hd : d ∣ q)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 X) (hg : ∀ m ∈ S, q.gcd m = d) :
    ∑ m ∈ S, (m : ℝ)⁻¹ ≤ (q / d).totient * (1 + (1 + Real.log X) / q) := by
  let R := (range q).filter fun r => q.gcd r = d
  have hmap (m : ℕ) (hm : m ∈ S) : m % q ∈ R := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    simpa only [Nat.gcd_comm q] using ((Nat.mod_modEq m q).gcd_eq.trans
      ((Nat.gcd_comm m q).trans (hg m hm)))
  calc
    _ = ∑ r ∈ R, ∑ m ∈ S with m % q = r, (m : ℝ)⁻¹ :=
      (sum_fiberwise_of_maps_to hmap (fun m => (m : ℝ)⁻¹)).symm
    _ ≤ ∑ _r ∈ R, (1 + (1 + Real.log X) / q) := sum_le_sum fun r _ =>
      sum_inv_residue_le hq _ (fun _ hm => hS (mem_filter.mp hm).1) (fun _ hm => (mem_filter.mp hm).2)
    _ = _ := by rw [sum_const, nsmul_eq_mul, show R.card = _ from (Nat.totient_div_of_dvd hd).symm]

private noncomputable def residueBandPrimes (X Y D q m r : ℕ) (I : ℝ × ℝ) : Finset ℕ :=
  (bandPrimes X Y D m I).filter fun p => m * p ≡ r [MOD q]

-- One prime in the row determines the reduced prime class for all the others.
private theorem card_residueBandPrimes_le {X Y D q m r : ℕ} (hq : 0 < q) (hY : 2 ≤ Y)
    (hDY : 2 * D ≤ Y) (hlog : 1 ≤ Real.log Y) (hm : 0 < m) (I : ℝ × ℝ) (hw : 0 ≤ I.2) :
    ((residueBandPrimes X Y D q m r I).card : ℝ) ≤
      (64 * D / Real.log Y) * I.2 / (q / q.gcd m).totient * (m : ℝ)⁻¹ +
        32 * q * Real.sqrt Y := by
  let P := residueBandPrimes X Y D q m r I
  let h := q / q.gcd m
  have hh : 0 < h := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hφ : 1 ≤ (h.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hlog₀ : 0 < Real.log Y := zero_lt_one.trans_le hlog
  rcases P.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · change (P.card : ℝ) ≤ _
    rw [he, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨haB, hamod⟩ := mem_filter.mp ha
  obtain ⟨u, H, hH, hband⟩ := exists_interval_for_bandPrimes hDY hm I ⟨a, haB⟩
  have hsub : P ⊆ (Ioc u (u + H)).filter fun p => p.Prime ∧ Y < p ∧ p ≡ a [MOD h] := by
    intro p hp
    obtain ⟨hB, hmod⟩ := mem_filter.mp hp
    obtain ⟨hpI, hp', hYp⟩ := mem_filter.mp (hband hB)
    exact mem_filter.mpr ⟨hpI, hp', hYp, (hmod.trans hamod.symm).cancel_left_div_gcd hq⟩
  have hden : 1 ≤ (h.totient : ℝ) * Real.log Y := one_le_mul_of_one_le_of_one_le hφ hlog
  have hqr : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Y by omega))
  have hround : 1 / ((h.totient : ℝ) * Real.log Y) ≤ (q : ℝ) * Real.sqrt Y :=
    (div_le_self zero_le_one hden).trans (one_le_mul_of_one_le_of_one_le hqr hsqrt)
  have hhq : (h : ℝ) * Real.sqrt Y ≤ (q : ℝ) * Real.sqrt Y :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self ..)) (Real.sqrt_nonneg _)
  calc
    (P.card : ℝ) ≤ _ := (Nat.cast_le.mpr (card_le_card hsub)).trans
      (card_prime_translated_progression_le hh hY u H a)
    _ ≤ 16 * ((4 * D * I.2 / m + 1) / (h.totient * Real.log Y) + q * Real.sqrt Y) := by
      gcongr
    _ = (64 * D / Real.log Y) * I.2 / h.totient * (m : ℝ)⁻¹ +
        16 * (1 / (h.totient * Real.log Y)) + 16 * (q * Real.sqrt Y) := by ring
    _ ≤ _ := by dsimp only [h] at *; linarith only [hround]

private noncomputable def residueBandInputs (X Y D q r : ℕ) (I : ℝ × ℝ) : Finset ℕ :=
  ((Ioc 0 (X / (Y + 1))).filter fun m => q.gcd m = q.gcd r).biUnion fun m =>
    (residueBandPrimes X Y D q m r I).image (m * ·)

private theorem card_residueBandInputs_le {X Y D q r : ℕ} (hq : 0 < q) (hY : 2 ≤ Y)
    (hDY : 2 * D ≤ Y) (hlogY : 1 ≤ Real.log Y) (hlogX : (q : ℝ) ≤ 1 + Real.log X)
    (I : ℝ × ℝ) (hw : 0 ≤ I.2) :
    ((residueBandInputs X Y D q r I).card : ℝ) ≤
      ((128 * D / Real.log Y) * I.2 * (1 + Real.log X) +
        (32 * (q : ℝ) ^ 2 / Real.sqrt Y) * X) / q := by
  let d := q.gcd r
  let φ := (q / d).totient
  let M := (Ioc 0 (X / (Y + 1))).filter fun m => q.gcd m = d
  let K := 64 * (D : ℝ) / Real.log Y
  have hK : 0 ≤ K := div_nonneg (by positivity) (Real.log_natCast_nonneg Y)
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hy : 0 < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hφ : 0 < (φ : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr
    (Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)))
  have hM : M ⊆ Ioc 0 (X / (Y + 1)) := filter_subset ..
  have hMX : M ⊆ Ioc 0 X := fun m hm => mem_Ioc.mpr
    ⟨(mem_Ioc.mp (hM hm)).1, (mem_Ioc.mp (hM hm)).2.trans (Nat.div_le_self ..)⟩
  have hsum : ∑ m ∈ M, (m : ℝ)⁻¹ ≤ φ * (2 * (1 + Real.log X) / q) := calc
    _ ≤ φ * (1 + (1 + Real.log X) / q) := sum_inv_gcd_class_le hq (Nat.gcd_dvd_left ..)
      M hMX (fun _ hm => (mem_filter.mp hm).2)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hφ.le
      have hone : 1 ≤ (1 + Real.log X) / q := (le_div_iff₀ hqr).mpr (by simpa using hlogX)
      rw [mul_div_assoc]
      linarith only [hone]
  have hcard : (M.card : ℝ) ≤ (X : ℝ) / Y := calc
    _ ≤ (↑(X / (Y + 1)) : ℝ) := by exact_mod_cast (card_le_card hM).trans_eq (by simp)
    _ ≤ (X : ℝ) / ((Y : ℝ) + 1) := by exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := X) (n := Y + 1))
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg X) hy (by linarith)
  let row (m : ℕ) := (residueBandPrimes X Y D q m r I).image (m * ·)
  have hrow (m : ℕ) (hm : m ∈ M) : ((row m).card : ℝ) ≤
      K * I.2 / φ * (m : ℝ)⁻¹ + 32 * q * Real.sqrt Y := by
    have hg : q.gcd m = d := (mem_filter.mp hm).2
    simpa only [K, φ, hg] using (Nat.cast_le.mpr (card_image_le (s := residueBandPrimes X Y D q m r I)
      (f := (m * ·)))).trans (card_residueBandPrimes_le hq hY hDY hlogY (mem_Ioc.mp (hM hm)).1 I hw)
  have hlen : K * I.2 / φ * (φ * (2 * (1 + Real.log X) / q)) =
      (128 * D / Real.log Y) * I.2 * (1 + Real.log X) / q := by
    dsimp only [K]
    field_simp
    ring
  have herr : ((X : ℝ) / Y) * (32 * q * Real.sqrt Y) =
      (32 * (q : ℝ) ^ 2 / Real.sqrt Y) * X / q := calc
    _ = (32 * q * (Real.sqrt Y / Y)) * X := by ring
    _ = _ := by rw [Real.sqrt_div_self]; field_simp
  calc
    _ ≤ ∑ m ∈ M, ((row m).card : ℝ) := by exact_mod_cast card_biUnion_le (s := M) (t := row)
    _ ≤ ∑ m ∈ M, (K * I.2 / φ * (m : ℝ)⁻¹ + 32 * q * Real.sqrt Y) := sum_le_sum hrow
    _ = K * I.2 / φ * (∑ m ∈ M, (m : ℝ)⁻¹) + M.card * (32 * q * Real.sqrt Y) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
      (mul_le_mul_of_nonneg_right hcard (by positivity))).trans_eq (by rw [hlen, herr, add_div])

/-- A finite bound for every masked cover simultaneously. The reflection,
smoothness and prime-square exceptions are charged once for the whole union.
The modulus appears in the sieve remainder for the weighted count. -/
theorem card_aliquot_residue_intervals_le_sieve {X Y D q : ℕ} (hq : 0 < q) (hqY : q ≤ Y)
    (hY : 2 ≤ Y) (hYX : Y ≤ X) (hDY : 2 * D ≤ Y)
    (hlogY : 1 ≤ Real.log Y) (hlogX : (q : ℝ) ≤ 1 + Real.log X)
    (C : Finset (ResidueInterval q)) (hw : ∀ I ∈ C, 0 ≤ I.radius) :
    (((Ioc 0 X).filter fun n => X < D * s n ∧ ∃ I ∈ C, I.Matches (s n)).card : ℝ) ≤
      ((Ioc 0 X).filter fun n => ¬q ∣ σ 1 n).card +
      (Real.sqrt X + 8 * X * Real.log Y / Real.log X + (X : ℝ) / Y +
        (128 * D / Real.log Y) * (∑ I ∈ C, I.weight * I.radius) * (1 + Real.log X) +
        (32 * (q : ℝ) ^ 2 * (∑ I ∈ C, I.weight) / Real.sqrt Y) * X) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let bad := (Ioc 0 X).filter fun n => ¬q ∣ σ 1 n
  let smooth := Nat.smoothNumbersUpTo X (Y + 1)
  let sq := largePrimeSquareInputs X Y
  let inputs (I : ResidueInterval q) (a : ZMod q) :=
    residueBandInputs X Y D q (-a).val (I.center, I.radius)
  let row (I : ResidueInterval q) := I.residues.biUnion (inputs I)
  let hits := (Ioc 0 X).filter fun n => X < D * s n ∧ ∃ I ∈ C, I.Matches (s n)
  have hsub : hits ⊆ bad ∪ smooth ∪ sq ∪ C.biUnion row := by
    intro n hn
    obtain ⟨hnI, hscale, I, hIC, hwin, hmask⟩ := mem_filter.mp hn
    by_cases href : q ∣ σ 1 n
    case neg => exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hnI, href⟩)))
    by_cases hs : n ∈ smooth
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hs))
    by_cases hsquare : n ∈ sq
    · exact mem_union_left _ (mem_union_right _ hsquare)
    obtain ⟨m, hm, p, hpI, hp, hpm, rfl⟩ := exists_prime_cofactor_outside_exceptions hnI hs hsquare
    let a : ZMod q := s (m * p)
    have hmod : m * p ≡ (-a).val [MOD q] := (ZMod.natCast_eq_natCast_iff ..).mp (by
      rw [ZMod.natCast_zmod_val, show a = -(↑(m * p) : ZMod q) from s_cast_eq_neg_of_dvd_sigma_one href,
        neg_neg])
    have hpq : p.Coprime q := hp.coprime_iff_not_dvd.mpr fun hd =>
      (hqY.trans_lt (mem_Ioc.mp hpI).1).not_ge (Nat.le_of_dvd hq hd)
    have hg : q.gcd m = q.gcd (-a).val := calc
      _ = q.gcd (m * p) := (hpq.gcd_mul_right_cancel_right m).symm
      _ = _ := by simpa only [Nat.gcd_comm q] using hmod.gcd_eq
    have hpB : p ∈ bandPrimes X Y D m (I.center, I.radius) := mem_filter.mpr
      ⟨hpI, hp, hpm, (mem_Ioc.mp hnI).2, hscale, hwin⟩
    apply mem_union_right
    exact mem_biUnion.mpr ⟨I, hIC, mem_biUnion.mpr ⟨a, hmask, mem_biUnion.mpr
      ⟨m, mem_filter.mpr ⟨hm, hg⟩, mem_image.mpr ⟨p, mem_filter.mpr ⟨hpB, hmod⟩, rfl⟩⟩⟩⟩
  let L := 128 * (D : ℝ) / Real.log Y
  let B := 32 * (q : ℝ) ^ 2 / Real.sqrt Y * X
  have hrow (I : ResidueInterval q) (hI : I ∈ C) : ((row I).card : ℝ) ≤
      L * (I.weight * I.radius) * (1 + Real.log X) + B * I.weight := calc
    _ ≤ ∑ a ∈ I.residues, ((inputs I a).card : ℝ) := by
      exact_mod_cast card_biUnion_le (s := I.residues) (t := inputs I)
    _ ≤ ∑ _a ∈ I.residues, ((L * I.radius * (1 + Real.log X) + B) / q) :=
      sum_le_sum fun _ _ => card_residueBandInputs_le hq hY hDY hlogY hlogX _ (hw I hI)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; unfold ResidueInterval.weight; ring
  have hall : ((C.biUnion row).card : ℝ) ≤ L * (∑ I ∈ C, I.weight * I.radius) * (1 + Real.log X) +
      (32 * (q : ℝ) ^ 2 * (∑ I ∈ C, I.weight) / Real.sqrt Y) * X := calc
    _ ≤ ∑ I ∈ C, ((row I).card : ℝ) := by exact_mod_cast card_biUnion_le (s := C) (t := row)
    _ ≤ _ := sum_le_sum hrow
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]; dsimp only [B]; ring
  have hcount : hits.card ≤ bad.card + smooth.card + sq.card + (C.biUnion row).card :=
    (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
  have hnat : (hits.card : ℝ) ≤ bad.card + (smooth.card : ℝ) + sq.card + (C.biUnion row).card :=
    by exact_mod_cast hcount
  have hsmooth : (smooth.card : ℝ) ≤ _ := card_smoothNumbersUpTo_le_sqrt_add_log hY hYX
  have hsq : (sq.card : ℝ) ≤ _ := card_largePrimeSquareInputs_le (by omega : 0 < Y) hYX
  change (hits.card : ℝ) ≤ (bad.card : ℝ) + _
  dsimp only [L] at hall
  linarith only [hnat, hsmooth, hsq, hall]

/-- Choose both budgets before the modulus. For each fixed positive modulus
the bound then holds for every admissible family at all sufficiently large scales. -/
theorem eventually_card_aliquot_residue_intervals_le_rpow {D : ℕ} (hD : 0 < D)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ q : ℕ, 0 < q → ∀ᶠ X : ℕ in atTop,
      ∀ C : Finset (ResidueInterval q), (∑ I ∈ C, I.weight) ≤ (X : ℝ) ^ κ →
        (∀ I ∈ C, 0 ≤ I.radius) → (∑ I ∈ C, I.weight * I.radius) ≤ δ * X →
        (((Ioc 0 X).filter fun n => X < D * s n ∧ ∃ I ∈ C, I.Matches (s n)).card : ℝ) ≤ ε * X := by
  obtain ⟨κ, hκ, δ, hδ, hcut⟩ := exists_subpolynomial_sieve_cutoff
    (K := 128 * (D : ℝ)) (by positivity) (half_pos hε)
  refine ⟨κ, hκ, δ, hδ, ?_⟩
  intro q hq
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcut (max q (max 2 (2 * D))) (32 * (q : ℝ) ^ 2) (by positivity),
    hlog.eventually_ge_atTop (q : ℝ), eventually_card_reflection_exceptions_le hq (half_pos hε)]
    with X hcutX hlogX hexc
  obtain ⟨Y, hY, hYX, hlogY, hb⟩ := hcutX
  intro C hc hw hr
  have hbound := card_aliquot_residue_intervals_le_sieve hq (by omega : q ≤ Y) (by omega : 2 ≤ Y)
    hYX (by omega : 2 * D ≤ Y) hlogY (by dsimp at hlogX; linarith) C hw
  exact hbound.trans ((add_le_add hexc (hb _ _ hc hr)).trans_eq (by ring))

/-- The aliquot preimage of a target with subpolynomial residue-masked
interval covers has natural density zero. -/
theorem HasSubpolynomialResidueIntervalCover.preimage_s {A : Set ℕ}
    (hA : HasSubpolynomialResidueIntervalCover A) : (s ⁻¹' A).HasDensity 0 := by
  apply hasDensity_zero_preimage_of_window_counts s (fun _ => exists_multiplier_card_aliquot_outside_le)
  intro D hD e he
  obtain ⟨κ, hκ, δ, hδ, hwin⟩ := eventually_card_aliquot_residue_intervals_le_rpow hD he
  obtain ⟨q, hq, hcover⟩ := hA D hD κ δ hκ hδ
  filter_upwards [hcover, hwin q hq] with X hX hb
  obtain ⟨C, hc, hw, hr, hcov⟩ := hX
  apply le_trans _ (hb C hc hw hr)
  apply Nat.cast_le.mpr (card_le_card _)
  intro n hn
  obtain ⟨hnI, hlo, hhi, hnA⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnI, hlo, hcov _ hnA hlo hhi⟩

/-- The same masked interval cover gives natural density zero for the
target itself, by counting ordinary integers in its allowed classes. -/
theorem HasSubpolynomialResidueIntervalCover.hasDensity_zero {A : Set ℕ}
    (hA : HasSubpolynomialResidueIntervalCover A) : A.HasDensity 0 := by
  apply hasDensity_zero_preimage_of_window_counts id (fun _ => exists_multiplier_card_id_outside_le)
  intro D hD e he
  obtain ⟨q, hq, hcover⟩ := hA D hD (1 / 2) (e / 4) (by norm_num) (by positivity)
  have hqr : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  filter_upwards [hcover, eventually_sqrt_le_mul (show 0 < e / (2 * q) by positivity)]
    with X hX hsqrt
  obtain ⟨C, hc, hw, hr, hcov⟩ := hX
  rw [← Real.sqrt_eq_rpow] at hc
  have hround : (∑ I ∈ C, I.weight) * q ≤ (e / 2) * X :=
    (mul_le_mul_of_nonneg_right (hc.trans hsqrt) hqr.le).trans_eq (by field_simp)
  have hsub : (Ioc 0 X).filter (fun n => X < D * id n ∧ id n ≤ D * X ∧ id n ∈ A) ⊆
      (Ioc 0 X).filter fun n => ∃ I ∈ C, I.Matches n := by
    intro n hn
    obtain ⟨hnI, hlo, hhi, hnA⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnI, hcov _ hnA hlo hhi⟩
  apply (Nat.cast_le.mpr (card_le_card hsub)).trans ((card_residue_intervals_le hq _ C hw).trans _)
  linarith only [hr, hround]

/-- Ordinary subpolynomial interval covers use the full mask modulo one. -/
theorem HasSubpolynomialIntervalCover.hasSubpolynomialResidueIntervalCover {A : Set ℕ}
    (hA : HasSubpolynomialIntervalCover A) : HasSubpolynomialResidueIntervalCover A := by
  intro D hD κ δ hκ hδ
  refine ⟨1, Nat.one_pos, ?_⟩
  filter_upwards [hA D hD κ δ hκ hδ] with X hX
  obtain ⟨C, hc, hw, hsum, hcover⟩ := hX
  exact exists_residue_cover_mod_one hc hw hsum hcover

/-- A sublogarithmic weighted count meets every positive power budget while
retaining the residue restrictions and the weighted radius bound. -/
theorem HasResidueIntervalCover.hasSubpolynomialResidueIntervalCover {A : Set ℕ}
    (hA : HasResidueIntervalCover A) : HasSubpolynomialResidueIntervalCover A := by
  intro D hD κ δ hκ hδ
  obtain ⟨q, hq, hcover⟩ := hA D hD (min κ δ) (lt_min hκ hδ)
  refine ⟨q, hq, ?_⟩
  filter_upwards [hcover] with X hX
  obtain ⟨C, hc, hw, hsum, hcov⟩ := hX
  refine ⟨C, hc.trans ?_, hw, hsum.trans (mul_le_mul_of_nonneg_right (min_le_right ..)
    (Nat.cast_nonneg X)), hcov⟩
  calc
    _ ≤ κ * Real.log X := mul_le_mul_of_nonneg_right (min_le_left ..) (Real.log_natCast_nonneg X)
    _ ≤ _ := by simpa [mul_comm] using (le_div_iff₀ hκ).mp (Real.log_natCast_le_rpow_div X hκ)

end ErdosSwarm.Erdos955
