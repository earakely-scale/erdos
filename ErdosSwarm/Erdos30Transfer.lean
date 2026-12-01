import ErdosSwarm.Erdos30HZ
import ErdosSwarm.Erdos30SmoothedEnergy
import ErdosSwarm.Erdos30Turan

/-!
# The Hou–Zhao transfer theorem for a single kernel

We combine the boundary covering and smoothed energy bounds from Theorem 2.1 of
Hou and Zhao (arXiv:2607.01169) and optimize the kernel width.
-/

namespace ErdosSwarm.Erdos30

open Finset Filter
open scoped Pointwise

/-- A symmetric probability vector and boundary weights satisfying the covering conditions
of Hou and Zhao. -/
structure HZCertificate where
  m : ℕ
  m_pos : 0 < m
  L : ℕ
  p : ℕ → ℝ
  w : ℕ → ℝ
  nonneg : ∀ i < m, 0 ≤ p i
  mass : ∑ i ∈ range m, p i = 1
  symmetry : ∀ i < m, p (m - 1 - i) = p i
  cover : ∀ q ≤ L * m, 1 ≤ ∑ i ∈ range m, p i * boundaryWeight (L * m) w (q + i)

noncomputable def HZCertificate.a (cert : HZCertificate) : ℝ :=
  cert.m * ∑ i ∈ range cert.m, cert.p i ^ 2

noncomputable def HZCertificate.b (cert : HZCertificate) : ℝ :=
  1 + 2 * ((∑ j ∈ range (cert.L * cert.m), cert.w j ^ 2) / cert.m - cert.L)

private theorem HZCertificate.a_pos (cert : HZCertificate) : 0 < cert.a := by
  unfold HZCertificate.a
  apply mul_pos (by exact_mod_cast cert.m_pos)
  obtain ⟨i, hi, hp⟩ : ∃ i ∈ range cert.m, cert.p i ≠ 0 := by
    by_contra! hz
    have := sum_eq_zero hz
    linarith [cert.mass]
  exact (sq_pos_of_ne_zero hp).trans_le
    (single_le_sum (fun j _ => sq_nonneg (cert.p j)) hi)

/-- The finite master inequality of Hou and Zhao for a Sidon set in `[0,N)`. -/
theorem card_sq_le_certificate (cert : HZCertificate) {N h : ℕ} (hh : 0 < h)
    (hN : 2 * ((cert.L * cert.m) * h) ≤ N) {A : Finset ℕ}
    (hA : A ⊆ range N) (hS : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ^ 2 ≤ ((N : ℝ) - 1 + cert.b * ((cert.m : ℝ) * h)) *
      (1 + ((A.card : ℝ) - 1) * (cert.a / ((cert.m : ℝ) * h))) := by
  classical
  let H := cert.m * h
  let nz (n : ℕ) : ℤ := n
  have hnz : Function.Injective nz := fun x y e => by
    change (x : ℤ) = y at e
    exact_mod_cast e
  let S := (range H).image nz
  let J := (range (N + H - 1)).image nz
  let K (s : ℤ) := if 0 ≤ s then stepKernel cert.m h cert.p s.toNat else 0
  let Q (n : ℤ) := table N cert.m h (cert.L * cert.m) cert.w n.toNat
  let u (n : ℤ) := ∑ a ∈ A, K (n - a)
  have hK (s : ℕ) : K (nz s) = stepKernel cert.m h cert.p s := by simp [K, nz]
  have hK0 (s : ℤ) : 0 ≤ K s := by
    unfold K
    split
    · exact stepKernel_nonneg cert.nonneg _
    · exact le_rfl
  have hout : ∀ s ∉ S, K s = 0 := by
    intro s hs
    by_cases h0 : 0 ≤ s
    · have hh' : ¬ s.toNat < cert.m * h := fun hlt =>
        hs (mem_image.mpr ⟨_, mem_range.mpr hlt, Int.toNat_of_nonneg h0⟩)
      simp only [K, if_pos h0, stepKernel, if_neg hh']
    · simp [K, h0]
  have hsum : ∑ s ∈ S, K s = 1 := by
    rw [show S = (range H).image nz from rfl, sum_image hnz.injOn]
    simpa only [hK, H, sum_stepKernel hh] using cert.mass
  have hsq : ∑ s ∈ S, K s ^ 2 = cert.a / ((cert.m : ℝ) * h) := by
    rw [show S = (range H).image nz from rfl, sum_image hnz.injOn]
    simpa only [hK, H, HZCertificate.a] using sum_stepKernel_sq_normalized hh cert.m_pos cert.p
  have hQ : ∑ n ∈ J, Q n ^ 2 = (N : ℝ) - 1 + cert.b * ((cert.m : ℝ) * h) := by
    rw [show J = (range (N + H - 1)).image nz from rfl, sum_image hnz.injOn]
    simpa [Q, nz, H, HZCertificate.b] using
      (sum_table_sq_normalized (w := cert.w) hh cert.m_pos hN)
  have hshift {a : ℕ} (ha : a ∈ A) : S.image (fun s => nz a + s) ⊆ J := by
    intro n hn
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    have ha' := mem_range.mp (hA ha)
    have ht' := mem_range.mp ht
    exact mem_image.mpr ⟨a + t, mem_range.mpr (by omega), Nat.cast_add a t⟩
  have hlower : (A.card : ℝ) ≤ ∑ n ∈ J, Q n * u n := by
    simp only [u, mul_sum]
    rw [sum_comm, show (A.card : ℝ) = ∑ _a ∈ A, (1 : ℝ) by simp]
    apply sum_le_sum
    intro a ha
    have hc := table_cover (p := cert.p) (w := cert.w) hh hN (mem_range.mp (hA ha))
      cert.mass cert.symmetry cert.cover
    refine hc.trans_eq ?_
    rw [← sum_subset (hshift ha)]
    · rw [sum_image (fun _ _ _ _ e => add_left_cancel e),
        show S = (range H).image nz from rfl, sum_image hnz.injOn]
      apply sum_congr rfl
      intro s _
      have haS : nz a + nz s - (a : ℤ) = nz s := by simp [nz]
      rw [haS, hK]
      have hcast : (nz a + nz s).toNat = a + s := by
        change ((a : ℤ) + (s : ℤ)).toNat = a + s
        rw [← Nat.cast_add, Int.toNat_natCast]
      dsimp only [Q]
      rw [hcast, mul_comm]
    · intro n _ hnot
      have hs : n - nz a ∉ S := fun hs =>
        hnot (mem_image.mpr ⟨_, hs, by omega⟩)
      rw [hout _ hs, mul_zero]
  let T := A.image nz + S
  have hTJ : T ⊆ J := by
    intro n hn
    obtain ⟨a, ha, s, hs, rfl⟩ := mem_add.mp hn
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    exact hshift hx (mem_image_of_mem _ hs)
  have henergy : ∑ n ∈ J, u n ^ 2 ≤
      1 + ((A.card : ℝ) - 1) * (cert.a / ((cert.m : ℝ) * h)) := by
    rw [← sum_subset hTJ]
    · simpa only [T, u, nz, hsq] using smoothed_energy_le A hS S K hK0 hout hsum
    · intro n _ hn
      have hu : u n = 0 := sum_eq_zero fun a ha => hout _ fun hs =>
        hn (mem_add.mpr ⟨nz a, mem_image_of_mem _ ha, n - nz a, hs, by omega⟩)
      simp [hu]
  have hcs := sum_mul_sq_le_sq_mul_sq J Q u
  rw [hQ] at hcs
  have hQ0 : 0 ≤ (N : ℝ) - 1 + cert.b * ((cert.m : ℝ) * h) := by
    rw [← hQ]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hlower 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left henergy hQ0))


private theorem h_sq_le_certificate (cert : HZCertificate) {N h : ℕ} (hh : 0 < h)
    (hN : 2 * ((cert.L * cert.m) * h) ≤ N) :
    (_root_.Erdos30.h N : ℝ) ^ 2 ≤ ((N : ℝ) - 1 + cert.b * ((cert.m : ℝ) * h)) *
      (1 + ((_root_.Erdos30.h N : ℝ) - 1) * (cert.a / ((cert.m : ℝ) * h))) := by
  obtain ⟨F, hF, hS, hc⟩ := exists_eq_h N
  have bounds {x : ℕ} (hx : x ∈ F) : 1 ≤ x ∧ x ≤ N := mem_Icc.mp (hF hx)
  let shift (x : ℕ) := x - 1
  have hshift : Set.InjOn shift ↑F := by
    intro x hx y hy he
    have hx' := (bounds hx).1
    have hy' := (bounds hy).1
    dsimp [shift] at he
    omega
  have hsub : F.image shift ⊆ range N := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have := bounds hy
    exact mem_range.mpr (by dsimp [shift]; omega)
  have hS' : IsSidon (↑(F.image shift) : Set ℕ) := by
    intro x hx y hy z hz v hv he
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
    have he' : x' + z' = y' + v' := by
      dsimp [shift] at he
      have hx₀ := (bounds hx').1
      have hy₀ := (bounds hy').1
      have hz₀ := (bounds hz').1
      have hv₀ := (bounds hv').1
      omega
    rcases hS x' hx' y' hy' z' hz' v' hv' he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  simpa only [card_image_of_injOn hshift, hc] using card_sq_le_certificate cert hh hN hsub hS'

/-- A certificate with positive boundary coefficient gives the Hou–Zhao upper bound
on the largest Sidon subset of `{1, …, N}`. -/
theorem h_le_sqrt_add_certificate (cert : HZCertificate) (hb : 0 < cert.b) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (_root_.Erdos30.h N : ℝ) ≤
        Real.sqrt N + Real.sqrt (cert.a * cert.b) * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  let c := Real.sqrt (cert.a / cert.b)
  let d := Real.sqrt (cert.a * cert.b)
  let D := cert.b * (cert.m : ℝ)
  let M := D + 3 * d + 4 * d ^ 2 + 4 * D * d
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos cert.a_pos hb)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hD : 0 ≤ D := mul_nonneg hb.le (Nat.cast_nonneg _)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hc_sq : c ^ 2 = cert.a / cert.b := Real.sq_sqrt (div_nonneg cert.a_pos.le hb.le)
  have ha : cert.a = cert.b * c ^ 2 := by
    rw [hc_sq]
    field_simp
  have hbc : cert.b * c = d := by
    have hs : (cert.b * c) ^ 2 = cert.a * cert.b := by
      rw [ha]
      ring
    rw [show d = Real.sqrt (cert.a * cert.b) from rfl, ← hs,
      Real.sqrt_sq (mul_nonneg hb.le hc.le)]
  let R := max 1 (2 * (cert.L : ℝ) * (c + cert.m))
  refine ⟨M, eventually_atTop.2 ⟨⌈R ^ 4⌉₊, ?_⟩⟩
  intro N hN
  let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hq4 : q ^ 4 = N := by
    rw [show q = _ from rfl, ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hR : 1 ≤ R := le_max_left _ _
  have hq0 : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hRq : R ≤ q := by
    apply le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) hq0
    rw [hq4]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hq1 : 1 ≤ q := hR.trans hRq
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hN1 : 1 ≤ N := by
    have : 1 ≤ q ^ 4 := one_le_pow₀ hq1
    rw [hq4] at this
    exact_mod_cast this
  have hsqrt : Real.sqrt N = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sq_nonneg _)
  -- Choose the block width so the total width lies between c * q^3 and c * q^3 + m.
  let h := ⌈c * q ^ 3 / (cert.m : ℝ)⌉₊
  have hm : (0 : ℝ) < cert.m := by exact_mod_cast cert.m_pos
  have hh : 0 < h := Nat.ceil_pos.mpr (by positivity)
  let H := (cert.m : ℝ) * h
  have hH : 0 < H := mul_pos hm (by exact_mod_cast hh)
  have hlo : c * q ^ 3 ≤ H := by
    simpa only [H, mul_comm (cert.m : ℝ) (h : ℝ)] using
      (div_le_iff₀ hm).mp (Nat.le_ceil (c * q ^ 3 / (cert.m : ℝ)))
  have hhi : H ≤ c * q ^ 3 + cert.m := by
    have ht := (lt_div_iff₀ hm).mp (by
      have := Nat.ceil_lt_add_one (show 0 ≤ c * q ^ 3 / (cert.m : ℝ) by positivity)
      linarith : (h : ℝ) - 1 < c * q ^ 3 / (cert.m : ℝ))
    dsimp [H]
    linarith
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq1
  have hL : 2 * (cert.L : ℝ) * H ≤ N := by
    calc
      _ ≤ (2 * (cert.L : ℝ)) * ((c + cert.m) * q ^ 3) := by
        apply mul_le_mul_of_nonneg_left (hhi.trans ?_) (by positivity)
        nlinarith only [mul_le_mul_of_nonneg_left hq3 (show (0 : ℝ) ≤ cert.m by positivity)]
      _ = (2 * (cert.L : ℝ) * (c + cert.m)) * q ^ 3 := by ring
      _ ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right
        ((le_max_right 1 _).trans hRq) (by positivity)
      _ = N := by rw [← hq4]; ring
  have hL' : 2 * ((cert.L * cert.m) * h) ≤ N := by
    exact_mod_cast (show 2 * (((cert.L : ℝ) * cert.m) * h) ≤ N by
      simpa only [H, mul_assoc] using hL)
  let k : ℝ := _root_.Erdos30.h N
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  have hk : k ≤ q ^ 2 + 3 * q := by
    simpa only [hsqrt] using h_le_sqrt_add N hN1
  let P := (N : ℝ) - 1 + cert.b * H
  have hP0 : 0 ≤ P := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    dsimp [P]
    linarith [mul_pos hb hH]
  have hP : P ≤ q ^ 4 + d * q ^ 3 + D := by
    have ht := mul_le_mul_of_nonneg_left hhi hb.le
    have he : cert.b * (c * q ^ 3 + cert.m) = d * q ^ 3 + D := by
      rw [← hbc]
      dsimp only [D]
      ring
    rw [he] at ht
    dsimp only [P]
    linarith only [ht, hq4]
  have haH0 : 0 ≤ cert.a / H := div_nonneg cert.a_pos.le hH.le
  have haH : cert.a / H ≤ d / q ^ 3 := by
    calc
      _ ≤ cert.a / (c * q ^ 3) :=
        div_le_div_of_nonneg_left cert.a_pos.le (by positivity) hlo
      _ = _ := by
        rw [ha, ← hbc]
        field_simp
  have hr : 1 + (k - 1) * (cert.a / H) ≤ 1 + d / q + 3 * d / q ^ 2 := by
    have hmul := mul_le_mul (show k - 1 ≤ q ^ 2 + 3 * q by linarith)
      haH haH0 (by positivity : 0 ≤ q ^ 2 + 3 * q)
    have he : (q ^ 2 + 3 * q) * (d / q ^ 3) = d / q + 3 * d / q ^ 2 := by
      field_simp
    linarith
  have hr0 : 0 ≤ 1 + d / q + 3 * d / q ^ 2 := by positivity
  have hmaster : k ^ 2 ≤ (q ^ 4 + d * q ^ 3 + D) *
      (1 + d / q + 3 * d / q ^ 2) :=
    (h_sq_le_certificate cert hh hL').trans
      ((mul_le_mul_of_nonneg_left hr hP0).trans (mul_le_mul_of_nonneg_right hP hr0))
  -- The two terms of degree three give the coefficient 2 * d in the squared bound.
  have hprod : (q ^ 4 + d * q ^ 3 + D) * (1 + d / q + 3 * d / q ^ 2) =
      q ^ 4 + 2 * d * q ^ 3 + (3 * d + d ^ 2) * q ^ 2 +
        3 * d ^ 2 * q + D + D * d / q + 3 * D * d / q ^ 2 := by
    field_simp
    ring
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq1
  have hqq : q ≤ q ^ 2 := by nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hq1)]
  have hrem : (3 * d + d ^ 2) * q ^ 2 + 3 * d ^ 2 * q + D + D * d / q +
      3 * D * d / q ^ 2 ≤ M * q ^ 2 := by
    have h1 : D * d / q ≤ D * d := div_le_self (by positivity) hq1
    have h2 : 3 * D * d / q ^ 2 ≤ 3 * D * d := div_le_self (by positivity) hq2
    have h3 := mul_le_mul_of_nonneg_left hqq (by positivity : 0 ≤ 3 * d ^ 2)
    have h4 := mul_le_mul_of_nonneg_left hq2 (by positivity : 0 ≤ D + 4 * D * d)
    dsimp [M]
    nlinarith only [h1, h2, h3, h4]
  rw [hprod] at hmaster
  rw [hsqrt]
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
    (by positivity : 0 ≤ q ^ 2 + d * q + M)
  change k ^ 2 ≤ _
  nlinarith only [hmaster, hrem, mul_nonneg hM (by positivity : 0 ≤ d * q), sq_nonneg M,
      sq_nonneg (d * q), mul_nonneg hM (sq_nonneg q)]

end ErdosSwarm.Erdos30
