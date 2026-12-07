import ErdosSwarm.Erdos530Gap96.BoxSpec
import ErdosSwarm.Erdos530Gap96.BoxCheck

/-!
# Soundness of the W5d checker (`checker_spec`)

A passing `caseOK n a` gives `boxLHS (witness n a) n a ≤ boxRHS n` (`caseOK_spec`).
-/

namespace ErdosSwarm.Erdos530Gap96.Box

open Finset ErdosSwarm.Erdos530Gap428.Packed
open ErdosSwarm.Erdos530Gap78 (forceN forceN_eq sumR sumR_eq dig16 dig16_eq)

/-! ## The tables agree with the lists -/

theorem dev_of_neg {l : List ℤ} {k : ℤ} (hk : k < 0) : dev l k = 0 := by
  rw [dev, if_neg (by omega)]

theorem dev_of_ge {l : List ℤ} {k : ℕ} (hk : l.length ≤ k) : dev l k = 0 := by
  rw [dev, if_pos (by omega), Int.toNat_natCast]
  exact List.getD_eq_default _ _ hk

theorem dig16_of_ge {x L k : ℕ} (hx : x < 2 ^ (16 * L)) (hk : L ≤ k) : dig16 x k = 0 := by
  rw [dig16_eq]
  exact digit_eq_zero hx hk

theorem tableE_dev (k : ℕ) : (dig16 tablePE k : ℤ) - dig16 tableNE k = dev boxDE k := by
  rcases Nat.lt_or_ge k 72 with h | h
  · have key : ∀ k < 72, (dig16 tablePE k : ℤ) - dig16 tableNE k = dev boxDE k := by
      decide +kernel
    exact key k h
  · rw [dig16_of_ge (L := 72) (by decide +kernel) h, dig16_of_ge (L := 72) (by decide +kernel) h,
      dev_of_ge (by rw [show boxDE.length = 72 by decide +kernel]; exact h)]
    rfl

theorem tableC_dev (k : ℕ) :
    (dig16 tablePC k : ℤ) - dig16 tableNC k = dev boxDC ((k : ℤ) - 72) := by
  rcases Nat.lt_or_ge k 144 with h | h
  · have key : ∀ k < 144, (dig16 tablePC k : ℤ) - dig16 tableNC k = dev boxDC ((k : ℤ) - 72) := by
      decide +kernel
    exact key k h
  · rw [dig16_of_ge (L := 144) (by decide +kernel) h, dig16_of_ge (L := 144) (by decide +kernel) h,
      show (k : ℤ) - 72 = ((k - 72 : ℕ) : ℤ) by omega,
      dev_of_ge (by rw [show boxDC.length = 72 by decide +kernel]; omega)]
    rfl

theorem tableL_dev {a : ℕ} (ha : a < 8) (k : ℕ) :
    (dig16 (tablePL a) k : ℤ) - dig16 (tableNL a) k = dev (boxLC a) k := by
  rcases Nat.lt_or_ge k 144 with h | h
  · have key : ∀ a < 8, ∀ k < 144,
        (dig16 (tablePL a) k : ℤ) - dig16 (tableNL a) k = dev (boxLC a) k := by
      decide +kernel
    exact key a ha k h
  · have hP : ∀ a < 8, tablePL a < 2 ^ (16 * 144) := by decide +kernel
    have hN : ∀ a < 8, tableNL a < 2 ^ (16 * 144) := by decide +kernel
    have hL : ∀ a < 8, (boxLC a).length ≤ 144 := by decide +kernel
    rw [dig16_of_ge (hP a ha) h, dig16_of_ge (hN a ha) h, dev_of_ge (le_trans (hL a ha) h)]
    rfl

/-! ## Heights -/

theorem hxN_eq (n i PA PB k : ℕ) :
    hxN n i PA PB k = 32768 + dig16 PA k + dig16 tablePE (n + 71 - k) + dig16 PB (k + 72 - i) :=
  rfl

theorem hyN_eq (n i NA NB k : ℕ) :
    hyN n i NA NB k = dig16 NA k + dig16 tableNE (n + 71 - k) + dig16 NB (k + 72 - i) := rfl

theorem dev_centre (i k : ℕ) :
    dev boxDC (((k + 72 - i : ℕ) : ℤ) - 72) = dev boxDC ((k : ℤ) - 71 - i + 71) := by
  rcases Nat.lt_or_ge (k + 72) i with h | h
  · rw [dev_of_neg (by omega), dev_of_neg (by omega)]
  · congr 1
    omega

theorem hxy_generic {n i k : ℕ} (hk : k ≤ n + 71) :
    (hxN n i tablePE tablePC k : ℤ) - hyN n i tableNE tableNC k =
      8192 + genericH n i ((k : ℤ) - 71) := by
  have e1 := tableE_dev k
  have e2 := tableE_dev (n + 71 - k)
  have e3 := tableC_dev (k + 72 - i)
  rw [dev_centre] at e3
  have e4 : ((n + 71 - k : ℕ) : ℤ) = (n : ℤ) - ((k : ℤ) - 71) := by omega
  rw [e4] at e2
  rw [hxN_eq, hyN_eq, genericH, show (k : ℤ) - 71 + 71 = k by ring, boxC]
  push_cast
  linear_combination e1 + e2 + e3

theorem hxy_special {n a k : ℕ} (ha : a < 8) (hk : k ≤ n + 71) :
    (hxN n a (tablePL a) 0 k : ℤ) - hyN n a (tableNL a) 0 k =
      8192 + specialH n a ((k : ℤ) - 71) := by
  have e1 := tableL_dev ha k
  have e2 := tableE_dev (n + 71 - k)
  have e4 : ((n + 71 - k : ℕ) : ℤ) = (n : ℤ) - ((k : ℤ) - 71) := by omega
  rw [e4] at e2
  have z : ∀ j, dig16 0 j = 0 := fun j => by rw [dig16_eq]; simp [digit]
  rw [hxN_eq, hyN_eq, specialH, show (k : ℤ) - 71 + 71 = k by ring, boxC, z]
  push_cast
  linear_combination e1 + e2

/-! ## Reindexing -/

theorem sum_windows (n : ℕ) (F : ℤ → ℤ) :
    ∑ v ∈ Icc (-71 : ℤ) n, F v = ∑ k ∈ range (n + 72), F ((k : ℤ) - 71) := by
  symm
  refine sum_nbij' (fun k : ℕ => (k : ℤ) - 71) (fun v => (v + 71).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · intro v hv
    rw [mem_Icc] at hv
    rw [mem_range]
    omega
  · intro k _
    simp
  · intro v hv
    rw [mem_Icc] at hv
    omega
  · intro k _
    rfl

theorem sum_nodes (n : ℕ) (F : ℤ → ℤ) :
    ∑ j ∈ Icc (0 : ℤ) n, F j = ∑ t ∈ range (n + 1), F (t : ℤ) := by
  symm
  refine sum_nbij' (fun k : ℕ => (k : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    rw [mem_Icc]
    omega
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · intro k _
    exact Int.toNat_natCast k
  · intro j hj
    rw [mem_Icc] at hj
    exact Int.toNat_of_nonneg hj.1
  · intro k _
    rfl

theorem winSum_eq (H : ℤ → ℤ) (j : ℕ) :
    winSum H j = ∑ k ∈ Ico j (j + 72), H ((k : ℤ) - 71) := by
  rw [winSum]
  symm
  refine sum_nbij' (fun k : ℕ => (k : ℤ) - 71) (fun v => (v + 71).toNat) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Ico] at hk
    rw [mem_Icc]
    omega
  · intro v hv
    rw [mem_Icc] at hv
    rw [mem_Ico]
    omega
  · intro k _
    simp
  · intro v hv
    rw [mem_Icc] at hv
    omega
  · intro k _
    rfl

/-! ## The node loop -/

theorem nodeLoop_succ (hv : ℕ → ℕ) (i m j s acc : ℕ) :
    nodeLoop hv i (m + 1) j s acc =
      nodeLoop hv i m (j + 1) (s + hv (j + 72) - hv j) (acc + rposN i j s * rposN i j s) := rfl

theorem nodeLoop_eq (hv : ℕ → ℕ) (i : ℕ) : ∀ (m j s acc : ℕ), s = ∑ k ∈ Ico j (j + 72), hv k →
    nodeLoop hv i m j s acc =
      acc + ∑ t ∈ range m, rposN i (j + t) (∑ k ∈ Ico (j + t) (j + t + 72), hv k) *
        rposN i (j + t) (∑ k ∈ Ico (j + t) (j + t + 72), hv k) := by
  intro m
  induction m with
  | zero => intro j s acc _; rfl
  | succ m ih =>
    intro j s acc hs
    have h1 : ∑ k ∈ Ico (j + 1) (j + 1 + 72), hv k = s + hv (j + 72) - hv j := by
      rw [show j + 1 + 72 = (j + 72) + 1 by omega, sum_Ico_succ_top (by omega), hs,
        sum_eq_sum_Ico_succ_bot (show j < j + 72 by omega)]
      omega
    rw [nodeLoop_succ, ih (j + 1) _ _ h1.symm, sum_range_succ', hs]
    simp only [add_zero]
    rw [add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [show j + (t + 1) = j + 1 + t by omega]

/-! ## One case -/

theorem sqDev_cast (h : ℕ) : (sqDev h : ℤ) = ((h : ℤ) - 8192) ^ 2 := by
  rw [sqDev, forceN_eq]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  rcases Nat.le_total h 8192 with hh | hh
  · rw [show h - 8192 = 0 by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hh]
    push_cast
    ring
  · rw [show 8192 - h = 0 by omega, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hh]
    push_cast
    ring

theorem kerN_cast (i j : ℕ) : (kerN i j : ℤ) = kern ((j : ℤ) - i) := by
  rw [kerN, forceN_eq, kern]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  rw [abs_eq_max_neg]
  split_ifs with h
  · push_cast
    omega
  · push_cast
    omega

theorem rposN_cast (i j s : ℕ) :
    (rposN i j s : ℤ) = max (11796480 - 4 * (s : ℤ) - 102400 * kern ((j : ℤ) - i)) 0 := by
  rw [rposN, ← kerN_cast]
  simp only [Nat.add_eq, Nat.sub_eq, Nat.mul_eq]
  omega

/-- **Soundness of one case.** If the shifted heights of the tables are `8192 + H` on the
indices `0..n+71` (windows `-71..n`) and `caseCore` passes, then (B) holds for `H`. -/
theorem caseCore_spec {n i PA NA PB NB : ℕ} {H : ℤ → ℤ}
    (hH : ∀ k ≤ n + 71, (hxN n i PA PB k : ℤ) - hyN n i NA NB k = 8192 + H ((k : ℤ) - 71))
    (h : caseCore n i PA NA PB NB = true) : boxLHS H n i ≤ boxRHS n := by
  simp only [caseCore, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hle : ∀ k < n + 72, hyN n i NA NB k ≤ hxN n i PA PB k := fun k hk =>
    Nat.le_of_ble_eq_true (allR_spec h1 k hk)
  have h50 : 1212 ≤ 50 * n := Nat.le_of_ble_eq_true h2
  have h3 := Nat.le_of_ble_eq_true h3
  rw [sumR_eq, sumR_eq] at h3
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h3
  set hv : ℕ → ℕ := fun k => hxN n i PA PB k - hyN n i NA NB k with hv_def
  have hvc : ∀ k < n + 72, (hv k : ℤ) = 8192 + H ((k : ℤ) - 71) := fun k hk => by
    rw [hv_def]
    simp only
    rw [Nat.cast_sub (hle k hk)]
    exact hH k (by omega)
  rw [nodeLoop_eq hv i (n + 1) 0 (∑ k ∈ range 72, hv k) 0 (by rw [range_eq_Ico])] at h3
  simp only [zero_add] at h3
  have h3' := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub h50] at h3'
  have eW : ∑ v ∈ Icc (-71 : ℤ) n, H v ^ 2 = ∑ k ∈ range (n + 72), (sqDev (hv k) : ℤ) := by
    rw [sum_windows]
    refine sum_congr rfl fun k hk => ?_
    rw [sqDev_cast, hvc k (mem_range.mp hk)]
    ring
  have eN : ∑ j ∈ Icc (0 : ℤ) n, max (resid H i j) 0 ^ 2 =
      ∑ t ∈ range (n + 1), ((rposN i t (∑ k ∈ Ico t (t + 72), hv k) : ℕ) : ℤ) *
        ((rposN i t (∑ k ∈ Ico t (t + 72), hv k) : ℕ) : ℤ) := by
    rw [sum_nodes]
    refine sum_congr rfl fun t ht => ?_
    have htn := mem_range.mp ht
    have es : ((∑ k ∈ Ico t (t + 72), hv k : ℕ) : ℤ) = 589824 + winSum H t := by
      rw [winSum_eq, Nat.cast_sum]
      rw [sum_congr rfl fun k hk => hvc k (by rw [mem_Ico] at hk; omega), sum_add_distrib]
      simp
    rw [rposN_cast, es, resid, boxC]
    ring_nf
  rw [boxLHS, boxRHS, eW, eN, boxC]
  convert h3' using 1
  · rfl
  · ring

/-- **`checker_spec`.** A passing `caseOK n a` proves (B) for the witness of the case. -/
theorem caseOK_spec {n a : ℕ} (h : caseOK n a = true) :
    boxLHS (witness n a) n a ≤ boxRHS n := by
  rw [caseOK] at h
  by_cases ha : a < 8
  · rw [show Nat.blt a 8 = true from Nat.blt_eq.mpr ha, cond_true] at h
    rw [witness, if_pos ha]
    exact caseCore_spec (fun k hk => hxy_special ha hk) h
  · rw [show Nat.blt a 8 = false from Bool.eq_false_iff.mpr fun h' => ha (Nat.blt_eq.mp h'),
      cond_false] at h
    rw [witness, if_neg ha]
    exact caseCore_spec (fun k hk => hxy_generic hk) h

/-- A passing chunk covers every case `(a + b, a)`, `a0 ≤ a < a1`, `boxLo a ≤ b ≤ boxHi a`. -/
theorem chunkOK_spec {a0 a1 : ℕ} (h : chunkOK a0 a1 = true) {a b : ℕ} (h0 : a0 ≤ a)
    (h1 : a < a1) (hlo : boxLo a ≤ b) (hhi : b ≤ boxHi a) :
    boxLHS (witness (a + b) a) (a + b) a ≤ boxRHS (a + b) := by
  have ha := allR_spec h (a - a0) (by simp only [Nat.sub_eq]; omega)
  simp only [forceN_eq, Nat.add_eq, Nat.sub_eq] at ha
  rw [show a0 + (a - a0) = a by omega] at ha
  have hb := allR_spec ha (b - boxLo a) (by omega)
  rw [show boxLo a + (b - boxLo a) = b by omega] at hb
  exact caseOK_spec hb

/-- A passing `cutAt` gives the height `6C` at the window `k - 71`. -/
theorem cutAt_spec {n a k : ℕ} (hk : k ≤ n + 71) (h : cutAt n a k = true) :
    witness n a ((k : ℤ) - 71) = 6 * boxC := by
  rw [cutAt] at h
  by_cases ha : a < 8
  · rw [show Nat.blt a 8 = true from Nat.blt_eq.mpr ha, cond_true] at h
    have e := Nat.eq_of_beq_eq_true h
    have hx := hxy_special (n := n) ha hk
    rw [witness, if_pos ha]
    simp only [Nat.add_eq] at e
    rw [e] at hx
    push_cast at hx
    rw [boxC]
    linarith
  · rw [show Nat.blt a 8 = false from Bool.eq_false_iff.mpr fun h' => ha (Nat.blt_eq.mp h'),
      cond_false] at h
    have e := Nat.eq_of_beq_eq_true h
    have hx := hxy_generic (n := n) (i := a) hk
    rw [witness, if_neg ha]
    simp only [Nat.add_eq] at e
    rw [e] at hx
    push_cast at hx
    rw [boxC]
    linarith

/-- The right cut at `p = 72` from the check of the indices `n - 71, …, n - 1`. -/
theorem rightCut_of_cutOK {n a : ℕ} (hn : 71 ≤ n) (hb : 143 ≤ n - a)
    (h : cutOK n a (n - 71) = true) : rightCut (witness n a) n a 72 := by
  refine ⟨fun v hv => ?_, by omega⟩
  rw [mem_Icc] at hv
  have ht := allR_spec h (71 - v).toNat (by omega)
  simp only [Nat.add_eq] at ht
  have := cutAt_spec (by omega) ht
  rw [reflect]
  convert this using 2
  push_cast
  omega

/-- The left cut at `p = 72` from the check of the indices `72, …, 142`. -/
theorem leftCut_of_cutOK {n a : ℕ} (hn : 71 ≤ n) (ha : 143 ≤ a)
    (h : cutOK n a 72 = true) : leftCut (witness n a) a 72 := by
  refine ⟨fun v hv => ?_, by omega⟩
  rw [mem_Icc] at hv
  have ht := allR_spec h (v - 1).toNat (by omega)
  simp only [Nat.add_eq] at ht
  have := cutAt_spec (by omega) ht
  convert this using 2
  push_cast
  omega

end ErdosSwarm.Erdos530Gap96.Box
