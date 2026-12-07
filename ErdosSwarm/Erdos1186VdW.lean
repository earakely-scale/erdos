import FormalConjectures.ErdosProblems.«1186»
import ErdosSwarm.Erdos138VdW

/-!
# Erdős Problem 1186: `δ_k > 0` (van der Waerden + Varnavides counting)

`δ k = liminf A(n; k) / n²`, where `A(n; k)` (`minMonoCount k n`) is the least number of
monochromatic `k`-term progressions `(a, d)` (`a ≥ 1`, `d ≥ 1`, `a + (k - 1) d ≤ n`) in a
`2`-colouring of `{1, …, n}`.

* Van der Waerden (`exists_mono_ap`, from Mathlib's Hales–Jewett theorem as in
  `ErdosSwarm.Erdos138`): some `W` has the property that every `2`-colouring of `{0, …, W - 1}`
  contains a monochromatic progression `s, s + e, …, s + (k - 1) e` with `e ≥ 1`.
* Counting (`card_apSet_le`). Every `W`-term progression `(a, d)` in `{1, …, n}` contains a
  monochromatic `k`-term progression `(a + s d, e d)`. A `k`-term progression arises this way
  from at most `W²` pairs `(a, d)`, since `(s, e)` determines `d` and then `a`. So
  `#{W-term progressions} ≤ W² · monoCount k n c` for every colouring `c`.
* There are at least `⌊n/2⌋ ⌊n/(2W)⌋ ≥ n² / (16 W)` progressions of length `W` once `n ≥ 4W`
  (`le_card_apSet`), so `A(n; k) ≥ n² / (16 W³)` and `δ k ≥ 1 / (16 W³) > 0`.
-/

open Finset Combinatorics Filter

namespace ErdosSwarm.Erdos1186

open _root_.Erdos1186

/-- **Van der Waerden**, progression form: some `W` has the property that every `2`-colouring
of `ℕ` has a monochromatic `k`-term progression `s + j e` (`j < k`, `e ≥ 1`) below `W`. -/
theorem exists_mono_ap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : ℕ, ∀ c : ℕ → Bool, ∃ s e : ℕ, 0 < e ∧ s + (k - 1) * e < W ∧
      ∀ j < k, c (s + j * e) = c s := by
  classical
  obtain ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) Bool
  refine ⟨(k - 1) * Fintype.card ι + 1, fun c => ?_⟩
  obtain ⟨l, col, hl⟩ := hι (fun v => c (∑ i, ((v i : Fin k) : ℕ)))
  set d := #{i | l.idxFun i = none} with hd
  set B := ∑ i, ((l.idxFun i).map Fin.val).getD 0 with hB
  have hdpos : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hsum : ∀ x : Fin k, ∑ i, ((l x i : Fin k) : ℕ) = B + (x : ℕ) * d := by
    intro x
    rw [ErdosSwarm.Erdos138.sum_line_apply]
    ring
  have hle : ∀ v : ι → Fin k, ∑ i, ((v i : Fin k) : ℕ) ≤ (k - 1) * Fintype.card ι := by
    intro v
    have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      (show ((v i : Fin k) : ℕ) ≤ k - 1 by have := (v i).isLt; omega)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
    rw [Nat.mul_comm]
    exact h
  have hcol : ∀ x : Fin k, c (B + (x : ℕ) * d) = col := by
    intro x
    have h := hl x
    dsimp only at h
    rw [hsum] at h
    exact h
  refine ⟨B, d, hdpos, ?_, fun j hj => ?_⟩
  · have h := hle (l ⟨k - 1, by omega⟩)
    rw [hsum] at h
    exact Nat.lt_succ_of_le h
  · have h1 := hcol ⟨j, hj⟩
    have h0 := hcol ⟨0, by omega⟩
    simp only [zero_mul, add_zero] at h0
    exact h1.trans h0.symm

/-- The `W`-term progressions `(a, d)` in `{1, …, n}`. -/
def apSet (W n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun p => p.1 + (W - 1) * p.2 ≤ n

/-- **Counting.** Each `W`-term progression contains a monochromatic `k`-term one, and each
`k`-term progression is reached from at most `W²` of them. -/
theorem card_apSet_le {k W : ℕ} (hk : 2 ≤ k)
    (hW : ∀ c : ℕ → Bool, ∃ s e : ℕ, 0 < e ∧ s + (k - 1) * e < W ∧
      ∀ j < k, c (s + j * e) = c s) (n : ℕ) (c : ℕ → Bool) :
    #(apSet W n) ≤ (W * W) * monoCount k n c := by
  classical
  choose s e he hse hmono using fun p : ℕ × ℕ => hW (fun i => c (p.1 + i * p.2))
  have hek : ∀ p, e p ≤ (k - 1) * e p := fun p => Nat.le_mul_of_pos_left _ (by omega)
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + s p * p.2, e p * p.2)
  refine card_le_mul_card_image_of_maps_to (f := φ) ?_ (W * W) ?_
  · intro p hp
    simp only [apSet, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨ha1, _⟩, ⟨hd1, _⟩⟩, hlen⟩ := hp
    have hkey : s p * p.2 + (k - 1) * (e p * p.2) ≤ (W - 1) * p.2 := by
      have h : s p + (k - 1) * e p ≤ W - 1 := by have := hse p; omega
      calc s p * p.2 + (k - 1) * (e p * p.2) = (s p + (k - 1) * e p) * p.2 := by ring
        _ ≤ (W - 1) * p.2 := Nat.mul_le_mul_right _ h
    have hed : e p * p.2 ≤ (k - 1) * (e p * p.2) := Nat.le_mul_of_pos_left _ (by omega)
    have hpos : 0 < e p * p.2 := Nat.mul_pos (he p) (by omega)
    simp only [mem_filter, mem_product, mem_Icc, φ]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨hpos, by omega⟩⟩, by omega, fun i hi => ?_⟩
    have h1 : c (p.1 + (s p + i * e p) * p.2) = c (p.1 + s p * p.2) := hmono p i hi
    have e1 : p.1 + s p * p.2 + i * (e p * p.2) = p.1 + (s p + i * e p) * p.2 := by ring
    rw [e1, h1]
  · intro t _
    calc #{p ∈ apSet W n | φ p = t} ≤ #(range W ×ˢ range W) := by
          refine card_le_card_of_injOn (fun p => (s p, e p)) ?_ ?_
          · intro p _
            have h1 := hse p
            have h2 := hek p
            simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
            constructor <;> omega
          · intro p hp q hq hpq
            have hp' := (mem_filter.1 (mem_coe.1 hp)).2
            have hq' := (mem_filter.1 (mem_coe.1 hq)).2
            simp only [Prod.mk.injEq] at hpq
            obtain ⟨hs, hee⟩ := hpq
            have hpq' : φ p = φ q := hp'.trans hq'.symm
            simp only [φ, Prod.mk.injEq] at hpq'
            obtain ⟨h1, h2⟩ := hpq'
            rw [hee] at h2
            have hd : p.2 = q.2 := Nat.eq_of_mul_eq_mul_left (he q) h2
            rw [hs, hd] at h1
            exact Prod.ext (by omega) hd
      _ = W * W := by simp

/-- There are at least `⌊n/2⌋ ⌊n/(2W)⌋` progressions of length `W` in `{1, …, n}`. -/
theorem le_card_apSet (W n : ℕ) : (n / 2) * (n / (2 * W)) ≤ #(apSet W n) := by
  have hsub : Icc 1 (n / 2) ×ˢ Icc 1 (n / (2 * W)) ⊆ apSet W n := by
    intro p hp
    simp only [mem_product, mem_Icc] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have hq : 2 * W * (n / (2 * W)) ≤ n := Nat.mul_div_le n (2 * W)
    have h5 : (W - 1) * p.2 ≤ W * (n / (2 * W)) := Nat.mul_le_mul (Nat.sub_le W 1) h4
    have h6 : W * (n / (2 * W)) * 2 ≤ n := by
      calc W * (n / (2 * W)) * 2 = 2 * W * (n / (2 * W)) := by ring
        _ ≤ n := hq
    have h7 : p.2 ≤ n := h4.trans (Nat.div_le_self n _)
    simp only [apSet, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨h1, by omega⟩, ⟨h3, h7⟩⟩, by omega⟩
  have := card_le_card hsub
  simpa [card_product] using this

/-- `16 W (⌊n/2⌋ ⌊n/(2W)⌋) ≥ n²` once `n ≥ 4W`. -/
theorem sq_le_card_mul (W n : ℕ) (hW : 0 < W) (hn : 4 * W ≤ n) :
    n * n ≤ 16 * W * ((n / 2) * (n / (2 * W))) := by
  have a1 := Nat.div_add_mod n 2
  have a2 := Nat.mod_lt n (show 0 < 2 by norm_num)
  have b1 := Nat.div_add_mod n (2 * W)
  have b2 := Nat.mod_lt n (show 0 < 2 * W by omega)
  have h1 : n ≤ 4 * (n / 2) := by omega
  have h2 : n ≤ 4 * W * (n / (2 * W)) := by nlinarith
  calc n * n ≤ (4 * (n / 2)) * (4 * W * (n / (2 * W))) := Nat.mul_le_mul h1 h2
    _ = 16 * W * ((n / 2) * (n / (2 * W))) := by ring

/-- `A(n; k) ≥ n² / (16 W³)` for `n ≥ 4W`. -/
theorem sq_le_minMonoCount {k W : ℕ} (hk : 2 ≤ k)
    (hW : ∀ c : ℕ → Bool, ∃ s e : ℕ, 0 < e ∧ s + (k - 1) * e < W ∧
      ∀ j < k, c (s + j * e) = c s) (hW0 : 0 < W) (n : ℕ) (hn : 4 * W ≤ n) :
    n * n ≤ 16 * W ^ 3 * minMonoCount k n := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → Bool, monoCount k n c = minMonoCount k n :=
    Nat.sInf_mem (s := {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}) ⟨_, fun _ => true, rfl⟩
  have h1 := sq_le_card_mul W n hW0 hn
  have h2 := le_card_apSet W n
  have h3 := card_apSet_le hk hW n c
  rw [hc] at h3
  calc n * n ≤ 16 * W * ((n / 2) * (n / (2 * W))) := h1
    _ ≤ 16 * W * ((W * W) * minMonoCount k n) := Nat.mul_le_mul_left _ (h2.trans h3)
    _ = 16 * W ^ 3 * minMonoCount k n := by ring

/-- `A(n; k) ≤ n²`: there are at most `n²` pairs `(a, d)`. -/
theorem minMonoCount_le_sq (k n : ℕ) : minMonoCount k n ≤ n * n :=
  (minMonoCount_le k n fun _ => true).trans <| (card_filter_le _ _).trans (by simp)

/-- **Erdős #1186, van der Waerden case.** `δ k > 0` for `k ≥ 2`. -/
theorem delta_pos (k : ℕ) (hk : 2 ≤ k) : 0 < δ k := by
  obtain ⟨W, hW⟩ := exists_mono_ap k hk
  have hW0 : 0 < W := by
    obtain ⟨s, e, he, hlt, _⟩ := hW (fun _ => true)
    omega
  have hbdd : ∀ n : ℕ, (minMonoCount k n : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (by positivity)]
      have := minMonoCount_le_sq k n
      rw [sq]
      exact_mod_cast this
  have key : ∀ n : ℕ, 4 * W ≤ n →
      (1 : ℝ) / (16 * (W : ℝ) ^ 3) ≤ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2 := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq]
    exact_mod_cast (sq_le_minMonoCount hk hW hW0 n hn).trans_eq (Nat.mul_comm _ _)
  have hpos : (0 : ℝ) < 1 / (16 * (W : ℝ) ^ 3) := by positivity
  refine lt_of_lt_of_le hpos (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hbdd) ?_)
  exact eventually_atTop.2 ⟨4 * W, key⟩

/-- FC's `erdos_1186.variants.van_der_waerden`. -/
theorem erdos_1186_van_der_waerden :
    type_of% @_root_.Erdos1186.erdos_1186.variants.van_der_waerden :=
  delta_pos

end ErdosSwarm.Erdos1186
