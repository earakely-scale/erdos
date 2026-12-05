import ErdosSwarm.Erdos530IntegerKernel
import ErdosSwarm.Erdos530RowAsymptotic

/-!
# Rows in Erdős problem 530: the row estimates for real row labels

Last step of Theorem 2 in `experiments/erdos530/lower-middle-energy/NOTES.md`, §2: the
asymptotic row estimates, Lean-checked in `Erdos530RowAsymptotic` for integer row labels of
differences at most `D` with `k log D = o(√(kL))`, hold for arbitrary real row labels when
`k³ = o(L)`.  The real labels are replaced by the integer model of `Erdos530IntegerKernel`, of
diameter `D ≤ 2 k² C(k,2) 4^k`, so that `log D ≤ 6 k` and `k log D / √(kL) ≤ 6 √(k³/L)`.

* `exists_int_relabel`: a finite set `X` of reals has a map `g : ℝ → ℤ`, injective on `X`, with
  `g a + g b = g c + g d` whenever `a + b = c + d` in `X`, and of diameter at most
  `intModelDiam |X|` on `X`.
* `log_intModelDiam_le`: `log (intModelDiam k) ≤ 6 k`.
* `exists_int_rows_of_real_rows`: the transfer of the hypotheses of the row estimates.
* `eventually_sidon_real_rows_chebyshev`: display (4′) for real row labels, with no unproved
  input: coefficient `6 √14 / 49 · √σ` when `k ≥ 2`, `kL → ∞`, `k³/L → 0`, `N ≥ σ k L`.
* `eventually_sidon_real_rows_of_short_windows`: the asymptotic (4) for real row labels, with
  coefficient `2 √6 / 9 · √σ = c₀ √(2σ)`, conditional on the explicit hypothesis `hprimes` on
  primes in short windows (a consequence of the prime number theorem, which is NOT proved in
  this repository).
* `eventually_sidon_real_prod_rows`: the instance `B n ⊆ ℝ × ℕ` with the two coordinates as row
  label and offset.
* `eventually_sidon_sqrt_two_rows`: the concrete family of the `n + 2` labels `i √2` with
  `(n + 2)^4` offsets each.
-/

namespace ErdosSwarm.Erdos530RealRows

open Finset Chebyshev Filter Topology
open ErdosSwarm.Erdos530RowAsymptotic

/-- The diameter bound of the integer model of `k` real labels: `2 k² C(k,2) 4^k`. -/
def intModelDiam (k : ℕ) : ℕ := 2 * k ^ 2 * k.choose 2 * 4 ^ k

/-- **Integer relabelling of a finite set of reals.**  There is a map `g : ℝ → ℤ` that is
injective on `X`, preserves the equal pair sums of `X`, and has diameter at most
`intModelDiam |X|` on `X`. -/
theorem exists_int_relabel (X : Finset ℝ) :
    ∃ g : ℝ → ℤ, Set.InjOn g X ∧
      (∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, ∀ d ∈ X, a + b = c + d → g a + g b = g c + g d) ∧
      (∀ a ∈ X, ∀ b ∈ X, g b - g a ≤ (intModelDiam X.card : ℤ)) := by
  classical
  obtain ⟨y, h1, h2, h3⟩ :=
    Erdos530IntegerKernel.exists_int_model_of_real_labels (ι := X) (fun a => (a : ℝ))
  refine ⟨fun r => if h : r ∈ X then y ⟨r, h⟩ else 0, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ X := ha
    have hb' : b ∈ X := hb
    simp only [dif_pos ha', dif_pos hb'] at hab
    by_contra hne
    exact h1 ⟨a, ha'⟩ ⟨b, hb'⟩ hne hab
  · intro a ha b hb c hc d hd h
    simp only [dif_pos ha, dif_pos hb, dif_pos hc, dif_pos hd]
    exact h2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ h
  · intro a ha b hb
    simp only [dif_pos ha, dif_pos hb]
    have h := h3 ⟨a, ha⟩ ⟨b, hb⟩
    rw [Fintype.card_coe] at h
    exact h

/-- `intModelDiam k ≤ k⁴ 4^k`. -/
theorem intModelDiam_le (k : ℕ) : intModelDiam k ≤ k ^ 4 * 4 ^ k := by
  have h : 2 * k.choose 2 ≤ k ^ 2 := by
    rw [Nat.choose_two_right]
    calc 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le _ _
      _ ≤ k * k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = k ^ 2 := by ring
  calc intModelDiam k = k ^ 2 * (2 * k.choose 2) * 4 ^ k := by unfold intModelDiam; ring
    _ ≤ k ^ 2 * k ^ 2 * 4 ^ k := by gcongr
    _ = k ^ 4 * 4 ^ k := by ring

/-- `log (intModelDiam k) ≤ 6 k`. -/
theorem log_intModelDiam_le (k : ℕ) : Real.log (intModelDiam k) ≤ 6 * k := by
  rcases Nat.eq_zero_or_pos (intModelDiam k) with h0 | hpos
  · rw [h0]
    simp
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk] at hpos
      simp [intModelDiam] at hpos
    · exact hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : (intModelDiam k : ℝ) ≤ (k : ℝ) ^ 4 * 4 ^ k := by exact_mod_cast intModelDiam_le k
  have hlogk : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hkR).trans (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  calc Real.log (intModelDiam k) ≤ Real.log ((k : ℝ) ^ 4 * 4 ^ k) :=
        Real.log_le_log (by exact_mod_cast hpos) hle
    _ = 4 * Real.log k + k * Real.log 4 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        norm_num
    _ ≤ 4 * k + k * 2 := by
        have := mul_le_mul_of_nonneg_left hlog4 hkR.le
        linarith
    _ = 6 * k := by ring

/-- `k log D / √(kL) ≤ 6 √(k³/L)` for `D = intModelDiam k`. -/
theorem mul_log_intModelDiam_div_le (k L : ℕ) :
    (k : ℝ) * Real.log (intModelDiam k) / √((k : ℝ) * L) ≤ 6 * √((k : ℝ) ^ 3 / L) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · simp [hL]
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : 0 < √((k : ℝ) * L) := Real.sqrt_pos.mpr (by positivity)
  have e : √((k : ℝ) ^ 3 / L) = (k : ℝ) ^ 2 / √((k : ℝ) * L) := by
    have e1 : (k : ℝ) ^ 3 / L = ((k : ℝ) ^ 2) ^ 2 / ((k : ℝ) * L) := by
      field_simp
    rw [e1, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  rw [e, div_le_iff₀ hs]
  have h := mul_le_mul_of_nonneg_left (log_intModelDiam_le k) hkR.le
  calc (k : ℝ) * Real.log (intModelDiam k) ≤ k * (6 * k) := h
    _ = 6 * ((k : ℝ) ^ 2 / √((k : ℝ) * L)) * √((k : ℝ) * L) := by
        field_simp

/-- **From real to integer row labels.**  Sets `B n` with real row labels `x n`, of which there
are `k n`, and offsets `j n` satisfying the hypotheses of the row estimates, with
`k³ / L → 0`, have integer row labels `x' n` of differences at most `D n` satisfying the same
hypotheses, with `k / L → 0` and `k log D / √(k L) → 0`. -/
theorem exists_int_rows_of_real_rows {α : Type*} [AddCommMonoid α]
    (B : ℕ → Finset α) (x : ℕ → α → ℝ) (j : ℕ → α → ℕ) (k L : ℕ → ℕ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (hcube : Tendsto (fun n => (k n : ℝ) ^ 3 / L n) atTop (𝓝 0)) :
    ∃ (x' : ℕ → α → ℤ) (D : ℕ → ℕ),
      (∀ n, k n = ((B n).image (x' n)).card) ∧
      (∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x' n b - x' n a ≤ (D n : ℤ)) ∧
      (∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x' n a = x' n b → j n a = j n b → a = b) ∧
      (∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
        x' n a + x' n b = x' n c + x' n d ∧ j n a + j n b = j n c + j n d) ∧
      Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 0) ∧
      Tendsto (fun n => (k n : ℝ) * Real.log (D n) / √((k n : ℝ) * L n)) atTop (𝓝 0) := by
  classical
  choose g hg1 hg2 hg3 using fun n => exists_int_relabel ((B n).image (x n))
  refine ⟨fun n a => g n (x n a), fun n => intModelDiam (k n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have e : (B n).image (fun a => g n (x n a)) = ((B n).image (x n)).image (g n) := by
      rw [Finset.image_image]
      rfl
    rw [e, Finset.card_image_of_injOn (hg1 n), hkdef n]
  · intro n a ha b hb
    have h := hg3 n (x n a) (mem_image_of_mem _ ha) (x n b) (mem_image_of_mem _ hb)
    rw [← hkdef n] at h
    exact h
  · intro n a ha b hb hx hjj
    exact hinj n a ha b hb (hg1 n (mem_coe.mpr (mem_image_of_mem _ ha))
      (mem_coe.mpr (mem_image_of_mem _ hb)) hx) hjj
  · intro n a ha b hb c hc d hd h
    obtain ⟨h1, h2⟩ := hsum n a ha b hb c hc d hd h
    exact ⟨hg2 n _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hb) _ (mem_image_of_mem _ hc) _
      (mem_image_of_mem _ hd) h1, h2⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcube
      (fun n => by positivity) (fun n => ?_)
    have h : (k n : ℝ) ≤ (k n : ℝ) ^ 3 := by
      exact_mod_cast Nat.le_self_pow (by norm_num) (k n)
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
  · have hlim : Tendsto (fun n => 6 * √((k n : ℝ) ^ 3 / L n)) atTop (𝓝 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp hcube).const_mul 6
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => ?_) (fun n => mul_log_intModelDiam_div_le (k n) (L n))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
      (Real.sqrt_nonneg _)

/-- **Display (4′) for real row labels.**  Let `B n` have row coordinates with `k n ≥ 2` real
row labels and offsets below `L n`, with `k L → ∞`, `k³ / L → 0` and eventually `|B| ≥ σ k L`.
Then for every `c < (6 √14 / 49) √σ`, eventually `B n` has a Sidon subset of size at least
`c √|B n|`.  No unproved input. -/
theorem eventually_sidon_real_rows_chebyshev {α : Type*} [AddCommMonoid α]
    (B : ℕ → Finset α) (x : ℕ → α → ℝ) (j : ℕ → α → ℕ) (k L : ℕ → ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hj : ∀ n, ∀ a ∈ B n, j n a < L n)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (hdens : ∀ᶠ n in atTop, σ * ((k n : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (k n : ℝ) * L n) atTop atTop)
    (hcube : Tendsto (fun n => (k n : ℝ) ^ 3 / L n) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ k n)
    {c : ℝ} (hc : c < √σ * (6 * √14 / 49)) :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set α) ∧ c * √((B n).card : ℝ) ≤ S.card := by
  obtain ⟨x', D, h1, h2, h3, h4, h5, h6⟩ :=
    exists_int_rows_of_real_rows B x j k L hkdef hinj hsum hcube
  exact eventually_sidon_rows_chebyshev B x' j k L D hσ h1 h2 hj h3 h4 hdens hkL h5 h6 hk hc

/-- **The asymptotic (4) for real row labels, conditional on primes in short windows.**  Assume
that for every `μ > 1` the primes of `(y, μ y]` have weight `θ (μ y) - θ y ≥ e y` for some
`e > 0` and all large `y` (a consequence of the prime number theorem, which is NOT proved here).
Let `B n` have row coordinates with `k n ≥ 1` real row labels and offsets below `L n`, with
`k L → ∞`, `k³ / L → 0` and eventually `|B| ≥ σ k L`.  Then for every
`c < (2 √6 / 9) √σ = c₀ √(2σ)`, eventually `B n` has a Sidon subset of size at least
`c √|B n|`. -/
theorem eventually_sidon_real_rows_of_short_windows {α : Type*} [AddCommMonoid α]
    (hprimes : ∀ μ > (1 : ℝ), ∃ e > (0 : ℝ), ∀ᶠ y : ℝ in atTop, e * y ≤ θ (μ * y) - θ y)
    (B : ℕ → Finset α) (x : ℕ → α → ℝ) (j : ℕ → α → ℕ) (k L : ℕ → ℕ) {σ : ℝ} (hσ : 0 < σ)
    (hkdef : ∀ n, k n = ((B n).image (x n)).card)
    (hj : ∀ n, ∀ a ∈ B n, j n a < L n)
    (hinj : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, x n a = x n b → j n a = j n b → a = b)
    (hsum : ∀ n, ∀ a ∈ B n, ∀ b ∈ B n, ∀ c ∈ B n, ∀ d ∈ B n, a + b = c + d →
      x n a + x n b = x n c + x n d ∧ j n a + j n b = j n c + j n d)
    (hdens : ∀ᶠ n in atTop, σ * ((k n : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (k n : ℝ) * L n) atTop atTop)
    (hcube : Tendsto (fun n => (k n : ℝ) ^ 3 / L n) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 1 ≤ k n)
    {c : ℝ} (hc : c < √σ * (2 * √6 / 9)) :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set α) ∧ c * √((B n).card : ℝ) ≤ S.card := by
  obtain ⟨x', D, h1, h2, h3, h4, h5, h6⟩ :=
    exists_int_rows_of_real_rows B x j k L hkdef hinj hsum hcube
  exact eventually_sidon_rows_of_short_windows hprimes B x' j k L D hσ h1 h2 hj h3 h4 hdens hkL
    h5 h6 hk hc

/-- An instance: sets `B n ⊆ ℝ × ℕ` with the first coordinate as row label and the second as
offset.  If the offsets are below `L n`, the number `k n` of first coordinates is eventually at
least 2, `k L → ∞`, `k³ / L → 0` and `|B n| ≥ σ k L` eventually, then for every
`c < (6 √14 / 49) √σ` eventually `B n` has a Sidon subset of size at least `c √|B n|`. -/
theorem eventually_sidon_real_prod_rows (B : ℕ → Finset (ℝ × ℕ)) (L : ℕ → ℕ) {σ : ℝ}
    (hσ : 0 < σ) (hj : ∀ n, ∀ a ∈ B n, a.2 < L n)
    (hdens : ∀ᶠ n in atTop,
      σ * ((((B n).image Prod.fst).card : ℝ) * L n) ≤ (B n).card)
    (hkL : Tendsto (fun n => (((B n).image Prod.fst).card : ℝ) * L n) atTop atTop)
    (hcube : Tendsto (fun n => (((B n).image Prod.fst).card : ℝ) ^ 3 / L n) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, 2 ≤ ((B n).image Prod.fst).card)
    {c : ℝ} (hc : c < √σ * (6 * √14 / 49)) :
    ∀ᶠ n in atTop, ∃ S ⊆ B n, IsSidon (S : Set (ℝ × ℕ)) ∧ c * √((B n).card : ℝ) ≤ S.card :=
  eventually_sidon_real_rows_chebyshev B (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun n => ((B n).image Prod.fst).card) L hσ (fun _ => rfl) hj
    (fun _ _ _ _ _ h1 h2 => Prod.ext h1 h2)
    (fun _ _ _ _ _ _ _ _ _ h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
    hdens hkL hcube hk hc

/-- A concrete family with irrational row labels: the `n + 2` labels `i √2`, `i < n + 2`, and
all offsets below `(n + 2)^4`, as a subset of `ℝ × ℕ` (so `k = n + 2`, `L = k^4`, `σ = 1`,
`|B n| = (n + 2)^5`).  Eventually it has a Sidon subset of at least `0.45 √|B n|` points. -/
theorem eventually_sidon_sqrt_two_rows :
    ∀ᶠ n : ℕ in atTop, ∃ S ⊆ ((range (n + 2)).image fun i : ℕ => (i : ℝ) * √2) ×ˢ
      range ((n + 2) ^ 4),
    IsSidon (S : Set (ℝ × ℕ)) ∧ (0.45 : ℝ) * √(((n : ℝ) + 2) ^ 5) ≤ S.card := by
  have hinj : ∀ n : ℕ, Set.InjOn (fun i : ℕ => (i : ℝ) * √2) (range (n + 2)) := by
    intro n i _ i' _ h
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ h2 h
  have himg : ∀ n : ℕ, ((((range (n + 2)).image fun i : ℕ => (i : ℝ) * √2) ×ˢ
      range ((n + 2) ^ 4)).image Prod.fst).card = n + 2 := by
    intro n
    rw [Finset.product_image_fst, card_image_of_injOn (hinj n), card_range]
    exact ⟨0, by simp⟩
  have hcard : ∀ n : ℕ, ((((range (n + 2)).image fun i : ℕ => (i : ℝ) * √2) ×ˢ
      range ((n + 2) ^ 4)).card : ℝ) = ((n : ℝ) + 2) ^ 5 := by
    intro n
    rw [card_product, card_image_of_injOn (hinj n), card_range, card_range]
    push_cast
    ring
  have h := eventually_sidon_real_prod_rows
    (fun n : ℕ => ((range (n + 2)).image fun i : ℕ => (i : ℝ) * √2) ×ˢ range ((n + 2) ^ 4))
    (fun n => (n + 2) ^ 4) (σ := 1) one_pos
    (fun n a ha => by simpa using (mem_product.mp ha).2)
    (Eventually.of_forall fun n => by
      rw [himg, hcard]
      push_cast
      nlinarith [sq_nonneg ((n : ℝ) + 2)])
    (by
      simp only [himg]
      refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      push_cast
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 4 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      nlinarith [Nat.cast_nonneg (α := ℝ) n])
    (by
      simp only [himg]
      have e : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) ^ 3 / ((n + 2) ^ 4 : ℕ))
          = fun n : ℕ => 1 / ((n : ℝ) + 2) := by
        funext n
        push_cast
        have : (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp
      rw [e]
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    (Eventually.of_forall fun n => by rw [himg]; omega)
    (c := 0.45) (by
      rw [Real.sqrt_one, one_mul]
      have h14 : (3.74 : ℝ) < √14 := by
        rw [show (3.74 : ℝ) = √(3.74 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith)
  filter_upwards [h] with n hn
  obtain ⟨S, hS, hsid, hc⟩ := hn
  exact ⟨S, hS, hsid, by rwa [hcard] at hc⟩

end ErdosSwarm.Erdos530RealRows
